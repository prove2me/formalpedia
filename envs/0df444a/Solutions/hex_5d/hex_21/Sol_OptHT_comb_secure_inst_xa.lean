-- Prove2me | solution 1 for OptHT.comb_secure_inst_xa
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-11T23:10:53.346875+00:00
-- url     : https://prove2.me/submissions/b5b999a8-6074-401d-84c1-19d7ac054142

import Mathlib
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_fb.hex_11.Def_OblivHT2
import Definitions.hex_4f.hex_5a.Def_OblivHTSpec
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_57.hex_df.Def_OptBins
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_42.hex_01.Def_OptShuffle
import Definitions.hex_89.hex_1b.Def_OblivHTXA
import Definitions.hex_9e.hex_cc.Def_CombHT
import Definitions.hex_f5.hex_fb.Def_CombHTXA
import Theorems.hex_22.hex_da.Thm_OptCompact_tight_compaction
import Theorems.hex_c2.hex_7b.Thm_OptShuffle_intersperse_rd
import Theorems.hex_b1.hex_2d.Thm_OptBins_load_multinomial
import Theorems.hex_c1.hex_0f.Thm_OptBins_max_load
import Theorems.hex_4b.hex_bf.Thm_OptHT_comb_real_full_xa
set_option autoImplicit false
set_option autoImplicit false
section
set_option autoImplicit false
namespace CombX.Wrap
open OblivRAM OblivHT OblivHT2
variable {w K K' : ℕ}
def ush (A D a : ℕ) : ℕ := if a < A then a else a - D
def ushT (A D : ℕ) (t : Trace) : Trace := t.map fun e => (e.1, ush A D e.2)
variable (hK : K ≤ K')
end CombX.Wrap
end
section
namespace OblivRAMLib
open OblivRAM
variable {w K N : ℕ}
theorem close_zero_eq {α : Type*} {p q : PMF α} (h : Close p q 0) : p = q := by
  ext x
  have hx := h {x}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hx
  have : (p x).toReal = (q x).toReal := by
    have := abs_nonpos_iff.mp hx; linarith
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p x) (PMF.apply_ne_top q x)).mp this
theorem close_mono {α : Type*} {p q : PMF α} {ε ε' : ℝ} (h : Close p q ε) (hε : ε ≤ ε') :
    Close p q ε' := fun E => (h E).trans hε
namespace Machine
theorem run_succ_halt (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    (h : M.step r = .halt) : M.run O (f + 1) r m = PMF.pure (some (r, m, [])) := by
  simp [Machine.run, h]
theorem run_succ_read (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {a : ℕ} {nx : Word w → Regs w K} (h : M.step r = .read a nx) :
    M.run O (f + 1) r m =
      (M.run O f (nx (m a)) m).map (Option.map fun x => (x.1, x.2.1, (false, a) :: x.2.2)) := by
  rw [Machine.run, h]
theorem run_succ_write (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {a : ℕ} {v : Word w} {nx : Regs w K} (h : M.step r = .write a v nx) :
    M.run O (f + 1) r m =
      (M.run O f nx (Function.update m a v)).map
        (Option.map fun x => (x.1, x.2.1, (true, a) :: x.2.2)) := by
  rw [Machine.run, h]
theorem run_succ_query (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {x : Fin 3 → Word w} {nx : Word w → Regs w K} (h : M.step r = .query x nx) :
    M.run O (f + 1) r m = M.run O f (nx (O x)) m := by
  rw [Machine.run, h]
theorem run_succ_sample (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {k : ℕ} {hk : 0 < k} {nx : Fin k → Regs w K} (h : M.step r = .sample k hk nx) :
    M.run O (f + 1) r m =
      haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      (PMF.uniformOfFintype (Fin k)).bind fun i => M.run O f (nx i) m := by
  rw [Machine.run, h]
theorem run_mono (M : Machine w K) (O : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (m : Mem w), none ∉ (M.run O f r m).support →
      ∀ f', f ≤ f' → M.run O f' r m = M.run O f r m := by
  intro f
  induction f with
  | zero => intro r m h; simp [Machine.run] at h
  | succ f ih =>
    intro r m h f' hf'
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    have hfg : f ≤ g := by omega
    cases hs : M.step r with
    | halt => rw [run_succ_halt M O _ r m hs, run_succ_halt M O _ r m hs]
    | read a nx =>
      rw [run_succ_read M O _ r m hs] at h ⊢
      rw [run_succ_read M O _ r m hs, ih _ _ (by
        intro hn; apply h
        simp only [PMF.support_map, Set.mem_image]
        exact ⟨none, hn, rfl⟩) g hfg]
    | write a v nx =>
      rw [run_succ_write M O _ r m hs] at h ⊢
      rw [run_succ_write M O _ r m hs, ih _ _ (by
        intro hn; apply h
        simp only [PMF.support_map, Set.mem_image]
        exact ⟨none, hn, rfl⟩) g hfg]
    | sample k hk nx =>
      rw [run_succ_sample M O _ r m hs] at h ⊢
      rw [run_succ_sample M O _ r m hs]
      congr 1; funext i
      exact ih _ _ (by
        intro hn; apply h
        simp only [PMF.mem_support_bind_iff]
        exact ⟨i, by simp, hn⟩) g hfg
    | query x nx =>
      rw [run_succ_query M O _ r m hs] at h ⊢
      rw [run_succ_query M O _ r m hs]
      exact ih _ _ h g hfg
end Machine
end OblivRAMLib
end
section
namespace OblivRAMLib.ScanHT
open OblivRAM OblivHT
variable {w : ℕ}
theorem ofNat_val {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := Nat.mod_eq_of_lt h
theorem ofNat_ne {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : a ≠ b) :
    Word.ofNat w a ≠ Word.ofNat w b := by
  intro h'; apply h; have := congrArg Fin.val h'; rwa [ofNat_val ha, ofNat_val hb] at this
theorem zero_eq_ofNat : Word.zero w = Word.ofNat w 0 := by ext; simp [Word.ofNat, Word.zero]
section words
variable (hw : 2 ≤ w)
include hw
theorem lt_pow {a : ℕ} (ha : a < 4) : a < 2 ^ w :=
  lt_of_lt_of_le ha (by calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw)
theorem one_ne_zero' : one w ≠ Word.zero w := by
  rw [zero_eq_ofNat]; exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem mt_iff (kq : Option (Word w)) (u x : Elem w) (hux : u = none ∨ u = x) :
    (encElem u 0 = one w ∧ encElem x 1 = lookupCmd kq 1 ∧ lookupCmd kq 2 = one w) ↔
      ∃ k v, kq = some k ∧ u = some (k, v) := by
  cases kq with
  | none =>
    simp only [lookupCmd, reduceCtorEq, false_and, exists_const, iff_false, not_and]
    intro _ _ h; exact one_ne_zero' hw (by simpa using h.symm)
  | some k =>
    rcases hux with rfl | rfl
    · simp only [encElem, reduceCtorEq, and_false, exists_const, iff_false, not_and]
      intro h; exact absurd h.symm (one_ne_zero' hw)
    · rcases u with _ | ⟨k', v'⟩
      · simp only [encElem, reduceCtorEq, and_false, exists_const, iff_false, not_and]
        intro h; exact absurd h.symm (one_ne_zero' hw)
      · simp [encElem, lookupCmd, one]
end words
def Mt {n : ℕ} (kq : Option (Word w)) (U : Fin n → Elem w) (i : Fin n) : Prop :=
  ∃ k v, kq = some k ∧ U i = some (k, v)
noncomputable def U' {n : ℕ} (kq : Option (Word w)) (U : Fin n → Elem w) : Fin n → Elem w := by
  classical exact fun i => if Mt kq U i then none else U i
def MemInv {n : ℕ} (X U : Fin n → Elem w) (m : Mem w) : Prop :=
  ∀ i : Fin n, m (3 * i) = encElem (U i) 0 ∧ m (3 * i + 1) = encElem (X i) 1 ∧
    m (3 * i + 2) = encElem (X i) 2
def Sub {n : ℕ} (U X : Fin n → Elem w) : Prop := ∀ i, U i = none ∨ U i = X i
theorem low_ne {i : Fin (1021 + 3)} (hi : i.val < 3) (j : Fin (1021 + 3)) (hj : 3 ≤ j.val) : i ≠ j := by
  intro h; subst h; omega
@[simp] theorem rd_low (r : Rg w) (i : Fin (1021 + 3)) (p : ℕ) (v : Word w) (x : Fin (1021 + 3))
    (hx : x.val < 3) (hi : 3 ≤ i.val) : rd r i p v x = r x := by
  simp only [rd]
  rw [Function.update_of_ne (low_ne hx iP (by simp [iP])), Function.update_of_ne (low_ne hx i hi)]
@[simp] theorem afterW_low (r : Rg w) (x : Fin (1021 + 3)) (hx : x.val < 3) : afterW r x = r x := by
  simp only [afterW]
  rw [Function.update_of_ne (low_ne hx iP (by simp [iP])), Function.update_of_ne (low_ne hx iI (by simp [iI])),
    Function.update_of_ne (low_ne hx iA (by simp [iA])), Function.update_of_ne (low_ne hx iF (by simp [iF]))]
section loop
variable {n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ w) (kq : Option (Word w)) (r : Rg w) (m : Mem w)
  (X U : Fin n → Elem w)
include hw hn
theorem setIn_low' (i : Fin (1021 + 3)) (hi : i.val < 3) :
    setIn r (lookupCmd kq) i = lookupCmd kq ⟨i, hi⟩ := by simp [setIn, hi]
theorem inv (hP : r iP = Word.zero w) (hI : r iI = Word.zero w) (hF : r iF = Word.zero w)
    (hm : MemInv X U m) (hs : Sub U X) :
    ∀ j ≤ n,
      (∀ i : Fin (1021 + 3), i.val < 3 → (st (setIn r (lookupCmd kq), m) j).1 i = setIn r (lookupCmd kq) i) ∧
      (st (setIn r (lookupCmd kq), m) j).1 iP = Word.zero w ∧
      (st (setIn r (lookupCmd kq), m) j).1 iI = Word.ofNat w j ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w ∨ (st (setIn r (lookupCmd kq), m) j).1 iF = Word.zero w) ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w ↔ ∃ i : Fin n, i.val < j ∧ Mt kq U i) ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w →
        ∃ i : Fin n, i.val < j ∧ ∃ k, kq = some k ∧ U i = some (k, (st (setIn r (lookupCmd kq), m) j).1 iA)) ∧
      (∀ i : Fin n, (st (setIn r (lookupCmd kq), m) j).2 (3 * i) =
        encElem (if i.val < j then U' kq U i else U i) 0) ∧
      (∀ a, a % 3 ≠ 0 → (st (setIn r (lookupCmd kq), m) j).2 a = m a) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hlow : ∀ x : Fin (1021 + 3), 3 ≤ x.val → setIn r (lookupCmd kq) x = r x := by
      intro x hx; simp [setIn]; omega
    refine ⟨fun i _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · show setIn r (lookupCmd kq) iP = _; rw [hlow iP (by simp [iP]), hP]
    · show setIn r (lookupCmd kq) iI = _; rw [hlow iI (by simp [iI]), hI, zero_eq_ofNat]
    · right; show setIn r (lookupCmd kq) iF = _; rw [hlow iF (by simp [iF]), hF]
    · show setIn r (lookupCmd kq) iF = _ ↔ _
      rw [hlow iF (by simp [iF]), hF]
      constructor
      · intro h; exact absurd h.symm (one_ne_zero' hw)
      · rintro ⟨_, h, _⟩; exact absurd h (Nat.not_lt_zero _)
    · show setIn r (lookupCmd kq) iF = _ → _
      rw [hlow iF (by simp [iF]), hF]; intro h; exact absurd h.symm (one_ne_zero' hw)
    · intro i; simp [st, (hm i).1]
  | succ j ih =>
    intro hj
    obtain ⟨h0, hP', hI', hF01, hFiff, hFA, hmf, hmo⟩ := ih (by omega)
    set p := st (setIn r (lookupCmd kq), m) j with hp
    rw [show st (setIn r (lookupCmd kq), m) (j + 1) = body p from rfl]
    have hjv : (p.1 iI).val = j := by rw [hI']; exact ofNat_val (by omega)
    have hjn : j < n := by omega
    set jj : Fin n := ⟨j, hjn⟩
    have e0 : p.2 (3 * j) = encElem (U jj) 0 := by
      have := hmf jj; simp only [jj, lt_irrefl, if_false] at this; exact this
    have e1 : p.2 (3 * j + 1) = encElem (X jj) 1 := by
      rw [hmo _ (by omega)]; exact (hm jj).2.1
    have e2 : p.2 (3 * j + 2) = encElem (X jj) 2 := by
      rw [hmo _ (by omega)]; exact (hm jj).2.2
    set r3 := rd (rd (rd p.1 iV0 1 (p.2 (3 * j))) iV1 2 (p.2 (3 * j + 1))) iV2 3 (p.2 (3 * j + 2))
      with hr3
    have hbody : body p = (afterW r3, Function.update p.2 (3 * j)
        (if mt r3 then Word.zero w else r3 iV0)) := by
      simp only [body, hjv, hr3]
    rw [hbody]
    have r3V0 : r3 iV0 = encElem (U jj) 0 := by rw [← e0]; simp [hr3, rd, iV0, iV1, iV2, iP]
    have r3V1 : r3 iV1 = encElem (X jj) 1 := by rw [← e1]; simp [hr3, rd, iV1, iV2, iP]
    have r3V2 : r3 iV2 = encElem (X jj) 2 := by rw [← e2]; simp [hr3, rd, iV2, iP]
    have r31 : r3 1 = lookupCmd kq 1 := by
      rw [hr3, rd_low _ iV2 _ _ 1 (by decide) (by simp [iV2]), rd_low _ iV1 _ _ 1 (by decide) (by simp [iV1]),
        rd_low _ iV0 _ _ 1 (by decide) (by simp [iV0])]
      rw [h0 1 (by decide), setIn_low' hw hn kq r 1 (by decide)]; rfl
    have r32 : r3 2 = lookupCmd kq 2 := by
      rw [hr3, rd_low _ iV2 _ _ 2 (by decide) (by simp [iV2]), rd_low _ iV1 _ _ 2 (by decide) (by simp [iV1]),
        rd_low _ iV0 _ _ 2 (by decide) (by simp [iV0])]
      rw [h0 2 (by decide), setIn_low' hw hn kq r 2 (by decide)]; rfl
    have hmt : mt r3 ↔ Mt kq U jj := by
      unfold mt; rw [r3V0, r3V1, r31, r32]; exact mt_iff hw kq (U jj) (X jj) (hs jj)
    have r3F : r3 iF = p.1 iF := by simp [hr3, rd, iF, iV0, iV1, iV2, iP]
    have r3A : r3 iA = p.1 iA := by simp [hr3, rd, iA, iV0, iV1, iV2, iP]
    have r3I : r3 iI = p.1 iI := by simp [hr3, rd, iI, iV0, iV1, iV2, iP]
    have aF : afterW r3 iF = if mt r3 then one w else p.1 iF := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iF ≠ iP), Function.update_of_ne (by decide : iF ≠ iI),
        Function.update_of_ne (by decide : iF ≠ iA), Function.update_self, r3F]
    have aA : afterW r3 iA = if mt r3 then encElem (X jj) 2 else p.1 iA := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iA ≠ iP), Function.update_of_ne (by decide : iA ≠ iI),
        Function.update_self, r3A, r3V2]
    have aI : afterW r3 iI = Word.ofNat w (j + 1) := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iI ≠ iP), Function.update_self, r3I, hjv]
    dsimp only
    refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [afterW_low _ i hi, hr3, rd_low _ iV2 _ _ i hi (by simp [iV2]), rd_low _ iV1 _ _ i hi (by simp [iV1]),
        rd_low _ iV0 _ _ i hi (by simp [iV0]), h0 i hi]
    · simp [afterW]
    · exact aI
    · rw [aF]; split_ifs
      · left; rfl
      · exact hF01
    · rw [aF]
      by_cases hm3 : mt r3
      · rw [if_pos hm3]
        simp only [true_iff]; exact ⟨jj, by simp [jj], hmt.mp hm3⟩
      · rw [if_neg hm3, hFiff]
        constructor
        · rintro ⟨i, hi, hM⟩; exact ⟨i, by omega, hM⟩
        · rintro ⟨i, hi, hM⟩
          refine ⟨i, ?_, hM⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hi
          · exfalso; apply hm3; apply hmt.mpr
            have : i = jj := Fin.ext hi
            rw [← this]; exact hM
    · rw [aF, aA]
      by_cases hm3 : mt r3
      · rw [if_pos hm3, if_pos hm3]; intro _
        obtain ⟨k, v, hk, hU⟩ := hmt.mp hm3
        refine ⟨jj, by simp [jj], k, hk, ?_⟩
        rcases hs jj with h | h
        · rw [h] at hU; cases hU
        · rw [hU] at h ⊢; rw [← h]; simp [encElem]
      · rw [if_neg hm3, if_neg hm3]; intro h
        obtain ⟨i, hi, hk⟩ := hFA h
        exact ⟨i, by omega, hk⟩
    · intro i
      by_cases hij : (i : ℕ) = j
      · have hi' : i = jj := Fin.ext hij
        rw [hij, Function.update_self, hi']
        simp only [jj, show j < j + 1 by omega, if_true, U']
        by_cases hM : Mt kq U jj
        · rw [if_pos (hmt.mpr hM), if_pos hM]; simp [encElem]
        · rw [if_neg (fun h => hM (hmt.mp h)), if_neg hM, r3V0]
      · rw [Function.update_of_ne (by omega), hmf i]
        have : (i : ℕ) < j ↔ (i : ℕ) < j + 1 := by omega
        simp only [this]
    · intro a ha
      rw [Function.update_of_ne (by omega), hmo a ha]
end loop
section func
variable {n : ℕ}
theorem unvisited_some (I : Fin n → Elem w) (Q : List (Option (Word w))) (i : Fin n) (k v : Word w) :
    unvisited I Q i = some (k, v) ↔ I i = some (k, v) ∧ some k ∉ Q := by
  classical
  unfold unvisited
  rcases h : I i with _ | ⟨k', v'⟩
  · simp
  · simp only
    split_ifs with hq
    · simp only [reduceCtorEq, false_iff, not_and, not_not, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩; exact hq
    · simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, hq⟩
      · rintro ⟨⟨rfl, rfl⟩, -⟩; exact ⟨rfl, rfl⟩
theorem unvisited_nil (I : Fin n → Elem w) : unvisited I [] = I := by
  classical
  funext i; unfold unvisited; rcases I i with _ | ⟨k', v'⟩ <;> simp
theorem queried_snoc (a : OblivHT.Adversary w n) (h : LHist w) (x : Option (Word w) × Trace) :
    queried a (h ++ [x]) = queried a h ++ [a.next h] := by
  unfold queried
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [List.take_append_of_le_length (by omega)]
  · simp
end func
end OblivRAMLib.ScanHT
end
section
namespace OblivRAMLib
open OblivRAM OptBins
open OblivCircuit (uprob)
theorem uprob_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Prop) :
    uprob (fun a => P (e a)) = uprob P := by
  classical
  unfold uprob
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_bij (fun a _ => e a) (by simp) (by simp)
    (fun b hb => ⟨e.symm b, by simpa using hb, by simp⟩)
theorem uprob_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (P : α → Prop) :
    uprob (fun x : α × β => P x.1) = uprob P := by
  classical
  unfold uprob
  have h1 : (Finset.univ.filter fun x : α × β => P x.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset β) := by ext x; simp
  rw [h1, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  have : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp
theorem uprob_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (P : β → Prop) :
    uprob (fun x : α × β => P x.2) = uprob P := by
  rw [← uprob_fst (β := α) P]
  exact uprob_equiv (Equiv.prodComm α β) (fun x : β × α => P x.1)
theorem uprob_mono {α : Type*} [Fintype α] {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    uprob P ≤ uprob Q := by
  classical
  unfold uprob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun a ha => by simp at ha ⊢; exact h a ha)
theorem uniform_prob_eq {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop) :
    ((PMF.uniformOfFintype α).toOuterMeasure {a | P a}).toReal = uprob P := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  unfold uprob
  rw [ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  congr 2
  rw [Fintype.card_subtype]
  rfl
theorem uprob_restrict {D X ι : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]
    [Fintype ι] [DecidableEq ι] (p : ι → D) (hp : Function.Injective p) (P : (ι → X) → Prop) :
    uprob (fun O : D → X => P (fun i => O (p i))) = uprob P := by
  classical
  let q : D → Prop := fun d => d ∈ Finset.univ.image p
  let e : (D → X) ≃ ({d // q d} → X) × ({d // ¬ q d} → X) :=
    ((Equiv.sumCompl q).arrowCongr (Equiv.refl X)).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  let g : ι ≃ {d // q d} := Equiv.ofBijective (fun i => ⟨p i, Finset.mem_image_of_mem p
      (Finset.mem_univ i)⟩) ⟨fun a b h => hp (congrArg Subtype.val h), fun ⟨d, hd⟩ => by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hd
        exact ⟨i, Subtype.ext hi⟩⟩
  have key : ∀ O : D → X, (fun i => O (p i)) = fun i => (e O).1 (g i) := by
    intro O; funext i; rfl
  simp_rw [key]
  rw [uprob_equiv e (fun y => P (fun i => y.1 (g i)))]
  rw [uprob_fst (fun z : {d // q d} → X => P (fun i => z (g i)))]
  exact uprob_equiv ((g.symm).arrowCongr (Equiv.refl X)) P
theorem uprob_red {w j : ℕ} (hj : j ≤ w) {ι : Type*} [Fintype ι] [DecidableEq ι] (P : (ι → Fin (2 ^ j)) → Prop) :
    uprob (fun y : ι → Word w => P (fun i => red w j (y i))) = uprob P := by
  have hpow : 2 ^ (w - j) * 2 ^ j = 2 ^ w := by rw [← pow_add, Nat.sub_add_cancel hj]
  let c : Fin (2 ^ (w - j)) × Fin (2 ^ j) ≃ Word w := finProdFinEquiv.trans (finCongr hpow)
  have hc : ∀ x, red w j (c x) = x.2 := by
    rintro ⟨a, b⟩
    apply Fin.ext
    simp only [red, c, Equiv.trans_apply, finProdFinEquiv_apply_val, finCongr_apply, Fin.val_cast]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
  let e : (ι → Fin (2 ^ (w - j))) × (ι → Fin (2 ^ j)) ≃ (ι → Word w) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr (Equiv.refl ι) c)
  have he : ∀ z, (fun i => red w j (e z i)) = z.2 := by
    intro z; funext i; exact hc _
  rw [← uprob_equiv e]
  simp_rw [he]
  exact uprob_snd P
end OblivRAMLib
end
section
namespace OblivRAMLib
theorem uniform_map_equiv {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
    Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    have : b ≠ e a := fun h => ha (by rw [h]; simp)
    simp [this]
  · simp
theorem uniform_prod {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    PMF.uniformOfFintype (α × β) =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (Prod.mk a) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp [Fintype.card_prod, ENNReal.mul_inv]
    · intro b' _ hb; simp [Ne.symm hb]
    · simp
  · intro a' _ ha
    rw [PMF.map_apply]
    simp [Ne.symm ha]
  · simp
theorem bind_const_eq {α β : Type*} (μ : PMF α) (G : α → PMF β) (g : PMF β)
    (h : ∀ a, G a = g) : μ.bind G = g := by
  have : G = fun _ => g := funext h
  rw [this, PMF.bind_const]
theorem uniform_fun_split {D X β : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]
    (d : D) (F : (D → X) → PMF β) :
    (PMF.uniformOfFintype (D → X)).bind F =
      (PMF.uniformOfFintype X).bind fun x =>
        (PMF.uniformOfFintype (D → X)).bind fun O => F (Function.update O d x) := by
  classical
  let φ : X × (D → X) ≃ (D → X) × X :=
    { toFun := fun p => (Function.update p.2 d p.1, p.2 d)
      invFun := fun p => (p.1 d, Function.update p.1 d p.2)
      left_inv := by rintro ⟨x, O⟩; simp
      right_inv := by rintro ⟨O, y⟩; simp }
  have h1 : (PMF.uniformOfFintype X).bind (fun x =>
        (PMF.uniformOfFintype (D → X)).bind fun O => F (Function.update O d x)) =
      (PMF.uniformOfFintype (X × (D → X))).bind fun p => F (φ p).1 := by
    rw [uniform_prod, PMF.bind_bind]
    congr 1; funext x
    rw [PMF.bind_map]; rfl
  have h2 : (PMF.uniformOfFintype (X × (D → X))).bind (fun p => F (φ p).1) =
      (PMF.uniformOfFintype ((D → X) × X)).bind fun p => F p.1 := by
    rw [← uniform_map_equiv φ, PMF.bind_map]; rfl
  rw [h1, h2, uniform_prod, PMF.bind_bind]
  congr 1; funext O
  rw [PMF.bind_map]
  exact (bind_const_eq _ _ _ fun _ => rfl).symm
variable {D X Hst : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]
noncomputable def realP (q : Hst → Option D) (nx : Hst → X → Hst) (O : D → X) :
    ℕ → Hst → PMF Hst
  | 0, h => PMF.pure h
  | T + 1, h => match q h with
    | some d => realP q nx O T (nx h (O d))
    | none => (PMF.uniformOfFintype X).bind fun x => realP q nx O T (nx h x)
noncomputable def idealP (nx : Hst → X → Hst) : ℕ → Hst → PMF Hst
  | 0, h => PMF.pure h
  | T + 1, h => (PMF.uniformOfFintype X).bind fun x => idealP nx T (nx h x)
theorem realP_update (q : Hst → Option D) (nx : Hst → X → Hst) (past : Hst → Set D)
    (hfresh : ∀ h d, q h = some d → d ∉ past h) (hpast : ∀ h x, past h ⊆ past (nx h x))
    (O : D → X) (d : D) (x : X) :
    ∀ T h, d ∈ past h → realP q nx (Function.update O d x) T h = realP q nx O T h := by
  intro T
  induction T with
  | zero => intro h _; rfl
  | succ T ih =>
    intro h hd
    simp only [realP]
    cases hq : q h with
    | none =>
      simp only
      congr 1; funext y; exact ih _ (hpast h y hd)
    | some d' =>
      simp only
      have hne : d' ≠ d := fun he => hfresh h d' hq (he ▸ hd)
      rw [Function.update_of_ne hne]
      exact ih _ (hpast h _ hd)
theorem adaptive_lazy (q : Hst → Option D) (nx : Hst → X → Hst) (past : Hst → Set D)
    (hfresh : ∀ h d, q h = some d → d ∉ past h) (hpast : ∀ h x, past h ⊆ past (nx h x))
    (hq : ∀ h d, q h = some d → ∀ x, d ∈ past (nx h x)) :
    ∀ T h, (PMF.uniformOfFintype (D → X)).bind (fun O => realP q nx O T h) = idealP nx T h := by
  intro T
  induction T with
  | zero => intro h; simp [realP, idealP]
  | succ T ih =>
    intro h
    cases hqh : q h with
    | none =>
      simp only [realP, idealP, hqh]
      rw [PMF.bind_comm]
      congr 1; funext x; exact ih _
    | some d =>
      simp only [realP, idealP, hqh]
      rw [uniform_fun_split d]
      congr 1; funext x
      simp only [Function.update_self]
      rw [← ih (nx h x)]
      congr 1; funext O
      exact realP_update q nx past hfresh hpast O d x T _ (hq h d hqh x)
end OblivRAMLib
end
section
namespace OblivRAMLib.TwoChoice
open OblivRAM OblivHT OblivRAMLib.ScanHT
open OblivCircuit (uprob)
variable {w n K : ℕ}
theorem idealAnswer_unv (I : Fin n → Elem w) (hI : DistinctKeys I) (Q : List (Option (Word w)))
    (π : Equiv.Perm (Fin n)) (k : Word w) (hk : some k ∉ Q) :
    idealAnswer (unvisited I Q ∘ π) (some k) = idealAnswer I (some k) := by
  classical
  have hiff : (∃ i v, (unvisited I Q ∘ π) i = some (k, v)) ↔ ∃ i v, I i = some (k, v) := by
    constructor
    · rintro ⟨i, v, hi⟩
      simp only [Function.comp, unvisited_some] at hi
      exact ⟨π i, v, hi.1⟩
    · rintro ⟨i, v, hi⟩
      refine ⟨π.symm i, v, ?_⟩
      simp only [Function.comp, Equiv.apply_symm_apply, unvisited_some]
      exact ⟨hi, hk⟩
  simp only [idealAnswer]
  by_cases h : ∃ i v, I i = some (k, v)
  · rw [dif_pos (hiff.mpr h), dif_pos h]
    have h1 := (unvisited_some I Q _ _ _).mp
      (Classical.choose_spec (Classical.choose_spec (hiff.mpr h)))
    have h2 := Classical.choose_spec (Classical.choose_spec h)
    have he := hI _ _ _ _ _ h1.1 h2
    have e4 := h1.1.symm.trans ((congrArg I he).trans h2)
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at e4
    rw [e4]
  · rw [dif_neg (fun h' => h (hiff.mp h')), dif_neg h]
section hybrid
variable (M : Machine w K) (fuel j : ℕ) (tb te : Trace) (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace)
  (a : OblivHT.Adversary w n)
noncomputable def G (π : Equiv.Perm (Fin n)) (h : LHist w) : Option (Outcome w n) :=
  some (tb, h, unvisited a.input (queried a h) ∘ π, te)
variable {M fuel j tb te LT a}
variable {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop}
end hybrid
theorem bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha]; simp
variable {M : Machine w K} {fuel j : ℕ} {tb te : Trace} {LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace}
  {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop}
end OblivRAMLib.TwoChoice
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecXComb
def VL (m c : ℕ) (l : List Bool) : Prop := l.length = m ∧ l.count true = c
instance instFlatC2 (m c : ℕ) (l : List Bool) : Decidable (VL m c l) := by unfold VL; infer_instance
end OblivRAMLib2.SecXComb
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecXComb
variable {α : Type*}
variable {n : ℕ}
def InjP {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) : Prop :=
  (∀ p q i, A p = some i → A q = some i → p = q) ∧ (∀ p i, A p = some i → i ∈ St) ∧
    (∀ i ∈ St, ∃ p, A p = some i)
theorem e0_mem (St : Finset (Fin n)) (j : Fin St.card) : e0 St j ∈ St :=
  St.orderEmbOfFin_mem rfl j
theorem e0_inj (St : Finset (Fin n)) : Function.Injective (e0 St) :=
  (St.orderEmbOfFin rfl).injective
theorem e0_surj (St : Finset (Fin n)) (i : Fin n) (hi : i ∈ St) : ∃ j, e0 St j = i := by
  refine ⟨(St.orderIsoOfFin rfl).symm ⟨i, hi⟩, ?_⟩
  have := St.coe_orderIsoOfFin_apply rfl ((St.orderIsoOfFin rfl).symm ⟨i, hi⟩)
  simp only [OrderIso.apply_symm_apply] at this
  simp only [e0]; rw [← this]
theorem injP_canon {m : ℕ} (St : Finset (Fin n)) (hm : St.card ≤ m) : InjP St (canon m St) := by
  refine ⟨fun p q i hp hq => ?_, fun p i hp => ?_, fun i hi => ?_⟩
  · unfold canon at hp hq
    split_ifs at hp hq with h1 h2
    simp only [Option.some.injEq] at hp hq
    have := e0_inj St (hp.trans hq.symm)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · unfold canon at hp; split_ifs at hp with h1
    simp only [Option.some.injEq] at hp; rw [← hp]; exact e0_mem St _
  · obtain ⟨j, hj⟩ := e0_surj St i hi
    refine ⟨⟨j, by omega⟩, ?_⟩
    simp only [canon, j.2, dif_pos]; rw [← hj]
theorem injP_comp {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) (hA : InjP St A)
    (σ : Equiv.Perm (Fin m)) : InjP St (A ∘ σ) := by
  refine ⟨fun p q i hp hq => σ.injective (hA.1 _ _ i hp hq), fun p i hp => hA.2.1 _ i hp,
    fun i hi => ?_⟩
  obtain ⟨p, hp⟩ := hA.2.2 i hi
  exact ⟨σ.symm p, by simp [hp]⟩
end OblivRAMLib2.SecXComb
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecXCond
open OblivRAMLib
variable {D X Ans Tr : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]
def cond (q : List (Ans × Tr) → Option D) (LT : X → Tr) (O : D → X) (h h0 : List (Ans × Tr)) :
    Prop :=
  ∀ i d, h.length ≤ i → q (h0.take i) = some d → ∀ e ∈ h0[i]?, LT (O d) = e.2
variable (q : List (Ans × Tr) → Option D) (A : List (Ans × Tr) → Ans) (LT : X → Tr)
def nxA (h : List (Ans × Tr)) (x : X) : List (Ans × Tr) := h ++ [(A h, LT x)]
theorem realP_prefix (O : D → X) : ∀ T (h h0 : List (Ans × Tr)),
    realP q (nxA A LT) O T h h0 ≠ 0 → h0.take h.length = h ∧ h0.length = h.length + T := by
  intro T
  induction T with
  | zero =>
    intro h h0 hne
    simp only [realP, PMF.pure_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hne
    obtain ⟨rfl, -⟩ := hne
    simp
  | succ T ih =>
    intro h h0 hne
    simp only [realP] at hne
    have key : ∀ x, realP q (nxA A LT) O T (nxA A LT h x) h0 ≠ 0 →
        h0.take h.length = h ∧ h0.length = h.length + (T + 1) := by
      intro x hx
      obtain ⟨h1, h2⟩ := ih _ _ hx
      simp only [nxA, List.length_append, List.length_singleton] at h1 h2
      refine ⟨?_, by omega⟩
      have := congrArg (List.take h.length) h1
      rw [List.take_take, min_eq_left (by omega), List.take_left' rfl] at this
      exact this
    cases hq : q h with
    | some d => rw [hq] at hne; exact key _ hne
    | none =>
      rw [hq] at hne
      simp only [PMF.bind_apply, ne_eq, ENNReal.tsum_eq_zero, not_forall, mul_eq_zero,
        not_or] at hne
      obtain ⟨x, -, hx⟩ := hne
      exact key x hx
theorem cond_step (O : D → X) (h h0 : List (Ans × Tr)) (x : X)
    (hpre : h0.take (h.length + 1) = nxA A LT h x) :
    cond q LT O h h0 ↔ ((∀ d, q h = some d → LT (O d) = LT x) ∧
      cond q LT O (nxA A LT h x) h0) := by
  have hlen1 : (nxA A LT h x).length = h.length + 1 := by simp [nxA]
  have hh : h0.take h.length = h := by
    have := congrArg (List.take h.length) hpre
    rw [List.take_take, min_eq_left (by omega)] at this
    rw [this]; simp [nxA]
  have he : h0[h.length]? = some (A h, LT x) := by
    have h1 : (h0.take (h.length + 1))[h.length]? = some (A h, LT x) := by
      rw [hpre]; simp [nxA]
    rw [List.getElem?_take] at h1
    simpa using h1
  constructor
  · intro hc
    refine ⟨fun d hd => ?_, fun i d hi hqi e he' => hc i d (by rw [hlen1] at hi; omega) hqi e he'⟩
    have := hc h.length d le_rfl (by rw [hh]; exact hd) (A h, LT x) (by rw [he]; rfl)
    exact this
  · rintro ⟨h1, h2⟩ i d hi hqi e he'
    by_cases hie : i = h.length
    · subst hie
      rw [he] at he'
      simp only [Option.mem_def, Option.some.injEq] at he'
      subst he'
      rw [hh] at hqi
      exact h1 d hqi
    · exact h2 i d (by rw [hlen1]; omega) hqi e he'
open Classical in
theorem realP_factor : ∀ T (h h0 : List (Ans × Tr)), ∃ c : ENNReal, ∀ O : D → X,
    realP q (nxA A LT) O T h h0 = if cond q LT O h h0 then c else 0 := by
  intro T
  induction T with
  | zero =>
    intro h h0
    refine ⟨if h0 = h then 1 else 0, fun O => ?_⟩
    simp only [realP, PMF.pure_apply]
    by_cases e : h0 = h
    · subst e
      have : cond q LT O h0 h0 := by
        intro i d hi _ e he
        rw [List.getElem?_eq_none (by omega)] at he; simp at he
      simp [this]
    · simp [e]
  | succ T ih =>
    intro h h0
    by_cases hx : ∃ x, h0.take (h.length + 1) = nxA A LT h x
    · obtain ⟨x0, hx0⟩ := hx
      obtain ⟨c1, hc1⟩ := ih (nxA A LT h x0) h0
      have hval : ∀ (O : D → X) (x : X), realP q (nxA A LT) O T (nxA A LT h x) h0 =
          if nxA A LT h x = nxA A LT h x0 then (if cond q LT O (nxA A LT h x0) h0 then c1 else 0)
          else 0 := by
        intro O x
        split_ifs with e1 e2
        · rw [e1, hc1, if_pos e2]
        · rw [e1, hc1, if_neg e2]
        · by_contra hne
          obtain ⟨p1, -⟩ := realP_prefix q A LT O T _ _ hne
          apply e1
          have l1 : (nxA A LT h x).length = h.length + 1 := by simp [nxA]
          rw [l1] at p1; rw [← p1, hx0]
      cases hq : q h with
      | some d =>
        refine ⟨c1, fun O => ?_⟩
        simp only [realP, hq]
        rw [hval O (O d), cond_step q A LT O h h0 x0 hx0]
        by_cases e : nxA A LT h (O d) = nxA A LT h x0
        · have eLT : LT (O d) = LT x0 := by
            simpa [nxA] using e
          rw [if_pos e]
          have h' : ∀ d', q h = some d' → LT (O d') = LT x0 := by
            intro d' hd'; rw [hq] at hd'; cases hd'; exact eLT
          by_cases hc : cond q LT O (nxA A LT h x0) h0
          · rw [if_pos hc, if_pos ⟨h', hc⟩]
          · rw [if_neg hc, if_neg (fun x => hc x.2)]
        · have : ¬ LT (O d) = LT x0 := fun h' => e (by simp [nxA, h'])
          rw [if_neg e, if_neg (fun hc => this (hc.1 d hq))]
      | none =>
        refine ⟨∑' x, (PMF.uniformOfFintype X) x *
          (if nxA A LT h x = nxA A LT h x0 then c1 else 0), fun O => ?_⟩
        simp only [realP, hq, PMF.bind_apply]
        rw [cond_step q A LT O h h0 x0 hx0]
        simp only [hq, reduceCtorEq, false_imp_iff, implies_true, true_and]
        simp only [hval O]
        by_cases hc : cond q LT O (nxA A LT h x0) h0
        · simp only [hc, if_true]
        · simp [hc]
    · refine ⟨0, fun O => ?_⟩
      have z : realP q (nxA A LT) O (T + 1) h h0 = 0 := by
        by_contra hne
        obtain ⟨p1, p2⟩ := realP_prefix q A LT O (T + 1) h h0 hne
        apply hx
        have hlt : h.length < h0.length := by omega
        refine ⟨Classical.choice ⟨Classical.arbitrary X⟩, ?_⟩
        simp only [realP] at hne
        have key : ∀ x, realP q (nxA A LT) O T (nxA A LT h x) h0 ≠ 0 →
            h0.take (h.length + 1) = nxA A LT h x := by
          intro x hx'
          obtain ⟨q1, -⟩ := realP_prefix q A LT O T _ _ hx'
          have l1 : (nxA A LT h x).length = h.length + 1 := by simp [nxA]
          rwa [l1] at q1
        exfalso
        cases hq : q h with
        | some d => rw [hq] at hne; exact hx ⟨_, key _ hne⟩
        | none =>
          rw [hq] at hne
          simp only [PMF.bind_apply, ne_eq, ENNReal.tsum_eq_zero, not_forall, mul_eq_zero,
            not_or] at hne
          obtain ⟨x, -, hx'⟩ := hne
          exact hx ⟨x, key x hx'⟩
      rw [z]; simp
variable {Ω F : Type*} [Fintype Ω] [Nonempty Ω]
end OblivRAMLib2.SecXCond
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib2.SecXComb
open OblivRAMLib.ScanHT (unvisited_some queried_snoc unvisited_nil)
variable {w n K : ℕ}
theorem findKey_some {m : ℕ} (S : Fin m → Elem w) (k : Word w) (h : ∃ i v, S i = some (k, v)) :
    ∃ i, S i = some (k, (findKey S k).getD k) ∧ (findKey S k).isSome := by
  unfold findKey; rw [dif_pos h]
  exact ⟨Classical.choose h, Classical.choose_spec (Classical.choose_spec h), rfl⟩
theorem idealAnswer_some (I : Fin n → Elem w) (k : Word w) (h : ∃ i v, I i = some (k, v)) :
    ∃ i, I i = some (k, (idealAnswer I (some k)).getD k) ∧ (idealAnswer I (some k)).isSome := by
  simp only [idealAnswer]; rw [dif_pos h]
  exact ⟨Classical.choose h, Classical.choose_spec (Classical.choose_spec h), rfl⟩
end OblivRAMLib2.SecX
end
section
set_option autoImplicit false
namespace SmallX
open OblivRAMLib2.SecXComb
variable {n : ℕ}
abbrev GU (U : Finset (Fin n)) := {γ : Equiv.Perm (Fin n) // ∀ i, i ∉ U → γ i = i}
instance instFlatC3 (U : Finset (Fin n)) : Nonempty (GU U) := ⟨⟨1, fun _ _ => rfl⟩⟩
end SmallX
end
section
namespace OblivRAMLib2.ScanHT2
open OblivRAM OblivHT OblivRAMLib
variable {w : ℕ}
theorem ofNat_val {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := Nat.mod_eq_of_lt h
theorem ofNat_ne {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : a ≠ b) :
    Word.ofNat w a ≠ Word.ofNat w b := by
  intro h'; apply h; have := congrArg Fin.val h'; rwa [ofNat_val ha, ofNat_val hb] at this
theorem zero_eq_ofNat : Word.zero w = Word.ofNat w 0 := by ext; simp [Word.ofNat, Word.zero]
section words
variable (hw : 2 ≤ w)
include hw
theorem lt_pow {a : ℕ} (ha : a < 4) : a < 2 ^ w :=
  lt_of_lt_of_le ha (by calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw)
theorem one_ne_zero' : one w ≠ Word.zero w := by
  rw [zero_eq_ofNat]; exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem mt_iff (kq : Option (Word w)) (u x : Elem w) (hux : u = none ∨ u = x) :
    (encElem u 0 = one w ∧ encElem x 1 = lookupCmd kq 1 ∧ lookupCmd kq 2 = one w) ↔
      ∃ k v, kq = some k ∧ u = some (k, v) := by
  cases kq with
  | none =>
    simp only [lookupCmd, reduceCtorEq, false_and, exists_const, iff_false, not_and]
    intro _ _ h; exact one_ne_zero' hw (by simpa using h.symm)
  | some k =>
    rcases hux with rfl | rfl
    · simp only [encElem, reduceCtorEq, and_false, exists_const, iff_false, not_and]
      intro h; exact absurd h.symm (one_ne_zero' hw)
    · rcases u with _ | ⟨k', v'⟩
      · simp only [encElem, reduceCtorEq, and_false, exists_const, iff_false, not_and]
        intro h; exact absurd h.symm (one_ne_zero' hw)
      · simp [encElem, lookupCmd, one]
end words
def Mt {n : ℕ} (kq : Option (Word w)) (U : Fin n → Elem w) (i : Fin n) : Prop :=
  ∃ k v, kq = some k ∧ U i = some (k, v)
noncomputable def U' {n : ℕ} (kq : Option (Word w)) (U : Fin n → Elem w) : Fin n → Elem w := by
  classical exact fun i => if Mt kq U i then none else U i
def MemInv {n : ℕ} (X U : Fin n → Elem w) (m : Mem w) : Prop :=
  ∀ i : Fin n, m (3 * i) = encElem (U i) 0 ∧ m (3 * i + 1) = encElem (X i) 1 ∧
    m (3 * i + 2) = encElem (X i) 2
def Sub {n : ℕ} (U X : Fin n → Elem w) : Prop := ∀ i, U i = none ∨ U i = X i
theorem low_ne {i : Fin (960 + 3)} (hi : i.val < 3) (j : Fin (960 + 3)) (hj : 3 ≤ j.val) : i ≠ j := by
  intro h; subst h; omega
@[simp] theorem rd_low (r : Rg w) (i : Fin (960 + 3)) (p : ℕ) (v : Word w) (x : Fin (960 + 3))
    (hx : x.val < 3) (hi : 3 ≤ i.val) : rd r i p v x = r x := by
  simp only [rd]
  rw [Function.update_of_ne (low_ne hx iP (by simp [iP])), Function.update_of_ne (low_ne hx i hi)]
@[simp] theorem afterW_low (r : Rg w) (x : Fin (960 + 3)) (hx : x.val < 3) : afterW r x = r x := by
  simp only [afterW]
  rw [Function.update_of_ne (low_ne hx iP (by simp [iP])), Function.update_of_ne (low_ne hx iI (by simp [iI])),
    Function.update_of_ne (low_ne hx iA (by simp [iA])), Function.update_of_ne (low_ne hx iF (by simp [iF]))]
section loop
variable {n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ w) (kq : Option (Word w)) (r : Rg w) (m : Mem w)
  (X U : Fin n → Elem w)
include hw hn
theorem setIn_low' (i : Fin (960 + 3)) (hi : i.val < 3) :
    setIn r (lookupCmd kq) i = lookupCmd kq ⟨i, hi⟩ := by simp [setIn, hi]
theorem inv (hP : r iP = Word.zero w) (hI : r iI = Word.zero w) (hF : r iF = Word.zero w)
    (hm : MemInv X U m) (hs : Sub U X) :
    ∀ j ≤ n,
      (∀ i : Fin (960 + 3), i.val < 3 → (st (setIn r (lookupCmd kq), m) j).1 i = setIn r (lookupCmd kq) i) ∧
      (st (setIn r (lookupCmd kq), m) j).1 iP = Word.zero w ∧
      (st (setIn r (lookupCmd kq), m) j).1 iI = Word.ofNat w j ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w ∨ (st (setIn r (lookupCmd kq), m) j).1 iF = Word.zero w) ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w ↔ ∃ i : Fin n, i.val < j ∧ Mt kq U i) ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w →
        ∃ i : Fin n, i.val < j ∧ ∃ k, kq = some k ∧ U i = some (k, (st (setIn r (lookupCmd kq), m) j).1 iA)) ∧
      (∀ i : Fin n, (st (setIn r (lookupCmd kq), m) j).2 (3 * i) =
        encElem (if i.val < j then U' kq U i else U i) 0) ∧
      (∀ a, a % 3 ≠ 0 → (st (setIn r (lookupCmd kq), m) j).2 a = m a) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hlow : ∀ x : Fin (960 + 3), 3 ≤ x.val → setIn r (lookupCmd kq) x = r x := by
      intro x hx; simp [setIn]; omega
    refine ⟨fun i _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · show setIn r (lookupCmd kq) iP = _; rw [hlow iP (by simp [iP]), hP]
    · show setIn r (lookupCmd kq) iI = _; rw [hlow iI (by simp [iI]), hI, zero_eq_ofNat]
    · right; show setIn r (lookupCmd kq) iF = _; rw [hlow iF (by simp [iF]), hF]
    · show setIn r (lookupCmd kq) iF = _ ↔ _
      rw [hlow iF (by simp [iF]), hF]
      constructor
      · intro h; exact absurd h.symm (one_ne_zero' hw)
      · rintro ⟨_, h, _⟩; exact absurd h (Nat.not_lt_zero _)
    · show setIn r (lookupCmd kq) iF = _ → _
      rw [hlow iF (by simp [iF]), hF]; intro h; exact absurd h.symm (one_ne_zero' hw)
    · intro i; simp [st, (hm i).1]
  | succ j ih =>
    intro hj
    obtain ⟨h0, hP', hI', hF01, hFiff, hFA, hmf, hmo⟩ := ih (by omega)
    set p := st (setIn r (lookupCmd kq), m) j with hp
    rw [show st (setIn r (lookupCmd kq), m) (j + 1) = body p from rfl]
    have hjv : (p.1 iI).val = j := by rw [hI']; exact ofNat_val (by omega)
    have hjn : j < n := by omega
    set jj : Fin n := ⟨j, hjn⟩
    have e0 : p.2 (3 * j) = encElem (U jj) 0 := by
      have := hmf jj; simp only [jj, lt_irrefl, if_false] at this; exact this
    have e1 : p.2 (3 * j + 1) = encElem (X jj) 1 := by
      rw [hmo _ (by omega)]; exact (hm jj).2.1
    have e2 : p.2 (3 * j + 2) = encElem (X jj) 2 := by
      rw [hmo _ (by omega)]; exact (hm jj).2.2
    set r3 := rd (rd (rd p.1 iV0 1 (p.2 (3 * j))) iV1 2 (p.2 (3 * j + 1))) iV2 3 (p.2 (3 * j + 2))
      with hr3
    have hbody : body p = (afterW r3, Function.update p.2 (3 * j)
        (if mt r3 then Word.zero w else r3 iV0)) := by
      simp only [body, hjv, hr3]
    rw [hbody]
    have r3V0 : r3 iV0 = encElem (U jj) 0 := by rw [← e0]; simp [hr3, rd, iV0, iV1, iV2, iP]
    have r3V1 : r3 iV1 = encElem (X jj) 1 := by rw [← e1]; simp [hr3, rd, iV1, iV2, iP]
    have r3V2 : r3 iV2 = encElem (X jj) 2 := by rw [← e2]; simp [hr3, rd, iV2, iP]
    have r31 : r3 1 = lookupCmd kq 1 := by
      rw [hr3, rd_low _ iV2 _ _ 1 (by decide) (by simp [iV2]), rd_low _ iV1 _ _ 1 (by decide) (by simp [iV1]),
        rd_low _ iV0 _ _ 1 (by decide) (by simp [iV0])]
      rw [h0 1 (by decide), setIn_low' hw hn kq r 1 (by decide)]; rfl
    have r32 : r3 2 = lookupCmd kq 2 := by
      rw [hr3, rd_low _ iV2 _ _ 2 (by decide) (by simp [iV2]), rd_low _ iV1 _ _ 2 (by decide) (by simp [iV1]),
        rd_low _ iV0 _ _ 2 (by decide) (by simp [iV0])]
      rw [h0 2 (by decide), setIn_low' hw hn kq r 2 (by decide)]; rfl
    have hmt : mt r3 ↔ Mt kq U jj := by
      unfold mt; rw [r3V0, r3V1, r31, r32]; exact mt_iff hw kq (U jj) (X jj) (hs jj)
    have r3F : r3 iF = p.1 iF := by simp [hr3, rd, iF, iV0, iV1, iV2, iP]
    have r3A : r3 iA = p.1 iA := by simp [hr3, rd, iA, iV0, iV1, iV2, iP]
    have r3I : r3 iI = p.1 iI := by simp [hr3, rd, iI, iV0, iV1, iV2, iP]
    have aF : afterW r3 iF = if mt r3 then one w else p.1 iF := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iF ≠ iP), Function.update_of_ne (by decide : iF ≠ iI),
        Function.update_of_ne (by decide : iF ≠ iA), Function.update_self, r3F]
    have aA : afterW r3 iA = if mt r3 then encElem (X jj) 2 else p.1 iA := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iA ≠ iP), Function.update_of_ne (by decide : iA ≠ iI),
        Function.update_self, r3A, r3V2]
    have aI : afterW r3 iI = Word.ofNat w (j + 1) := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iI ≠ iP), Function.update_self, r3I, hjv]
    dsimp only
    refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [afterW_low _ i hi, hr3, rd_low _ iV2 _ _ i hi (by simp [iV2]), rd_low _ iV1 _ _ i hi (by simp [iV1]),
        rd_low _ iV0 _ _ i hi (by simp [iV0]), h0 i hi]
    · simp [afterW]
    · exact aI
    · rw [aF]; split_ifs
      · left; rfl
      · exact hF01
    · rw [aF]
      by_cases hm3 : mt r3
      · rw [if_pos hm3]
        simp only [true_iff]; exact ⟨jj, by simp [jj], hmt.mp hm3⟩
      · rw [if_neg hm3, hFiff]
        constructor
        · rintro ⟨i, hi, hM⟩; exact ⟨i, by omega, hM⟩
        · rintro ⟨i, hi, hM⟩
          refine ⟨i, ?_, hM⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hi
          · exfalso; apply hm3; apply hmt.mpr
            have : i = jj := Fin.ext hi
            rw [← this]; exact hM
    · rw [aF, aA]
      by_cases hm3 : mt r3
      · rw [if_pos hm3, if_pos hm3]; intro _
        obtain ⟨k, v, hk, hU⟩ := hmt.mp hm3
        refine ⟨jj, by simp [jj], k, hk, ?_⟩
        rcases hs jj with h | h
        · rw [h] at hU; cases hU
        · rw [hU] at h ⊢; rw [← h]; simp [encElem]
      · rw [if_neg hm3, if_neg hm3]; intro h
        obtain ⟨i, hi, hk⟩ := hFA h
        exact ⟨i, by omega, hk⟩
    · intro i
      by_cases hij : (i : ℕ) = j
      · have hi' : i = jj := Fin.ext hij
        rw [hij, Function.update_self, hi']
        simp only [jj, show j < j + 1 by omega, if_true, U']
        by_cases hM : Mt kq U jj
        · rw [if_pos (hmt.mpr hM), if_pos hM]; simp [encElem]
        · rw [if_neg (fun h => hM (hmt.mp h)), if_neg hM, r3V0]
      · rw [Function.update_of_ne (by omega), hmf i]
        have : (i : ℕ) < j ↔ (i : ℕ) < j + 1 := by omega
        simp only [this]
    · intro a ha
      rw [Function.update_of_ne (by omega), hmo a ha]
end loop
end OblivRAMLib2.ScanHT2
end
section
set_option autoImplicit false
namespace CombX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.SecX
variable {w n K : ℕ}
variable {Hk : Oracle w → Oracle w}
theorem LkX.ofCuckoo {M : Machine w K} {fuel j m s : ℕ}
    {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
    {St : (Fin n → Option (OblivHTSpec.Bins j)) → Finset (Fin n)}
    {tb te : Trace} {LT : OblivHTSpec.Bins j → Trace}
    (S : OblivHTSpec.CuckooSpec M Hk fuel j m s Rep St tb te LT) :
    LkX M fuel j (fun O k => OblivHTSpec.hsh j (Hk O) k) Rep te LT :=
  ⟨S.lookup, S.lookupNone, S.extract⟩
theorem BinSpec.toSpecB2 {M : Machine w K} {fuel j m s L : ℕ}
    {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ] {act : Equiv.Perm (Fin n) → Equiv.Perm Λ}
    {lay : (Fin n → Option (OblivHTSpec.Bins j)) → Λ → Fin L → Option (Fin n)}
    {stp : (Fin n → Option (OblivHTSpec.Bins j)) → Λ → Fin m → Option (Fin n)}
    {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
    {θ' : (Fin L → Bool) → Z → Fin n → Option (Fin L)}
    {Rep : Oracle w → (Fin L → Option (Fin n)) → (Fin n → Elem w) → Regs w K → Mem w → Prop}
    {te : Trace} {LT : OblivHTSpec.Bins j → Trace}
    (S : OblivHTSpec.BinSpec M Hk fuel j m s L Λ act lay stp ν Z κE θ' Rep te LT) :
    SpecB2 M fuel j m L (fun O k => OblivHTSpec.hsh j (Hk O) k) Λ act lay stp ν Z κE θ' Rep
      (fun O => OblivHTSpec.GoodC j s (Hk O)) te LT :=
  ⟨S.valid, S.equiv, S.theta, S.build, S.stashEnc, S.lookup, S.lookupNone, S.extract⟩
end CombX
end
section
set_option autoImplicit false
namespace CombX.Look
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl OblivRAMLib2.SecX SmallX
variable {w : ℕ}
section regs
variable (hw : 16 ≤ w)
include hw
theorem small_lt {k : ℕ} (hk : k < 65536) : k < 2 ^ w :=
  lt_of_lt_of_le hk (by
    calc 65536 = 2 ^ 16 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw)
theorem wd_val {k : ℕ} (hk : k < 65536) : (wd w k).val = k := Nat.mod_eq_of_lt (small_lt hw hk)
theorem wd_ne {a b : ℕ} (ha : a < 65536) (hb : b < 65536) (h : a ≠ b) : wd w a ≠ wd w b := by
  intro e; apply h; rw [← wd_val hw ha, ← wd_val hw hb, e]
end regs
end CombX.Look
end
section
set_option autoImplicit false
namespace CombX.Mult
open OptBins OblivCircuit
def dcnt (N b l : ℕ) : ℕ := if l ≤ N then N.choose l * b ^ (N - l) else 0
theorem dec_card (N b l : ℕ) :
    (Finset.univ.filter fun x : Fin ((b + 1) ^ N) => dec N b x = l).card = dcnt N b l := by
  classical
  let e : Fin ((b + 1) ^ N) ≃ (i : Fin (N + 1)) × Fin (blk N b i) :=
    (finCongr (blk_sum N b).symm).trans (finSigmaFinEquiv (n := blk N b)).symm
  have h1 : (Finset.univ.filter fun x : Fin ((b + 1) ^ N) => dec N b x = l).card =
      (Finset.univ.filter fun s : (i : Fin (N + 1)) × Fin (blk N b i) => (s.1 : ℕ) = l).card := by
    refine Finset.card_bij (fun x _ => e x) (fun x hx => ?_) (fun x _ y _ h => e.injective h)
      (fun s hs => ⟨e.symm s, ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      have : dec N b (e.symm s) = (e (e.symm s)).1 := rfl
      rw [this, Equiv.apply_symm_apply]; exact hs
  rw [h1, Finset.card_filter, Fintype.sum_sigma]
  have hi : ∀ i : Fin (N + 1), (∑ _x : Fin (blk N b i), if (i : ℕ) = l then 1 else 0) =
      if (i : ℕ) = l then blk N b i else 0 := fun i => by split_ifs <;> simp
  simp only [hi]
  unfold dcnt
  split_ifs with hl
  · rw [Finset.sum_eq_single ⟨l, by omega⟩]
    · simp [blk]
    · intro i _ hi; rw [if_neg]; intro h; exact hi (Fin.ext h)
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]; intro h; have := i.2; omega
theorem mapU_apply {α β : Type} [Fintype α] [Nonempty α] [DecidableEq β] (f : α → β) (y : β) :
    ((PMF.uniformOfFintype α).map f) y =
      ((Finset.univ.filter fun a => f a = y).card : ENNReal) * (Fintype.card α : ENNReal)⁻¹ := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = y
  · rw [if_pos h.symm, if_pos h]; simp
  · rw [if_neg (fun e => h e.symm), if_neg h]; simp
theorem kd_apply (N b l : ℕ) :
    kd N b l = (dcnt N b l : ENNReal) * (((b + 1) ^ N : ℕ) : ENNReal)⁻¹ := by
  unfold kd; rw [mapU_apply, dec_card, Fintype.card_fin]
theorem bind_cons_apply (p : PMF ℕ) (q : ℕ → PMF (List ℕ)) (l : ℕ) (t : List ℕ) :
    (p.bind fun l => (q l).map (l :: ·)) (l :: t) = p l * q l t := by
  rw [PMF.bind_apply, tsum_eq_single l]
  · rw [PMF.map_apply, tsum_eq_single t]
    · simp
    · intro t' ht'; rw [if_neg]; intro h; exact ht' (List.cons.inj h).2.symm
  · intro l' hl'
    rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.mpr fun a => ?_)
    rw [if_neg]; intro h; exact hl' (List.cons.inj h).1.symm
theorem bind_cons_nil (p : PMF ℕ) (q : ℕ → PMF (List ℕ)) :
    (p.bind fun l => (q l).map (l :: ·)) [] = 0 := by
  rw [PMF.bind_apply]
  refine ENNReal.tsum_eq_zero.mpr fun l => ?_
  rw [PMF.map_apply]
  exact mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.mpr fun a => by simp)
noncomputable def cntF (N B : ℕ) (t : List ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin N → Fin B => List.ofFn (load f) = t).card
noncomputable def cntV (N B : ℕ) (L : Fin B → ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin N → Fin B => load f = L).card
theorem cntF_ofFn (N B : ℕ) (L : Fin B → ℕ) : cntF N B (List.ofFn L) = cntV N B L := by
  unfold cntF cntV
  congr 1; ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => List.ofFn_injective h, fun h => by rw [h]⟩
theorem cntF_len (N B : ℕ) (t : List ℕ) (h : t.length ≠ B) : cntF N B t = 0 := by
  unfold cntF
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _ e
  apply h; rw [← e, List.length_ofFn]
theorem sum_load {N B : ℕ} (f : Fin N → Fin B) : ∑ j, load f j = N := by
  unfold load
  rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (f x))]
  simp
theorem cntV_sum_ne (N B : ℕ) (L : Fin B → ℕ) (h : ∑ j, L j ≠ N) : cntV N B L = 0 := by
  unfold cntV
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _ e
  apply h; rw [← e, sum_load]
theorem cntV_real (N B : ℕ) (L : Fin (B + 1) → ℕ) (h : ∑ j, L j = N) :
    (cntV N (B + 1) L : ℝ) = (N.factorial : ℝ) / ∏ j, ((L j).factorial : ℝ) := by
  have hm := load_multinomial N (B + 1) (Nat.succ_pos B) L h
  unfold uprob at hm
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hm
  have hB : ((B + 1 : ℕ) : ℝ) ^ N ≠ 0 := by positivity
  unfold cntV
  have := (div_left_inj' hB).mp hm
  convert this
theorem sum_cons (B l : ℕ) (L : Fin (B + 1) → ℕ) :
    ∑ j, (Fin.cons l L : Fin (B + 2) → ℕ) j = l + ∑ j, L j := by
  rw [Fin.sum_univ_succ]; simp
theorem cntV_cons (N B l : ℕ) (L : Fin (B + 1) → ℕ) :
    cntV N (B + 2) (Fin.cons l L) = dcnt N 1 l * cntV (N - l) (B + 1) L := by
  unfold dcnt
  simp only [one_pow, mul_one]
  by_cases hs : l + ∑ j, L j = N
  · have hl : l ≤ N := by omega
    rw [if_pos hl]
    have h1 := cntV_real N (B + 1) (Fin.cons l L) (by rw [sum_cons]; exact hs)
    have h2 := cntV_real (N - l) B L (by omega)
    have h3 := Nat.choose_mul_factorial_mul_factorial hl
    apply Nat.cast_injective (R := ℝ)
    push_cast
    rw [h1, h2]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hf : ∀ k : ℕ, (k.factorial : ℝ) ≠ 0 := fun k => by positivity
    have hp : (∏ i : Fin (B + 1), ((L i).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hf _
    rw [← h3]; push_cast
    field_simp
  · rw [cntV_sum_ne N (B + 2) _ (by rw [sum_cons]; exact hs)]
    split_ifs with hl
    · rw [cntV_sum_ne (N - l) (B + 1) L (by omega), mul_zero]
    · simp
theorem dcnt_zero (N l : ℕ) : dcnt N 0 l = if l = N then 1 else 0 := by
  unfold dcnt
  split_ifs with h1 h2 h2
  · subst h2; simp
  · rw [zero_pow (by omega), mul_zero]
  · omega
  · rfl
theorem seqL_eq (B N : ℕ) :
    seqL (B + 1) N = (PMF.uniformOfFintype (Fin N → Fin (B + 1))).map
      (fun f => List.ofFn (load f)) := by
  induction B generalizing N with
  | zero =>
    ext t
    rw [mapU_apply]
    simp only [seqL]
    rcases t with _ | ⟨l, t⟩
    · rw [bind_cons_nil]
      have := cntF_len N 1 [] (by simp)
      unfold cntF at this; rw [this]; simp
    · rw [bind_cons_apply, kd_apply, dcnt_zero]
      have hF : (Finset.univ.filter fun f : Fin N → Fin 1 => List.ofFn (load f) = l :: t).card =
          if l = N ∧ t = [] then 1 else 0 := by
        have hall : ∀ f : Fin N → Fin 1, List.ofFn (load f) = [N] := by
          intro f
          have := sum_load f
          simp only [Fin.sum_univ_one] at this
          simp [this]
        simp only [hall, List.cons.injEq]
        split_ifs with h
        · rw [Finset.filter_true_of_mem (fun f _ => ⟨h.1.symm, h.2.symm⟩)]; simp
        · rw [Finset.filter_false_of_mem (fun f _ e => h ⟨e.1.symm, e.2.symm⟩)]; simp
      rw [hF]
      simp only [Fintype.card_fun, Fintype.card_fin, one_pow, zero_add]
      by_cases hl : l = N
      · rw [if_pos hl]; subst hl
        simp only [Nat.sub_self, PMF.pure_apply, Nat.cast_one, one_mul, one_pow, inv_one]
        by_cases ht : t = []
        · simp [ht]
        · simp [ht]
      · rw [if_neg hl]; simp [hl]
  | succ B ih =>
    ext t
    rw [mapU_apply]
    rw [show seqL (B + 1 + 1) N = (kd N (B + 1)).bind fun l => (seqL (B + 1) (N - l)).map (l :: ·)
      from rfl]
    rcases t with _ | ⟨l, t⟩
    · rw [bind_cons_nil]
      have := cntF_len N (B + 2) [] (by simp)
      unfold cntF at this; rw [this]; simp
    · rw [bind_cons_apply, kd_apply, ih, mapU_apply]
      change _ = (cntF N (B + 2) (l :: t) : ENNReal) * _
      change _ * ((cntF (N - l) (B + 1) t : ENNReal) * _) = _
      simp only [Fintype.card_fun, Fintype.card_fin]
      by_cases ht : t.length = B + 1
      · obtain ⟨L, rfl⟩ : ∃ L : Fin (B + 1) → ℕ, List.ofFn L = t :=
          ⟨fun i => t[i.val]'(by rw [ht]; exact i.2),
            List.ext_getElem (by simp [ht]) (fun i _ _ => by simp only [List.getElem_ofFn])⟩
        have hc : l :: List.ofFn L = List.ofFn (Fin.cons l L : Fin (B + 2) → ℕ) := by
          rw [List.ofFn_succ]; simp
        rw [hc, cntF_ofFn, cntF_ofFn, cntV_cons]
        unfold dcnt
        split_ifs with hl
        · have e : ((B : ENNReal) + 1) ^ (N - l) * (((B : ENNReal) + 1) ^ (N - l))⁻¹ = 1 :=
            ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by simp))
          push_cast
          calc (N.choose l : ENNReal) * ((B : ENNReal) + 1) ^ (N - l) *
                (((B : ENNReal) + 1 + 1) ^ N)⁻¹ *
                ((cntV (N - l) (B + 1) L : ENNReal) * (((B : ENNReal) + 1) ^ (N - l))⁻¹)
              = (N.choose l : ENNReal) * (cntV (N - l) (B + 1) L : ENNReal) *
                  (((B : ENNReal) + 1 + 1) ^ N)⁻¹ *
                  (((B : ENNReal) + 1) ^ (N - l) * (((B : ENNReal) + 1) ^ (N - l))⁻¹) := by ring
            _ = _ := by rw [e, mul_one, one_pow, mul_one]
        · simp
      · rw [cntF_len _ _ _ ht, cntF_len _ _ _ (by simp; exact ht)]; simp
end CombX.Mult
end
section
set_option autoImplicit false
namespace CombX.Samp
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.Mult CombX.Loop
variable {w : ℕ}
theorem seqL_len : ∀ (B N : ℕ) (t : List ℕ), t ∈ (seqL B N).support → t.length = B := by
  intro B
  induction B with
  | zero => intro N t ht; simp [seqL] at ht; simp [ht]
  | succ B ih =>
    intro N t ht
    simp only [seqL, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ht
    obtain ⟨l, -, t', ht', rfl⟩ := ht
    simp [ih _ _ ht']
end CombX.Samp
end
section
set_option autoImplicit false
namespace CombX.Roles
open CombX.RouteA
theorem cntP_succ (P : ℕ → Prop) [DecidablePred P] (p : ℕ) :
    cntP P (p + 1) = cntP P p + if P p then 1 else 0 := by
  unfold cntP
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [Nat.add_zero]
theorem cntP_mono (P : ℕ → Prop) [DecidablePred P] {p p' : ℕ} (h : p ≤ p') :
    cntP P p ≤ cntP P p' :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr h))
theorem cntP_lt (P : ℕ → Prop) [DecidablePred P] {p p' : ℕ} (h : p < p') (hp : P p) :
    cntP P p < cntP P p' := by
  have := cntP_mono P (Nat.succ_le_of_lt h)
  rw [cntP_succ, if_pos hp] at this; omega
theorem cntP_inj (P : ℕ → Prop) [DecidablePred P] {p p' : ℕ} (hp : P p) (hp' : P p')
    (h : cntP P p = cntP P p') : p = p' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · have := cntP_lt P h1 hp; omega
  · have := cntP_lt P h1 hp'; omega
theorem cntP_surj (P : ℕ → Prop) [DecidablePred P] (n t : ℕ) (ht : t < cntP P n) :
    ∃ p < n, P p ∧ cntP P p = t := by
  classical
  have hmaps : ∀ p ∈ (Finset.range n).filter P, cntP P p ∈ Finset.range (cntP P n) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    exact Finset.mem_range.mpr (cntP_lt P hp.1 hp.2)
  have hinj : Set.InjOn (cntP P) ((Finset.range n).filter P : Set ℕ) := by
    intro p hp p' hp' h
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hp hp'
    exact cntP_inj P hp.2 hp'.2 h
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := (Finset.range n).filter P)
    (t := Finset.range (cntP P n)) (fun p hp => cntP P p) hmaps
    (fun a b ha hb h => hinj ha hb h) (by simp [cntP])
  obtain ⟨p, hp, hpt⟩ := hsurj t (Finset.mem_range.mpr ht)
  rw [Finset.mem_filter, Finset.mem_range] at hp
  exact ⟨p, hp.1, hp.2, hpt.symm⟩
variable (n B μ : ℕ) (L : ℕ → ℕ) (β : ℕ → ℕ)
theorem rk_eq (p : ℕ) : rk β p = cntP (fun x => β x = β p) p := rfl
variable {n B μ}
theorem rho_inj (hβ : ∀ p < n, β p < B) : Function.Injective (rho L β hβ (μ := μ)) := by
  intro p p' h
  unfold rho at h
  split_ifs at h with h1 h2 h2
  · simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    have hb := h.1
    have hr : cntP (fun x => β x = β p) p = cntP (fun x => β x = β p) p' := by
      rw [← rk_eq, h.2, rk_eq, hb]
    exact Fin.ext (cntP_inj (fun x => β x = β p) rfl hb.symm hr)
  · exact Fin.ext (cntP_inj _ h1 h2 (by simpa [ovr] using h))
theorem kept_bin (hβ : ∀ p < n, β p < B) (j : ℕ) (hL : L j ≤ cntL β n j) (hLμ : L j ≤ μ) :
    ((Finset.range n).filter fun p => β p = j ∧ kp μ L β p).card = L j := by
  classical
  have hmaps : ∀ p ∈ (Finset.range n).filter (fun p => β p = j ∧ kp μ L β p),
      rk β p ∈ Finset.range (L j) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have := hp.2.2.1; rw [hp.2.1] at this
    exact Finset.mem_range.mpr this
  apply le_antisymm
  · have hinj : ∀ a ∈ (Finset.range n).filter (fun p => β p = j ∧ kp μ L β p),
        ∀ b ∈ (Finset.range n).filter (fun p => β p = j ∧ kp μ L β p), rk β a = rk β b → a = b := by
      intro a ha b hb h
      rw [Finset.mem_filter] at ha hb
      have hab : β a = β b := ha.2.1.trans hb.2.1.symm
      rw [rk_eq, rk_eq, hab] at h
      exact cntP_inj (fun x => β x = β b) hab rfl h
    have := Finset.card_le_card_of_injOn (rk β) (fun a ha => hmaps a ha)
      (fun a ha b hb h => hinj a ha b hb h)
    simpa using this
  · have hsurj : ∀ t ∈ Finset.range (L j), ∃ p ∈ (Finset.range n).filter
        (fun p => β p = j ∧ kp μ L β p), t = rk β p := by
      intro t ht
      rw [Finset.mem_range] at ht
      obtain ⟨p, hpn, hpj, hpt⟩ := cntP_surj (fun x => β x = j) n t (by
        show t < cntL β n j; omega)
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpn, hpj, ?_⟩, ?_⟩
      · have e : rk β p = t := by rw [rk_eq, hpj]; exact hpt
        refine ⟨?_, ?_⟩ <;> rw [e] <;> [rw [hpj]; skip] <;> omega
      · rw [rk_eq, hpj]; exact hpt.symm
    have := Finset.card_le_card_of_surjOn (rk β) (fun t ht => by
      obtain ⟨p, hp, hpt⟩ := hsurj t ht
      exact ⟨p, hp, hpt.symm⟩)
    simpa using this
theorem kept_card (hβ : ∀ p < n, β p < B)
    (hG : ∀ j < B, L j ≤ cntL β n j ∧ L j ≤ μ) :
    ((Finset.range n).filter fun p => kp μ L β p).card = ∑ j ∈ Finset.range B, L j := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := β) (t := Finset.range B) (fun p hp => by
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hp
    simp only [Finset.coe_range, Set.mem_Iio]
    exact hβ p hp.1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [← kept_bin L β hβ j (hG j hj).1 (hG j hj).2, Finset.filter_filter]
  congr 1
  exact Finset.filter_congr fun p _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
theorem ovr_total (hβ : ∀ p < n, β p < B)
    (hG : ∀ j < B, L j ≤ cntL β n j ∧ L j ≤ μ) :
    ovr μ L β n + ∑ j ∈ Finset.range B, L j = n := by
  classical
  rw [← kept_card L β hβ hG]
  unfold ovr cntP
  have := Finset.card_filter_add_card_filter_not (s := Finset.range n)
    (fun p => kp μ L β p)
  simp only [Finset.card_range] at this
  omega
end CombX.Roles
end
section
namespace PerfORAM.Circ
open OblivCircuit
variable {W : Type}
theorem renC_cost (c : Circuit W) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).cost = c.cost := by
  simp [renC, Circuit.cost, Function.comp_def, renGate]
theorem renC_length (c : Circuit W) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).length = c.length := by simp [renC]
theorem cmpC_length (c : Circuit W) (m : ℕ) : (cmpC c m).length = c.length := renC_length _ _ _
end PerfORAM.Circ
end
section
set_option autoImplicit false
namespace CombX.Place
open OblivCircuit PerfORAM PerfORAM.Circ
variable {w : ℕ}
theorem placeC_length (c0 : Circuit (Word w)) (s n : ℕ) :
    (placeC c0 s n).length = c0.length + c0.cost := by
  simp [placeC, cmpC_length, fillC]
end CombX.Place
end
section
namespace PerfORAM
open OblivCircuit Circ
variable {w : ℕ}
noncomputable def RunD {W : Type} (c : Circuit W) (mem : ℕ → W) : PMF (ℕ → W) :=
  (PMF.uniformOfFintype c.Tape).map fun t => Circuit.run c t mem
theorem uniform_prod_bind {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    PMF.uniformOfFintype (A × B) =
      (PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype B).map fun b => (a, b) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp [Fintype.card_prod, ENNReal.mul_inv]
    · intro b' _ hb; simp [Ne.symm hb]
    · simp
  · intro a' _ ha
    rw [PMF.map_apply, tsum_fintype]
    simp [Ne.symm ha]
  · simp
theorem RunD_append {W : Type} (c₁ c₂ : Circuit W) (mem : ℕ → W) :
    RunD (c₁ ++ c₂) mem = (RunD c₁ mem).bind (RunD c₂) := by
  unfold RunD
  have : (fun t => Circuit.run (c₁ ++ c₂) t mem) =
      (fun p : c₁.Tape × c₂.Tape => Circuit.run c₂ p.2 (Circuit.run c₁ p.1 mem)) ∘ tapeAppend c₁ c₂ := by
    funext t; exact run_append c₁ c₂ t mem
  rw [this, map_uniform_equiv, uniform_prod_bind, PMF.map_bind, PMF.bind_map]
  congr 1; funext t₁
  rw [PMF.map_comp]; rfl
theorem RunD_det {W : Type} (c : Circuit W) (mem : ℕ → W) (m' : ℕ → W)
    (h : ∀ t, Circuit.run c t mem = m') : RunD c mem = PMF.pure m' := by
  unfold RunD
  have : (fun t => Circuit.run c t mem) = fun _ => m' := funext h
  rw [this]; exact PMF.map_const ..
end PerfORAM
end
section
set_option autoImplicit false
namespace CombX.Prune0
open OblivCircuit PerfORAM
variable {W : Type}
theorem apply_k0 (g : Gate W) (hg : g.k = 0) (mem : ℕ → W) (ρ : Fin g.m) : g.apply mem ρ = mem := by
  funext a
  unfold Gate.apply
  rw [dif_neg]
  rintro ⟨i, -⟩
  exact absurd i.2 (by omega)
theorem RunD_single (g : Gate W) (hg : g.k = 0) (mem : ℕ → W) : RunD [g] mem = PMF.pure mem :=
  RunD_det _ _ _ fun t => by simp [Circuit.run, apply_k0 g hg]
theorem RunD_prune : ∀ (c : Circuit W) (mem : ℕ → W), RunD (prune c) mem = RunD c mem := by
  intro c
  induction c with
  | nil => intro mem; rfl
  | cons g c ih =>
    intro mem
    by_cases hg : g.k = 0
    · have : prune (g :: c) = prune c := by simp [prune, hg]
      rw [this, ih, show g :: c = [g] ++ c from rfl, RunD_append, RunD_single g hg, PMF.pure_bind]
    · have : prune (g :: c) = [g] ++ prune c := by simp [prune, hg]
      rw [this, show g :: c = [g] ++ c from rfl, RunD_append, RunD_append]
      congr 1; funext m; exact ih m
theorem prune_cost : ∀ c : Circuit W, Circuit.cost (prune c) = Circuit.cost c := by
  intro c
  induction c with
  | nil => rfl
  | cons g c ih =>
    by_cases hg : g.k = 0
    · simp only [prune, List.filter_cons, hg, ne_eq, not_true_eq_false, decide_false] at ih ⊢
      simp [Circuit.cost, hg] at ih ⊢; exact ih
    · simp only [prune, List.filter_cons, hg, ne_eq, not_false_eq_true, decide_true] at ih ⊢
      simp [Circuit.cost] at ih ⊢; exact ih
theorem prune_length : ∀ c : Circuit W, (prune c).length ≤ Circuit.cost c := by
  intro c
  induction c with
  | nil => simp [prune]
  | cons g c ih =>
    by_cases hg : g.k = 0
    · simp only [prune, List.filter_cons, hg, ne_eq, not_true_eq_false, decide_false] at ih ⊢
      simp [Circuit.cost] at ih ⊢; omega
    · simp only [prune, List.filter_cons, hg, ne_eq, not_false_eq_true, decide_true] at ih ⊢
      simp [Circuit.cost] at ih ⊢; omega
theorem uprob_toReal {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop) :
    ((PMF.uniformOfFintype α).toOuterMeasure {a | P a}).toReal = uprob P := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  unfold uprob
  rw [ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  congr 2
  rw [Fintype.card_subtype]
  rfl
theorem prune_len_cost (c : Circuit W) : (prune c).length ≤ (prune c).cost := by
  rw [prune_cost]; exact prune_length c
theorem exists_tape (c : Circuit W) (t : (prune c).Tape) (mem : ℕ → W) :
    ∃ t0 : c.Tape, Circuit.run c t0 mem = Circuit.run (prune c) t mem := by
  have h : Circuit.run (prune c) t mem ∈ (RunD (prune c) mem).support := by
    unfold RunD; rw [PMF.support_map]; exact ⟨t, PMF.mem_support_uniformOfFintype t, rfl⟩
  rw [RunD_prune] at h
  unfold RunD at h; rw [PMF.support_map] at h
  obtain ⟨t0, -, h0⟩ := h
  exact ⟨t0, h0⟩
theorem map_uniform_run {A : Type} [Fintype A] [Nonempty A] (c : Circuit W) (M : A → ℕ → W) :
    (PMF.uniformOfFintype (A × c.Tape)).map (fun ω => (ω.1, Circuit.run c ω.2 (M ω.1))) =
      (PMF.uniformOfFintype A).bind fun a => (RunD c (M a)).map fun x => (a, x) := by
  rw [uniform_prod_bind, PMF.map_bind]
  congr 1; funext a
  unfold RunD
  rw [PMF.map_comp, PMF.map_comp]; rfl
theorem uprob_prune {A : Type} [Fintype A] [Nonempty A] (c : Circuit W) (M : A → ℕ → W)
    (P : A → (ℕ → W) → Prop) :
    uprob (fun ω : A × (prune c).Tape => P ω.1 (Circuit.run (prune c) ω.2 (M ω.1))) =
      uprob (fun ω : A × c.Tape => P ω.1 (Circuit.run c ω.2 (M ω.1))) := by
  rw [← uprob_toReal, ← uprob_toReal]
  have e : ∀ (d : Circuit W),
      (PMF.uniformOfFintype (A × d.Tape)).toOuterMeasure
        {ω | P ω.1 (Circuit.run d ω.2 (M ω.1))} =
      ((PMF.uniformOfFintype A).bind fun a => (RunD d (M a)).map fun x => (a, x)).toOuterMeasure
        {p | P p.1 p.2} := by
    intro d
    rw [← map_uniform_run, PMF.toOuterMeasure_map_apply]; rfl
  rw [e, e]
  simp only [RunD_prune]
end CombX.Prune0
end
section
set_option autoImplicit false
namespace CombX.Compact
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Place SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit Rec readRecs loadRecs)
variable {w : ℕ}
theorem tc_ex (w n : ℕ) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧ c.cost ≤ 2 ^ 1000 * 3 * n ∧
      ∃ σ : (Fin n → Bool) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w 3) (t : c.Tape),
        n < 2 ^ w → readRecs w 3 n 0 (c.run t (loadRecs x)) =
          x ∘ σ (fun i => mkC (OptCompact.header (by norm_num) (x i))) ∧
        OptCompact.IsTightCompaction (fun r => mkC (OptCompact.header (by norm_num) r)) x
          (readRecs w 3 n 0 (c.run t (loadRecs x))) := by
  by_cases hn : n < 2 ^ w
  · obtain ⟨c, h1, h2, h3, σ, h4⟩ := OptCompact.tight_compaction w 3 n (by norm_num) mkC hn
    exact ⟨c, h1, h2, h3, σ, fun x t _ => h4 x t⟩
  · exact ⟨[], fun _ h => by simp at h, fun _ h => by simp at h, by simp [Circuit.cost],
      fun _ => Equiv.refl _, fun x t h => absurd h hn⟩
theorem cTC_cost (w n : ℕ) : (cTC w n).cost ≤ 2 ^ 1000 * 3 * n := by
  unfold cTC; rw [CombX.Prune0.prune_cost]; exact (Classical.epsilon_spec (tc_ex w n)).2.2.1
theorem cTC_len (w n : ℕ) : (cTC w n).length ≤ (cTC w n).cost := CombX.Prune0.prune_len_cost _
theorem tc_out (n : ℕ) (hn : n < 2 ^ w) (x : Fin n → Rec w 3) (u : (cTC w n).Tape) :
    OptShuffle.output (cTC w n) u x = x ∘ σTC w n (mks x) ∧
      OptCompact.IsTightCompaction (fun r => mkC (OptCompact.header (by norm_num) r)) x
        (x ∘ σTC w n (mks x)) := by
  obtain ⟨u0, hu0⟩ := CombX.Prune0.exists_tape _ u (loadRecs x)
  have h := Classical.epsilon_spec (Classical.epsilon_spec (tc_ex w n)).2.2.2 x u0 hn
  unfold OptShuffle.output
  rw [show Circuit.run (cTC w n) u (loadRecs x) = _ from hu0.symm]
  exact ⟨h.1, h.1 ▸ h.2⟩
end CombX.Compact
end
section
set_option autoImplicit false
namespace CombX.RDLoop
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Place CombX.Compact CombX.Loop SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit Rec readRecs loadRecs)
variable {w : ℕ}
theorem rd_ex (w μ : ℕ) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧ c.cost ≤ 2 ^ 1002 * 3 * μ ∧
      (μ < 2 ^ w → ∀ (dum : Rec w 3) (x y : Fin μ → Rec w 3),
        (∀ i, mkC (OptCompact.header (by norm_num) (x i)) = false → x i = dum) →
        OblivCircuit.uprob (fun ω : {π : Equiv.Perm (Fin μ) //
              ∀ i, mkC (OptCompact.header (by norm_num) (x i)) = false → π i = i} × c.Tape =>
            OptShuffle.output c ω.2 (x ∘ ω.1.1) = y) =
          OblivCircuit.uprob (fun π : Equiv.Perm (Fin μ) => x ∘ π = y)) := by
  by_cases hn : μ < 2 ^ w
  · obtain ⟨c, h1, h2, h3, h4⟩ := OptShuffle.intersperse_rd w 3 μ (by norm_num) mkC hn
    exact ⟨c, h1, h2, h3, fun _ => h4⟩
  · exact ⟨[], fun _ h => by simp at h, fun _ h => by simp at h, by simp [Circuit.cost],
      fun h => absurd h hn⟩
theorem cRD_cost (w μ : ℕ) : (cRD w μ).cost ≤ 2 ^ 1002 * 3 * μ := by
  unfold cRD; rw [CombX.Prune0.prune_cost]; exact (Classical.epsilon_spec (rd_ex w μ)).2.2.1
theorem cRD_len (w μ : ℕ) : (cRD w μ).length ≤ (cRD w μ).cost := CombX.Prune0.prune_len_cost _
theorem cRD_law (w μ : ℕ) (h : μ < 2 ^ w) (dum : Rec w 3) (x y : Fin μ → Rec w 3)
    (hx : ∀ i, mkC (OptCompact.header (by norm_num) (x i)) = false → x i = dum) :
    OblivCircuit.uprob (fun ω : {π : Equiv.Perm (Fin μ) //
          ∀ i, mkC (OptCompact.header (by norm_num) (x i)) = false → π i = i} × (cRD w μ).Tape =>
        OptShuffle.output (cRD w μ) ω.2 (x ∘ ω.1.1) = y) =
      OblivCircuit.uprob (fun π : Equiv.Perm (Fin μ) => x ∘ π = y) := by
  have key : ∀ (A : Type) [Fintype A] [Nonempty A] (M : A → ℕ → Word w)
      (P : A → (ℕ → Word w) → Prop),
      OblivCircuit.uprob (fun ω : A × (cRD w μ).Tape => P ω.1 (Circuit.run (cRD w μ) ω.2 (M ω.1))) =
        OblivCircuit.uprob (fun ω : A × (cRD0 w μ).Tape =>
          P ω.1 (Circuit.run (cRD0 w μ) ω.2 (M ω.1))) :=
    fun A _ _ M P => CombX.Prune0.uprob_prune _ M P
  have h0 := (Classical.epsilon_spec (rd_ex w μ)).2.2.2 h dum x y hx
  haveI : Nonempty {π : Equiv.Perm (Fin μ) //
      ∀ i, mkC (OptCompact.header (by norm_num) (x i)) = false → π i = i} := ⟨⟨1, fun _ _ => rfl⟩⟩
  unfold OptShuffle.output at h0 ⊢
  rw [← h0]
  convert key {π : Equiv.Perm (Fin μ) // ∀ i, mkC (OptCompact.header _ (x i)) = false → π i = i}
    (fun a => loadRecs (x ∘ ⇑a.1)) (fun _ mem => readRecs w 3 μ 0 mem = y) using 2
  all_goals first | rfl | exact Subsingleton.elim _ _ | exact HEq.rfl | exact Subsingleton.helim rfl _ _
end CombX.RDLoop
end
section
set_option autoImplicit false
namespace CombX.RDUnif
open OblivCircuit CombX.Compact CombX.RDLoop
section avg
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
theorem sum_avg (H : Finset G) (S : G → Finset G) (hn : ∀ ρ, (S ρ).Nonempty)
    (hc : ∀ ρ ∈ H, ∀ π ∈ S ρ, ρ * π ∈ H ∧ S (ρ * π) = S ρ ∧ π⁻¹ ∈ S ρ) (g : G → ENNReal) :
    ∑ ρ ∈ H, ∑ π ∈ S ρ, ((S ρ).card : ENNReal)⁻¹ * g (ρ * π) = ∑ ρ ∈ H, g ρ := by
  have e1 : ∑ ρ ∈ H, ∑ π ∈ S ρ, ((S ρ).card : ENNReal)⁻¹ * g (ρ * π) =
      ∑ x ∈ H.sigma S, ((S (x.1 * x.2)).card : ENNReal)⁻¹ * g (x.1 * x.2) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun ρ hρ => Finset.sum_congr rfl fun π hπ => ?_
    rw [(hc ρ hρ π hπ).2.1]
  have e2 : ∑ x ∈ H.sigma S, ((S (x.1 * x.2)).card : ENNReal)⁻¹ * g (x.1 * x.2) =
      ∑ x ∈ H.sigma S, ((S x.1).card : ENNReal)⁻¹ * g x.1 := by
    refine Finset.sum_bij' (fun x _ => (⟨x.1 * x.2, x.2⁻¹⟩ : Σ _ : G, G))
      (fun x _ => (⟨x.1 * x.2, x.2⁻¹⟩ : Σ _ : G, G)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨ρ, π⟩ hx
      rw [Finset.mem_sigma] at hx ⊢
      obtain ⟨h1', h2', h3'⟩ := hc ρ hx.1 π hx.2
      exact ⟨h1', by rw [h2']; exact h3'⟩
    · rintro ⟨ρ, π⟩ hx
      rw [Finset.mem_sigma] at hx ⊢
      obtain ⟨h1', h2', h3'⟩ := hc ρ hx.1 π hx.2
      exact ⟨h1', by rw [h2']; exact h3'⟩
    · rintro ⟨ρ, π⟩ _; simp
    · rintro ⟨ρ, π⟩ _; simp
    · rintro ⟨ρ, π⟩ _; rfl
  rw [e1, e2, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hne : ((S ρ).card : ENNReal) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (hn ρ)).ne'
  rw [ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _), one_mul]
theorem avg_right (H : Finset G) (hH : H.Nonempty) (S : G → Finset G) (hn : ∀ ρ, (S ρ).Nonempty)
    (hc : ∀ ρ ∈ H, ∀ π ∈ S ρ, ρ * π ∈ H ∧ S (ρ * π) = S ρ ∧ π⁻¹ ∈ S ρ) {α : Type*}
    (F : G → PMF α) :
    (PMF.uniformOfFinset H hH).bind F =
      (PMF.uniformOfFinset H hH).bind (fun ρ =>
        (PMF.uniformOfFinset (S ρ) (hn ρ)).bind fun π => F (ρ * π)) := by
  have l1 : ∀ (s : Finset G) (hs : s.Nonempty) (f : G → ENNReal),
      ∑' x : G, PMF.uniformOfFinset s hs x * f x = (s.card : ENNReal)⁻¹ * ∑ x ∈ s, f x := by
    intro s hs f
    rw [tsum_fintype]
    simp only [PMF.uniformOfFinset_apply]
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun x => x ∉ s)
      (fun x hx => by rw [if_neg (Finset.mem_filter.mp hx).2, zero_mul]), add_zero]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun x hx => by rw [if_pos hx]
  ext a
  rw [PMF.bind_apply, PMF.bind_apply, l1, l1]
  congr 1
  have : ∀ ρ, (PMF.uniformOfFinset (S ρ) (hn ρ)).bind (fun π => F (ρ * π)) a =
      ∑ π ∈ S ρ, ((S ρ).card : ENNReal)⁻¹ * F (ρ * π) a := by
    intro ρ; rw [PMF.bind_apply, l1, Finset.mul_sum]
  simp only [this]
  exact (sum_avg H S hn hc (fun ρ => F ρ a)).symm
end avg
section rd
variable {w μ : ℕ}
def isDum (x : Fin μ → Rec w 3) (i : Fin μ) : Prop :=
  mkC (OptCompact.header (by norm_num) (x i)) = false
open Classical in
noncomputable def SF (y : Fin μ → Rec w 3) : Finset (Equiv.Perm (Fin μ)) :=
  Finset.univ.filter fun π => ∀ i, isDum y i → π i = i
theorem one_mem_SF (y : Fin μ → Rec w 3) : (1 : Equiv.Perm (Fin μ)) ∈ SF y := by
  classical
  unfold SF; simp
theorem SF_ne (y : Fin μ → Rec w 3) : (SF y).Nonempty := ⟨1, one_mem_SF y⟩
theorem mem_SF (y : Fin μ → Rec w 3) (π : Equiv.Perm (Fin μ)) :
    π ∈ SF y ↔ ∀ i, isDum y i → π i = i := by
  classical
  unfold SF; simp
theorem map_unif_toReal {T Ω : Type*} [Fintype T] [Nonempty T] (F : T → Ω) (y : Ω) :
    ((PMF.uniformOfFintype T).map F y).toReal = uprob (fun t => F t = y) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  unfold uprob
  simp only [ENNReal.toReal_natCast, div_eq_mul_inv]
  simp_rw [eq_comm (a := y)]
theorem map_unif_eq {T T' Ω : Type*} [Fintype T] [Nonempty T] [Fintype T'] [Nonempty T']
    (F : T → Ω) (F' : T' → Ω) (h : ∀ y, uprob (fun t => F t = y) = uprob (fun t => F' t = y)) :
    (PMF.uniformOfFintype T).map F = (PMF.uniformOfFintype T').map F' := by
  ext y
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    map_unif_toReal, map_unif_toReal]
  exact h y
theorem unif_subtype {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    [Nonempty {x // x ∈ s}] :
    (PMF.uniformOfFintype {x // x ∈ s}).map Subtype.val = PMF.uniformOfFinset s hs := by
  ext a
  rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFinset_apply]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_coe]
  by_cases ha : a ∈ s
  · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb => by
      rw [if_neg (fun h => hb (Subtype.ext h.symm))]) (by simp), if_pos rfl, if_pos ha]
  · rw [if_neg ha]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    intro h; exact ha (by rw [h]; exact b.2)
abbrev SP (y : Fin μ → Rec w 3) : Type :=
  {π : Equiv.Perm (Fin μ) // ∀ i, mkC (OptCompact.header (by norm_num) (y i)) = false → π i = i}
theorem rd_fixed (hμ : μ < 2 ^ w) (dum : Rec w 3) (y : Fin μ → Rec w 3)
    (hy : ∀ i, isDum y i → y i = dum) :
    (PMF.uniformOfFinset (SF y) (SF_ne y)).bind (fun π : Equiv.Perm (Fin μ) =>
      (PMF.uniformOfFintype (cRD w μ).Tape).map fun u => OptShuffle.output (cRD w μ) u (y ∘ ⇑π)) =
    (PMF.uniformOfFintype (Equiv.Perm (Fin μ))).map fun π : Equiv.Perm (Fin μ) => y ∘ ⇑π := by
  classical
  have : Nonempty {π : Equiv.Perm (Fin μ) //
      ∀ i, mkC (OptCompact.header (by norm_num) (y i)) = false → π i = i} := ⟨⟨1, fun _ _ => rfl⟩⟩
  have : Nonempty {x // x ∈ SF y} := ⟨⟨1, one_mem_SF y⟩⟩
  have hlaw := cRD_law w μ hμ dum y
  have e0 : (PMF.uniformOfFintype ({π : Equiv.Perm (Fin μ) //
      ∀ i, mkC (OptCompact.header (by norm_num) (y i)) = false → π i = i} × (cRD w μ).Tape)).map
      (fun ω : SP y × (cRD w μ).Tape => OptShuffle.output (cRD w μ) ω.2 (y ∘ ⇑ω.1.1)) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin μ))).map fun π : Equiv.Perm (Fin μ) => y ∘ ⇑π := by
    apply map_unif_eq
    intro z
    have := hlaw z hy
    convert this using 2
  rw [← e0]
  let e : {π : Equiv.Perm (Fin μ) //
      ∀ i, mkC (OptCompact.header (by norm_num) (y i)) = false → π i = i} ≃ {x // x ∈ SF y} :=
    { toFun := fun p => ⟨p.1, (mem_SF y p.1).mpr p.2⟩
      invFun := fun p => ⟨p.1, (mem_SF y p.1).mp p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [OblivRAMLib.uniform_prod, PMF.map_bind]
  rw [← unif_subtype (SF y) (SF_ne y), PMF.bind_map]
  rw [← OblivRAMLib.uniform_map_equiv e, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  simp only [Function.comp_apply, PMF.map_comp]
  rfl
theorem isDum_comp (y : Fin μ → Rec w 3) (π : Equiv.Perm (Fin μ)) (hπ : π ∈ SF y) (i : Fin μ) :
    isDum (y ∘ ⇑π) i ↔ isDum y i := by
  rw [mem_SF] at hπ
  constructor
  · intro h
    by_contra hi
    have h2 : π (π i) = π i := hπ (π i) h
    have : π i = i := π.injective h2
    exact hi (by rw [← this]; exact h)
  · intro h
    show isDum y (π i)
    rw [hπ i h]; exact h
theorem SF_comp (y : Fin μ → Rec w 3) (π : Equiv.Perm (Fin μ)) (hπ : π ∈ SF y) :
    SF (y ∘ ⇑π) = SF y := by
  ext σ
  rw [mem_SF, mem_SF]
  exact forall_congr' fun i => by rw [isDum_comp y π hπ i]
theorem rd_unif (hμ : μ < 2 ^ w) (dum : Rec w 3) (x : Fin μ → Rec w 3)
    (hx : ∀ i, isDum x i → x i = dum) (H : Finset (Equiv.Perm (Fin μ))) (hH : H.Nonempty)
    (hHc : ∀ ρ ∈ H, ∀ π ∈ SF (x ∘ ⇑ρ), ρ * π ∈ H) :
    (PMF.uniformOfFinset H hH).bind (fun ρ : Equiv.Perm (Fin μ) =>
      (PMF.uniformOfFintype (cRD w μ).Tape).map fun u => OptShuffle.output (cRD w μ) u (x ∘ ⇑ρ)) =
    (PMF.uniformOfFintype (Equiv.Perm (Fin μ))).map fun π : Equiv.Perm (Fin μ) => x ∘ ⇑π := by
  classical
  rw [avg_right H hH (fun ρ => SF (x ∘ ⇑ρ)) (fun ρ => SF_ne _)
    (fun ρ hρ π hπ => ⟨hHc ρ hρ π hπ, by
      show SF (x ∘ ⇑(ρ * π)) = SF (x ∘ ⇑ρ)
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc]; exact SF_comp _ π hπ, by
      rw [mem_SF] at hπ ⊢
      intro i hi
      have := hπ i hi
      rw [Equiv.Perm.inv_eq_iff_eq]; exact this.symm⟩)]
  apply OblivRAMLib.bind_const_eq
  intro ρ
  have hy : ∀ i, isDum (x ∘ ⇑ρ) i → (x ∘ ⇑ρ) i = dum := fun i hi => hx (ρ i) hi
  have e := rd_fixed hμ dum (x ∘ ⇑ρ) hy
  have e' : (PMF.uniformOfFinset (SF (x ∘ ⇑ρ)) (SF_ne _)).bind (fun π : Equiv.Perm (Fin μ) =>
      (PMF.uniformOfFintype (cRD w μ).Tape).map fun u =>
        OptShuffle.output (cRD w μ) u (x ∘ ⇑(ρ * π))) =
      (PMF.uniformOfFinset (SF (x ∘ ⇑ρ)) (SF_ne _)).bind (fun π : Equiv.Perm (Fin μ) =>
      (PMF.uniformOfFintype (cRD w μ).Tape).map fun u =>
        OptShuffle.output (cRD w μ) u ((x ∘ ⇑ρ) ∘ ⇑π)) := by
    simp only [Equiv.Perm.coe_mul, Function.comp_assoc]
  rw [e', e]
  have := OblivRAMLib.uniform_map_equiv (Equiv.mulLeft ρ)
  have h2 : (fun π : Equiv.Perm (Fin μ) => (x ∘ ⇑ρ) ∘ ⇑π) =
      (fun π : Equiv.Perm (Fin μ) => x ∘ ⇑π) ∘ ⇑(Equiv.mulLeft ρ) := by
    funext π; rfl
  rw [h2, ← PMF.map_comp, this]
end rd
end CombX.RDUnif
end
section
set_option autoImplicit false
namespace CombX.PiF
variable {α β : Type*}
theorem piF_succ (B : ℕ) (μ : Fin (B + 1) → PMF α) :
    piF (B + 1) μ = (μ 0).bind fun a => (piF B (fun j => μ j.succ)).map (Fin.cons a) := rfl
theorem mem_support_piF : ∀ (B : ℕ) (μ : Fin B → PMF α) (a : Fin B → α),
    a ∈ (piF B μ).support → ∀ j, a j ∈ (μ j).support
  | 0, _, _, _ => fun j => j.elim0
  | B + 1, μ, a, ha => by
    rw [piF_succ, PMF.mem_support_bind_iff] at ha
    obtain ⟨a0, h0, h1⟩ := ha
    rw [PMF.support_map] at h1
    obtain ⟨a', h2, rfl⟩ := h1
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using h0
    · simpa using mem_support_piF B _ a' h2 j
end CombX.PiF
end
section
set_option autoImplicit false
namespace CombX.FictBins
open OblivRAM OblivHT CombX.Roles CombX.RoleMem CombX.RDUnif CombX.RouteAll
variable {w n B μ : ℕ}
theorem rinv_some {R : Type} (Ro : Fin n → R) (hRo : Function.Injective Ro) (i : Fin n) :
    rinv Ro (Ro i) = some i := by
  unfold rinv
  rw [dif_pos ⟨i, rfl⟩]
  exact congrArg some (hRo (Classical.choose_spec (⟨i, rfl⟩ : ∃ i', Ro i' = Ro i)))
theorem rinv_none {R : Type} (Ro : Fin n → R) (r : R) (h : ∀ i, Ro i ≠ r) : rinv Ro r = none := by
  unfold rinv; rw [dif_neg (fun ⟨i, hi⟩ => h i hi)]
theorem loadArr_rec (J : Fin n → Elem w) (p i : ℕ) (hp : p < n) (hi : i < 3) :
    loadArr J (3 * p + i) = encElem (J ⟨p, hp⟩) ⟨i, hi⟩ := by
  unfold loadArr
  rw [dif_pos (by omega)]
  have e1 : (3 * p + i) / 3 = p := by omega
  have e2 : (3 * p + i) % 3 = i := by omega
  congr 2
  exact Fin.ext e1
end CombX.FictBins
end
section
set_option autoImplicit false
namespace CombX.FictRD
open OblivRAM OblivHT CombX.Compact CombX.Roles CombX.RDUnif CombX.RDBins CombX.FictBins CombX.PiF CombX.RDLoop
variable {w n : ℕ}
theorem encElem_none_isDum (hw : 1 ≤ w) {μ : ℕ} (x : Fin μ → OblivCircuit.Rec w 3) (s : Fin μ)
    (h : x s = encElem none) : isDum x s := by
  unfold isDum mkC OptCompact.header
  rw [h]
  apply decide_eq_false
  intro e
  have := congrArg Fin.val e
  simp only [encElem, Word.zero, Word.ofNat] at this
  have h2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  omega
theorem isDum_enc (hw : 1 ≤ w) {μ : ℕ} (e : Fin μ → Elem w) (s : Fin μ)
    (h : isDum (fun s => encElem (e s)) s) : encElem (e s) = encElem none := by
  rcases he : e s with _ | ⟨k, v⟩
  · rfl
  · exfalso
    unfold isDum mkC OptCompact.header at h
    simp only [he, encElem, decide_eq_false_iff_not] at h
    exact h rfl
end CombX.FictRD
end
section
set_option autoImplicit false
namespace CombX.CopyORP
open OblivCircuit PerfORAM PerfORAM.Circ
variable {w : ℕ}
section orp
variable (hORP : ORPStmt) (m d : ℕ)
theorem orpG_cost : (orpG hORP w m d).cost ≤ 2 * bsz m := by
  unfold orpG; rw [renC_cost]; unfold cORP; rw [CombX.Prune0.prune_cost]
  exact (Classical.choose_spec (orp_ex hORP w m)).2.2.1
theorem orpG_length : (orpG hORP w m d).length = (cORP hORP w m).length := renC_length _ _ _
theorem orpG_len : (orpG hORP w m d).length ≤ (orpG hORP w m d).cost := by
  rw [orpG_length]; unfold orpG; rw [renC_cost]; exact CombX.Prune0.prune_len_cost _
end orp
end CombX.CopyORP
end
section
set_option autoImplicit false
namespace CombX.PileIn
open OblivRAM OblivHT CombX.Compact PerfORAM
open OblivCircuit (Rec readRecs)
variable {w : ℕ}
theorem tc_tail {α : Type} {n : ℕ} (mark : α → Bool) (x y : Fin n → α)
    (h : OptCompact.IsTightCompaction mark x y) (N : ℕ)
    (hN : (Finset.univ.filter fun i => mark (x i) = true).card ≤ N) (i : Fin n) (hi : N ≤ i.val) :
    mark (y i) = false := by
  classical
  by_contra hm
  rw [Bool.not_eq_false] at hm
  obtain ⟨σ, rfl⟩ := h.1
  have hle : (Finset.univ.filter fun k : Fin n => k ≤ i).card ≤
      (Finset.univ.filter fun k => mark ((x ∘ ⇑σ) k) = true).card :=
    Finset.card_le_card fun k hk => by
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, h.2 k i hk.2 hm⟩
  have hc1 : (Finset.univ.filter fun k : Fin n => k ≤ i).card = i.val + 1 := by
    have : (Finset.univ.filter fun k : Fin n => k ≤ i) = Finset.Iic i := by ext; simp
    rw [this, Fin.card_Iic]
  have hc2 : (Finset.univ.filter fun k => mark ((x ∘ ⇑σ) k) = true).card =
      (Finset.univ.filter fun i => mark (x i) = true).card := by
    apply Finset.card_bij (fun k _ => σ k)
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
    · intro a _ b _ h; exact σ.injective h
    · intro b hb
      refine ⟨σ.symm b, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      simpa using hb
  omega
theorem decElem_encElem (hw : 1 ≤ w) (e : Elem w) : decElem (encElem e) = e := by
  rcases e with _ | ⟨k, v⟩
  · unfold decElem encElem
    rw [if_neg]
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    have h2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    omega
  · simp [decElem, encElem]
theorem mkC_enc (hw : 1 ≤ w) (e : Elem w) :
    mkC (OptCompact.header (by norm_num) (encElem e)) = e.isSome := by
  rcases e with _ | ⟨k, v⟩
  · unfold mkC OptCompact.header encElem
    simp only [Option.isSome_none, decide_eq_false_iff_not]
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    have h2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    omega
  · unfold mkC OptCompact.header encElem
    simp
end CombX.PileIn
end
section
set_option autoImplicit false
namespace CombX.PreSub
open OblivRAM OblivHT CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PileIn PerfORAM
open OblivCircuit (Rec readRecs)
variable {w : ℕ}
theorem kd_supp (N b l : ℕ) (h : l ∈ (CombX.Mult.kd N b).support) : l ≤ N ∧ (b = 0 → l = N) := by
  rw [PMF.mem_support_iff, CombX.Mult.kd_apply] at h
  have h1 : CombX.Mult.dcnt N b l ≠ 0 := by
    intro e; apply h; rw [e]; simp
  constructor
  · unfold CombX.Mult.dcnt at h1
    split_ifs at h1 with hl
    · exact hl
    · exact absurd rfl h1
  · intro hb; subst hb
    rw [CombX.Mult.dcnt_zero] at h1
    split_ifs at h1 with hl
    · exact hl
    · exact absurd rfl h1
theorem seqL_sum : ∀ (B N : ℕ) (t : List ℕ), 0 < B → t ∈ (CombX.Mult.seqL B N).support →
    t.sum = N := by
  intro B
  induction B with
  | zero => intro N t h; omega
  | succ B ih =>
    intro N t _ ht
    simp only [CombX.Mult.seqL, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ht
    obtain ⟨l, hl, t', ht', rfl⟩ := ht
    have hl' := kd_supp N B l hl
    rcases Nat.eq_zero_or_pos B with hB | hB
    · subst hB
      simp only [CombX.Mult.seqL, PMF.support_pure, Set.mem_singleton_iff] at ht'
      subst ht'; simp [hl'.2 rfl]
    · rw [List.sum_cons, ih _ _ hB ht']; omega
theorem sum_Lf : ∀ t : List ℕ, ∑ j ∈ Finset.range t.length, Lf t j = t.sum
  | [] => by simp
  | a :: t => by
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    have := sum_Lf t
    simp only [Lf, List.getD_cons_succ, List.getD_cons_zero] at this ⊢
    omega
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (π : Equiv.Perm (Fin g.q.n)) (t : List ℕ) (ht : t.length = g.q.B) (hK : ∀ x ∈ t, x < 2 ^ w)
theorem pileI_distinct {n : ℕ} (N : ℕ) (hN : N ≤ n) (e : Fin n → Elem w) (he : DistinctKeys e) :
    DistinctKeys (pileI N hN e) := by
  intro i j k v v' hi hj
  have := he _ _ k v v' hi hj
  have h2 := (σTC w n (mks (fun p => encElem (e p)))).injective this
  exact Fin.ext (by simpa using congrArg Fin.val h2)
theorem ovE_distinct (μ : ℕ) (L β : ℕ → ℕ) {n : ℕ} (I : Fin n → Elem w) (hI : DistinctKeys I) :
    DistinctKeys (ovE μ L β I) := by
  intro i j k v v' hi hj
  unfold ovE at hi hj
  split_ifs at hi hj
  exact hI i j k v v' hi hj
end CombX.PreSub
end
section
set_option autoImplicit false
namespace CombX.PileLat
open OblivRAM OblivHT OblivHT2 CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat PerfORAM CombX.Wrap SmallX.EmbedR960
open OblivCircuit (Rec readRecs Circuit)
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem pIn_distinct (g : BG w) (β : ℕ → ℕ) (J : Fin g.q.n → Elem w) (t : List ℕ)
    (π : Equiv.Perm (Fin g.q.n)) (hJ : DistinctKeys J) : DistinctKeys (pIn g β J t π) := by
  have hJπ : DistinctKeys (J ∘ ⇑π) := fun i j k v v' hi hj =>
    π.injective (hJ (π i) (π j) k v v' hi hj)
  exact pileI_distinct _ _ _ (ovE_distinct _ _ _ _ hJπ)
end CombX.PileLat
end
section
set_option autoImplicit false
namespace OblivRAMLib2.Retag
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib.CuckooHT
open OblivCircuit (uprob)
variable {w n K : ℕ}
theorem tag_inj (τ b : ℕ) (hw : 1 ≤ w) (hb : b + 2 ≤ 2 ^ w) :
    Function.Injective (Sum.elim (fun k => tagF τ b (hp0 k)) (fun k => tagF τ b (hp1 k)) :
      Word w ⊕ Word w → (Fin 3 → Word w)) := by
  have hz : Word.ofNat w 1 ≠ Word.zero w := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
    exact absurd this (by norm_num)
  have hne : Word.ofNat w (b + 0) ≠ Word.ofNat w (b + 1) := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  rintro (x | x) (y | y) hxy
  · have := congrFun hxy 0; simp [tagF, hp0] at this; rw [this]
  · have := congrFun hxy 1; simp [tagF, hp0, hp1, hz] at this; exact absurd this hne
  · have := congrFun hxy 1; simp [tagF, hp0, hp1, hz] at this; exact absurd this.symm hne
  · have := congrFun hxy 0; simp [tagF, hp1] at this; rw [this]
def hshT (j τ b : ℕ) (O : Oracle w) (k : Word w) : Fin (2 ^ j) × Fin (2 ^ j) :=
  hsh j (O ∘ tagF τ b) k
theorem hshT_uniform {j : ℕ} (τ b : ℕ) (hw : 1 ≤ w) (hj : j ≤ w) (hb : b + 2 ≤ 2 ^ w) :
    (PMF.uniformOfFintype (Oracle w)).map (hshT j τ b) =
      PMF.uniformOfFintype (Word w → Fin (2 ^ j) × Fin (2 ^ j)) := by
  classical
  apply close_zero_eq
  intro E
  rw [PMF.toOuterMeasure_map_apply]
  have h1 := uniform_prob_eq (α := Oracle w) (fun O => hshT j τ b O ∈ E)
  have h2 := uniform_prob_eq (α := Word w → Fin (2 ^ j) × Fin (2 ^ j)) (fun F => F ∈ E)
  simp only [Set.ofPred_mem_eq] at h2
  have h1' : ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure (hshT j τ b ⁻¹' E)).toReal =
      uprob (fun O => hshT j τ b O ∈ E) := h1
  rw [h1', h2]
  have k1 := uprob_restrict (X := Word w) _ (tag_inj τ b hw hb)
    (fun y => (fun k => (red w j (y (Sum.inl k)), red w j (y (Sum.inr k)))) ∈ E)
  have k2 := uprob_red (ι := Word w ⊕ Word w) hj
    (fun z => (fun k => (z (Sum.inl k), z (Sum.inr k))) ∈ E)
  let e : (Word w ⊕ Word w → Fin (2 ^ j)) ≃ (Word w → Fin (2 ^ j) × Fin (2 ^ j)) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm
  have k3 := uprob_equiv e (fun F => F ∈ E)
  have : uprob (fun O => hshT j τ b O ∈ E) =
      uprob (fun F : Word w → Fin (2 ^ j) × Fin (2 ^ j) => F ∈ E) := by
    rw [← k3]
    exact k1.trans k2
  rw [this]; simp
open OblivRAMLib2.SecX
end OblivRAMLib2.Retag
end
section
set_option autoImplicit false
namespace CombX.Fact0
open OblivRAMLib
variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X] {n : ℕ}
omit [Fintype D] [Fintype X] [Nonempty X] in
theorem updM_q (q : Fin n → D) (hq : Function.Injective q) (O : D → X) (v : Fin n → X) (p : Fin n) :
    updM q O v (q p) = v p := by
  have h : ∃ p', q p' = q p := ⟨p, rfl⟩
  simp only [updM, dif_pos h]
  rw [hq (Classical.choose_spec h)]
omit [Fintype D] [Fintype X] [Nonempty X] in
theorem updM_other (q : Fin n → D) (O : D → X) (v : Fin n → X) (d : D) (hd : ∀ p, q p ≠ d) :
    updM q O v d = O d := by
  simp only [updM]; rw [dif_neg (by rintro ⟨p, hp⟩; exact hd p hp)]
end CombX.Fact0
end
section
set_option autoImplicit false
namespace CombX.BadG
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.Retag
open OblivCircuit (uprob)
variable {w : ℕ}
theorem tagF_mem (τ b : ℕ) (x : Fin 3 → Word w) : tagF τ b x ∈ tagS (w := w) τ b := by
  refine ⟨rfl, ?_⟩
  show Word.ofNat w (b + if x 1 = Word.zero w then 0 else 1) = Word.ofNat w b ∨
    Word.ofNat w (b + if x 1 = Word.zero w then 0 else 1) = Word.ofNat w (b + 1)
  split_ifs
  · left; rfl
  · right; rfl
open CombX.BuildG CombX.PileLat CombX.SubIn CombX.FictBins CombX.Roles
theorem Xb_distinct (g : BG w) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
    (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (j : Fin g.q.B) : DistinctKeys (Xb g J Ro j) := by
  intro s s' k v v' hs hs'
  unfold Xb at hs hs'
  rcases h1 : rinv Ro (Sum.inl (j, s)) with _ | i
  · rw [h1] at hs; simp at hs
  rcases h2 : rinv Ro (Sum.inl (j, s')) with _ | i'
  · rw [h2] at hs'; simp at hs'
  rw [h1] at hs; rw [h2] at hs'
  simp only [Option.bind_some] at hs hs'
  have hii := hJ i i' k v v' hs hs'
  subst hii
  have r1 : Ro i = Sum.inl (j, s) := by
    unfold rinv at h1
    split_ifs at h1 with hex
    · simp only [Option.some.injEq] at h1; rw [← h1]; exact Classical.choose_spec hex
  have r2 : Ro i = Sum.inl (j, s') := by
    unfold rinv at h2
    split_ifs at h2 with hex
    · simp only [Option.some.injEq] at h2; rw [← h2]; exact Classical.choose_spec hex
  rw [r1] at r2
  simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at r2
  exact r2
end CombX.BadG
end
section
set_option autoImplicit false
namespace CombX.CombSIn
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildPh CombX.BuildG CombX.StashPh CombX.SubIn CombX.FictBins CombX.Roles
variable {w : ℕ}
theorem srcC_lt (μ mb st cOff B : ℕ) (hst : 3 * μ + 3 * mb ≤ st) (i : ℕ) (hi : i < 3 * (B * mb)) :
    srcC μ mb st cOff B i < st * B := by
  have hmb : 0 < mb := Nat.pos_of_ne_zero fun h => by rw [h] at hi; simp at hi
  unfold srcC
  rw [if_pos hi]
  have h1 : i / (3 * mb) < B := Nat.div_lt_of_lt_mul (by
    calc i < 3 * (B * mb) := hi
      _ = 3 * mb * B := by ring)
  have h2 := Nat.mod_lt i (show 0 < 3 * mb by omega)
  have h3 : st * (i / (3 * mb)) + st ≤ st * B := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
  omega
theorem Xb_key_inj (g : BG w) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
    (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (j j' : Fin g.q.B) (s s' : Fin g.q.μ)
    (k v v' : Word w) (hs : Xb g J Ro j s = some (k, v)) (hs' : Xb g J Ro j' s' = some (k, v')) :
    j = j' ∧ s = s' := by
  unfold Xb at hs hs'
  rcases h1 : rinv Ro (Sum.inl (j, s)) with _ | i
  · rw [h1] at hs; simp at hs
  rcases h2 : rinv Ro (Sum.inl (j', s')) with _ | i'
  · rw [h2] at hs'; simp at hs'
  rw [h1] at hs; rw [h2] at hs'
  simp only [Option.bind_some] at hs hs'
  have hii := hJ i i' k v v' hs hs'
  subst hii
  have r1 : Ro i = Sum.inl (j, s) := by
    unfold rinv at h1
    split_ifs at h1 with hex
    · simp only [Option.some.injEq] at h1; rw [← h1]; exact Classical.choose_spec hex
  have r2 : Ro i = Sum.inl (j', s') := by
    unfold rinv at h2
    split_ifs at h2 with hex
    · simp only [Option.some.injEq] at h2; rw [← h2]; exact Classical.choose_spec hex
  rw [r1] at r2
  simp only [Sum.inl.injEq, Prod.mk.injEq] at r2
  exact r2
theorem combI_distinct (g : BG w) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
    (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) {mb : ℕ} (A : Fin g.q.B → Fin mb → Option (Fin g.q.μ))
    (hA : ∀ j p p' i, A j p = some i → A j p' = some i → p = p') :
    DistinctKeys (combI (fun j => placeArr (Xb g J Ro j) (A j))) := by
  intro p p' k v v' hp hp'
  unfold combI at hp hp'
  simp only [placeArr] at hp hp'
  rcases hi : A ⟨p.val / mb, div_lt_of_fin p⟩ ⟨p.val % mb, Nat.mod_lt _ (pos_of_fin p)⟩ with _ | i
  · rw [hi] at hp; simp at hp
  rcases hi' : A ⟨p'.val / mb, div_lt_of_fin p'⟩ ⟨p'.val % mb, Nat.mod_lt _ (pos_of_fin p')⟩ with _ | i'
  · rw [hi'] at hp'; simp at hp'
  rw [hi] at hp; rw [hi'] at hp'
  simp only at hp hp'
  obtain ⟨hjj, hss⟩ := Xb_key_inj g J hJ Ro _ _ i i' k v v' hp hp'
  simp only [Fin.mk.injEq] at hjj
  subst hss
  have hq : (⟨p.val % mb, Nat.mod_lt _ (pos_of_fin p)⟩ : Fin mb) =
      ⟨p'.val % mb, Nat.mod_lt _ (pos_of_fin p')⟩ := by
    apply hA ⟨p.val / mb, div_lt_of_fin p⟩ _ _ i hi
    have e : (⟨p.val / mb, div_lt_of_fin p⟩ : Fin g.q.B) = ⟨p'.val / mb, div_lt_of_fin p'⟩ :=
      Fin.ext hjj
    rw [e]; exact hi'
  simp only [Fin.mk.injEq] at hq
  apply Fin.ext
  rw [← Nat.div_add_mod p.val mb, ← Nat.div_add_mod p'.val mb, hjj, hq]
open CombX.BadG OblivRAMLib2.Retag
open OblivCircuit (uprob)
end CombX.CombSIn
end
section
set_option autoImplicit false
namespace CombX.JunkB
open OblivRAM OblivHT OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.Ctl CombX.RDLoop CombX.BuildPh CombX.RouteAll CombX.Loop CombX.BuildG CombX.Look
variable {w : ℕ}
def PT (a0 : ℕ) (t : Trace) : Prop := ∀ e ∈ t, a0 ≤ e.2
end CombX.JunkB
end
section
set_option autoImplicit false
namespace CombX.Close140
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.JunkB CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.BinsLat CombX.CombBuild CombX.CombSIn SmallX.EmbedR960 CombX.Wrap
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem map_none {X Y : Type*} (p : PMF (Option X)) (f : X → Y) :
    (p.map (Option.map f)) none = p none := by
  rw [PMF.map_apply]
  rw [tsum_eq_single none (fun o ho => by
    cases o with
    | none => exact absurd rfl ho
    | some x => simp)]
  simp
end CombX.Close140
end
section
set_option autoImplicit false
namespace CombX.C6Lazy
open OblivRAM OblivHT OblivRAMLib CombX.HybPost OblivRAMLib2.SecXCond
section lazy
variable {D X Y Hst : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X] [Fintype Y]
  [Nonempty Y]
open Classical in
noncomputable def mixO (P : D → Prop) (mg : D → Y → X) (Φ0 : D → X) (ψ : D → Y) : D → X :=
  fun d => if P d then mg d (ψ d) else Φ0 d
open Classical in
noncomputable def stepM (q : Hst → Option D) (P : D → Prop) (mg : D → Y → X) (Φ0 : D → X)
    (h : Hst) : PMF X :=
  match q h with
  | none => PMF.uniformOfFintype X
  | some d => if P d then (PMF.uniformOfFintype Y).map (mg d) else PMF.pure (Φ0 d)
noncomputable def lazyM (q : Hst → Option D) (nx : Hst → X → Hst) (P : D → Prop)
    (mg : D → Y → X) (Φ0 : D → X) : ℕ → Hst → PMF Hst
  | 0, h => PMF.pure h
  | T + 1, h => (stepM q P mg Φ0 h).bind fun x => lazyM q nx P mg Φ0 T (nx h x)
omit [Fintype D] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] in
theorem mixO_update (P : D → Prop) (mg : D → Y → X) (Φ0 : D → X) (ψ : D → Y) (d : D) (y : Y) :
    mixO P mg Φ0 (Function.update ψ d y) =
      Function.update (mixO P mg Φ0 ψ) d (mixO P mg Φ0 (Function.update ψ d y) d) := by
  classical
  funext d'
  by_cases e : d' = d
  · subst e; simp
  · rw [Function.update_of_ne e]
    unfold mixO
    rw [Function.update_of_ne e]
theorem lazy_mix (q : Hst → Option D) (nx : Hst → X → Hst) (P : D → Prop) (mg : D → Y → X)
    (Φ0 : D → X) (past : Hst → Set D)
    (hfresh : ∀ h d, q h = some d → d ∉ past h) (hpast : ∀ h x, past h ⊆ past (nx h x))
    (hq : ∀ h d, q h = some d → ∀ x, d ∈ past (nx h x)) :
    ∀ T h, (PMF.uniformOfFintype (D → Y)).bind (fun ψ => realP q nx (mixO P mg Φ0 ψ) T h) =
      lazyM q nx P mg Φ0 T h := by
  classical
  intro T
  induction T with
  | zero => intro h; simp [realP, lazyM]
  | succ T ih =>
    intro h
    cases hqh : q h with
    | none =>
      simp only [realP, lazyM, stepM, hqh]
      rw [PMF.bind_comm]
      congr 1; funext x; exact ih _
    | some d =>
      simp only [realP, lazyM, stepM, hqh]
      rw [OblivRAMLib.uniform_fun_split d]
      have e1 : ∀ y : Y, (PMF.uniformOfFintype (D → Y)).bind (fun ψ =>
          realP q nx (mixO P mg Φ0 (Function.update ψ d y)) T
            (nx h (mixO P mg Φ0 (Function.update ψ d y) d))) =
          lazyM q nx P mg Φ0 T (nx h (if P d then mg d y else Φ0 d)) := by
        intro y
        have ev : ∀ ψ : D → Y, mixO P mg Φ0 (Function.update ψ d y) d =
            if P d then mg d y else Φ0 d := by
          intro ψ; unfold mixO; simp
        rw [← ih (nx h (if P d then mg d y else Φ0 d))]
        congr 1; funext ψ
        rw [ev ψ, mixO_update P mg Φ0 ψ d y, ev ψ]
        exact realP_update q nx past hfresh hpast _ d _ T _ (hq h d hqh _)
      simp only [e1]
      split_ifs with hP
      · rw [PMF.bind_map]; rfl
      · rw [PMF.pure_bind]
        exact OblivRAMLib.bind_const_eq _ _ _ fun _ => rfl
end lazy
section lk
variable {w : ℕ} {D Y St C : Type} [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]
theorem lk_lazy (κ : St → LHist w → PMF C) (τ : St → LHist w → C → Trace)
    (α : St → LHist w → C → Option (Word w)) (υ : St → LHist w → C → St)
    (q : LHist w → Option D) (P : D → Prop) (mg : D → Y → C) (Φ0 : D → C)
    (A : LHist w → Option (Word w)) (LT : C → Trace) (sF : LHist w → St) (R : LHist w → Prop)
    (hκ : ∀ h, R h → κ (sF h) h = stepM q P mg Φ0 h)
    (hα : ∀ h, R h → ∀ c ∈ (stepM q P mg Φ0 h).support, α (sF h) h c = A h)
    (hτ : ∀ h, R h → ∀ c ∈ (stepM q P mg Φ0 h).support, τ (sF h) h c = LT c)
    (hυ : ∀ h, R h → ∀ c ∈ (stepM q P mg Φ0 h).support,
      υ (sF h) h c = sF (nxA A LT h c))
    (hR : ∀ h, R h → ∀ c ∈ (stepM q P mg Φ0 h).support, R (nxA A LT h c)) :
    ∀ T h, R h → (lkSpec κ τ α υ T (sF h) h).map (fun x => (x.1, x.2.1)) =
      (lazyM q (nxA A LT) P mg Φ0 T h).map (fun h' => (sF h', h')) := by
  intro T
  induction T with
  | zero => intro h _; simp only [lkSpec, lazyM, PMF.pure_map]
  | succ T ih =>
    intro h hRh
    simp only [lkSpec, lazyM, PMF.map_bind, PMF.map_comp]
    rw [hκ h hRh]
    refine OblivRAMLib.TwoChoice.bind_congr_support _ _ _ fun c hc => ?_
    rw [hυ h hRh c hc, hα h hRh c hc, hτ h hRh c hc, ← ih _ (hR h hRh c hc)]
    rfl
end lk
end CombX.C6Lazy
end
section
set_option autoImplicit false
namespace CombX.C6LkInst
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.HybPost CombX.Look OblivRAMLib2.SecXCond CombX.C6Lazy CombX.Call
open OblivRAMLib.ScanHT (unvisited_some queried_snoc unvisited_nil)
variable {w : ℕ}
section unv
variable {n : ℕ}
theorem unv_snoc (I : Fin n → Elem w) (Q : List (Option (Word w))) (q : Option (Word w)) :
    unvisited (unvisited I Q) [q] = unvisited I (Q ++ [q]) := by
  funext i
  apply Option.ext
  rintro ⟨k, v⟩
  simp only [unvisited_some, List.mem_append, not_or]
  tauto
theorem unv_none (I : Fin n → Elem w) (Q : List (Option (Word w))) :
    unvisited I (Q ++ [none]) = unvisited I Q := by
  funext i
  apply Option.ext
  rintro ⟨k, v⟩
  simp only [unvisited_some, List.mem_append, List.mem_singleton, reduceCtorEq,
    or_false]
theorem unv_absent (I : Fin n → Elem w) (Q : List (Option (Word w))) (k : Word w)
    (hk : ∀ i v, I i ≠ some (k, v)) : unvisited I (Q ++ [some k]) = unvisited I Q := by
  funext i
  apply Option.ext
  rintro ⟨k', v⟩
  simp only [unvisited_some, List.mem_append, List.mem_singleton,
    Option.some.injEq, not_or]
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, fun e => ?_⟩
    subst e
    exact hk i v h1
theorem idealAnswer_unv0 (I : Fin n → Elem w) (hI : DistinctKeys I) (Q : List (Option (Word w)))
    (k : Word w) (hk : some k ∉ Q) : idealAnswer (unvisited I Q) (some k) = idealAnswer I (some k) :=
  OblivRAMLib.TwoChoice.idealAnswer_unv I hI Q (Equiv.refl _) k hk
theorem idealAnswer_absent (I : Fin n → Elem w) (k : Word w) (hk : ∀ i v, I i ≠ some (k, v)) :
    idealAnswer I (some k) = none :=
  by
    simp only [idealAnswer]
    rw [dif_neg (fun ⟨i, v, h⟩ => hk i v h)]
end unv
theorem uniform_tri_map {X B C D : Type} [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
    [Fintype D] [Nonempty D] (x : X) :
    ((PMF.uniformOfFintype B).bind fun u => (PMF.uniformOfFintype C).bind fun b =>
      (PMF.uniformOfFintype D).bind fun c => PMF.pure (x, u, b, c)) =
      (PMF.uniformOfFintype (B × C × D)).map fun y => (x, y) := by
  rw [OblivRAMLib.uniform_prod, OblivRAMLib.uniform_prod]
  simp only [PMF.map_bind, PMF.map_comp]
  congr 1
theorem uniform_quad {A B C D : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [Fintype C] [Nonempty C] [Fintype D] [Nonempty D] :
    ((PMF.uniformOfFintype A).bind fun x => (PMF.uniformOfFintype B).bind fun u =>
      (PMF.uniformOfFintype C).bind fun b =>
      (PMF.uniformOfFintype D).bind fun c => PMF.pure (x, u, b, c)) =
      PMF.uniformOfFintype (A × B × C × D) := by
  rw [OblivRAMLib.uniform_prod]
  congr 1; funext x
  exact uniform_tri_map x
section cmd
variable {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
theorem cmdC_some_ne (hw : 16 ≤ w) (k : Word w) : cmdC S₁ S₂ (some k) ≠ Word.zero w := by
  have h0 : ∀ j, 0 < j → j < 65536 → wd w j ≠ Word.zero w := by
    intro j hj hj' e
    have := CombX.Look.wd_val hw hj'
    rw [e] at this
    simp [Word.zero] at this
    omega
  simp only [cmdC]
  split_ifs
  · exact h0 2 (by norm_num) (by norm_num)
  · exact h0 3 (by norm_num) (by norm_num)
  · exact h0 1 (by norm_num) (by norm_num)
theorem cmdC_two (hw : 16 ≤ w) (k : Word w) :
    cmdC S₁ S₂ (some k) = wd w 2 ↔ (findKey S₁ k).isSome = true := by
  simp only [cmdC]
  split_ifs with h1 h2
  · simp [h1]
  · constructor
    · intro e
      exact absurd e (CombX.Look.wd_ne hw (a := 3) (b := 2) (by norm_num) (by norm_num) (by norm_num))
    · intro e; exact absurd e h1
  · constructor
    · intro e
      exact absurd e (CombX.Look.wd_ne hw (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num))
    · intro e; exact absurd e h1
end cmd
section inst
variable {nP jP nB jB nC jC : ℕ} (p : LkP w) (O : Oracle w)
  (HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) (HB : Oracle w → Word w → SmallX.Bins jB)
  (HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC))
  (LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace) (LTB : SmallX.Bins jB → Trace)
  (LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace)
  {m₁ m₂ n : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (a : OblivHT.Adversary w n)
  (σ0 : StH (w := w) p nP nB nC)
abbrev YH (jB jC : ℕ) := Fin p.B × SmallX.Bins jB × (Fin (2 ^ jC) × Fin (2 ^ jC))
def PkH (k : Word w) : Prop := (∃ i v, σ0.1 i = some (k, v)) ∨ (findKey S₁ k).isSome = true
noncomputable def sFH (h : LHist w) : StH (w := w) p nP nB nC :=
  (unvisited σ0.1 (queried a h), fun u => unvisited (σ0.2.1 u) (queried a h),
    unvisited σ0.2.2 (queried a h))
def Φ0H (k : Word w) : CH (w := w) p jP jB jC := (HP O k, ukey p O k, HB O k, HC O k)
def mgH (k : Word w) (y : YH p jB jC) : CH (w := w) p jP jB jC := (HP O k, y)
def LTH (c : CH (w := w) p jP jB jC) : Trace :=
  relT p.bP (LTP c.1) ++ (relT (p.bB + c.2.1 * p.SpB) (LTB c.2.2.1) ++ relT p.bC (LTC c.2.2.2))
def AH (A0 : Word w → Option (Word w)) (h : LHist w) : Option (Word w) :=
  match a.next h with
  | none => none
  | some k => A0 k
theorem sFH_nil : sFH p a σ0 [] = σ0 := by
  simp [sFH, queried, unvisited_nil]
theorem flPH_none (h : LHist w) (hn : a.next h = none) : flPH S₁ S₂ a h = true := by
  simp [flPH, hn, cmdC]
theorem flPH_some (hw : 16 ≤ w) (h : LHist w) (k : Word w) (hk : a.next h = some k) :
    flPH S₁ S₂ a h = false := by
  simp only [flPH, hk, decide_eq_false_iff_not]
  exact cmdC_some_ne S₁ S₂ hw k
theorem flH_none (σ : StH (w := w) p nP nB nC) (h : LHist w) (hn : a.next h = none) :
    flH p S₁ S₂ a σ h = true := by
  simp [flH, hn, cmdC]
theorem aPH_some (hw : 16 ≤ w) (σ : StH (w := w) p nP nB nC) (h : LHist w) (k : Word w)
    (hk : a.next h = some k) : aPH p S₁ S₂ a σ h = idealAnswer σ.1 (some k) := by
  simp only [aPH, flPH_some S₁ S₂ a hw h k hk, hk, cmdK]
  rfl
theorem flH_some (hw : 16 ≤ w) (σ : StH (w := w) p nP nB nC) (h : LHist w) (k : Word w)
    (hk : a.next h = some k) :
    flH p S₁ S₂ a σ h = true ↔
      ((findKey S₁ k).isSome = true ∨ (idealAnswer σ.1 (some k)).isSome = true) := by
  simp only [flH, decide_eq_true_eq, aPH_some p S₁ S₂ a hw σ h k hk, hk]
  rw [cmdC_two S₁ S₂ hw k]
  have := cmdC_some_ne S₁ S₂ hw k
  tauto
theorem flH_sF (hw : 16 ≤ w) (hDP : DistinctKeys σ0.1) (h : LHist w) (k : Word w)
    (hk : a.next h = some k) (hq : some k ∉ queried a h) :
    flH p S₁ S₂ a (sFH p a σ0 h) h = true ↔ PkH p S₁ σ0 k := by
  rw [flH_some p S₁ S₂ a hw _ h k hk]
  simp only [sFH, idealAnswer_unv0 σ0.1 hDP _ k hq, PkH]
  have : (idealAnswer σ0.1 (some k)).isSome = true ↔ ∃ i v, σ0.1 i = some (k, v) := by
    constructor
    · intro hs
      by_contra hc
      rw [idealAnswer_absent σ0.1 k (fun i v e => hc ⟨i, v, e⟩)] at hs
      simp at hs
    · intro he
      obtain ⟨i, -, hs⟩ := OblivRAMLib2.SecX.idealAnswer_some σ0.1 k he
      exact hs
  rw [this]; exact or_comm
theorem queried_nxA (A : LHist w → Option (Word w)) (LT : CH (w := w) p jP jB jC → Trace)
    (h : LHist w) (c : CH (w := w) p jP jB jC) :
    queried a (nxA A LT h c) = queried a h ++ [a.next h] := by
  unfold nxA; exact queried_snoc a h _
theorem kappa_step (hw : 16 ≤ w) (hDP : DistinctKeys σ0.1)
    (hval : ∀ h k, a.next h = some k → some k ∉ queried a h) (h : LHist w) :
    κH p O HP HB HC S₁ S₂ a (sFH p a σ0 h) h =
      stepM a.next (PkH p S₁ σ0) (mgH p O HP (jB := jB) (jC := jC)) (Φ0H p O HP HB HC) h := by
  classical
  cases hn : a.next h with
  | none =>
    simp only [κH, flPH_none S₁ S₂ a h hn, flH_none p S₁ S₂ a (sFH p a σ0 h) h hn, lawU, if_true,
      stepM, hn]
    exact uniform_quad
  | some k =>
    have e1 := flPH_some S₁ S₂ a hw h k hn
    by_cases hP : PkH p S₁ σ0 k
    · have e2 := (flH_sF p S₁ S₂ a σ0 hw hDP h k hn (hval h k hn)).mpr hP
      simp only [κH, e1, e2, lawU, if_true, Bool.false_eq_true, if_false, stepM, hn, if_pos hP,
        PMF.pure_bind, cmdK]
      exact uniform_tri_map _
    · have e2 : flH p S₁ S₂ a (sFH p a σ0 h) h = false := by
        by_contra hc
        exact hP ((flH_sF p S₁ S₂ a σ0 hw hDP h k hn (hval h k hn)).mp (by simpa using hc))
      simp only [κH, e1, e2, lawU, Bool.false_eq_true, if_false, stepM, hn, if_neg hP,
        PMF.pure_bind, cmdK]
      rfl
theorem mem_stepM_not {h : LHist w} {k : Word w} (hn : a.next h = some k) (hP : ¬ PkH p S₁ σ0 k)
    {c : CH (w := w) p jP jB jC}
    (hc : c ∈ (stepM a.next (PkH p S₁ σ0) (mgH p O HP (jB := jB) (jC := jC))
      (Φ0H p O HP HB HC) h).support) : c = Φ0H p O HP HB HC k := by
  classical
  simp only [stepM, hn, if_neg hP, PMF.support_pure, Set.mem_singleton_iff] at hc
  exact hc
open Classical in
theorem alpha_step (hw : 16 ≤ w) (hDP : DistinctKeys σ0.1) (hDB : ∀ u, DistinctKeys (σ0.2.1 u))
    (hDC : DistinctKeys σ0.2.2)
    (hval : ∀ h k, a.next h = some k → some k ∉ queried a h)
    (A0 : Word w → Option (Word w))
    (hAns : ∀ k, combAnswer S₁ S₂ (some k) (ansL (idealAnswer σ0.1 (some k))
      (if PkH p S₁ σ0 k then none else idealAnswer (σ0.2.1 (ukey p O k)) (some k))
      (if PkH p S₁ σ0 k then none else idealAnswer σ0.2.2 (some k))) = A0 k)
    (h : LHist w) (c : CH (w := w) p jP jB jC)
    (hc : c ∈ (stepM a.next (PkH p S₁ σ0) (mgH p O HP (jB := jB) (jC := jC))
      (Φ0H p O HP HB HC) h).support) :
    αH p S₁ S₂ a (sFH p a σ0 h) h c = AH a A0 h := by
  classical
  cases hn : a.next h with
  | none =>
    simp only [αH, aPH, flPH_none S₁ S₂ a h hn, flH_none p S₁ S₂ a (sFH p a σ0 h) h hn, if_true,
      hn, ansL, combAnswer, AH]
  | some k =>
    have hq := hval h k hn
    have ea : aPH p S₁ S₂ a (sFH p a σ0 h) h = idealAnswer σ0.1 (some k) := by
      rw [aPH_some p S₁ S₂ a hw _ h k hn]
      exact idealAnswer_unv0 σ0.1 hDP _ k hq
    by_cases hP : PkH p S₁ σ0 k
    · have e2 := (flH_sF p S₁ S₂ a σ0 hw hDP h k hn (hval h k hn)).mpr hP
      simp only [αH, ea, e2, if_true, hn, AH, cmdK]
      rw [← hAns k, if_pos hP, if_pos hP]
    · have e2 : flH p S₁ S₂ a (sFH p a σ0 h) h = false := by
        by_contra hc'
        exact hP ((flH_sF p S₁ S₂ a σ0 hw hDP h k hn (hval h k hn)).mp (by simpa using hc'))
      have ec := mem_stepM_not p O HP HB HC S₁ a σ0 hn hP hc
      subst ec
      simp only [αH, ea, e2, Bool.false_eq_true, if_false, hn, AH, cmdK, Φ0H]
      simp only [sFH]
      rw [idealAnswer_unv0 _ (hDB _) _ k hq, idealAnswer_unv0 _ hDC _ k hq, ← hAns k, if_neg hP,
        if_neg hP]
theorem upsilon_step (hw : 16 ≤ w) (hDP : DistinctKeys σ0.1)
    (hval : ∀ h k, a.next h = some k → some k ∉ queried a h)
    (hPB : ∀ k, PkH p S₁ σ0 k → ∀ u i v, σ0.2.1 u i ≠ some (k, v))
    (hPC : ∀ k, PkH p S₁ σ0 k → ∀ i v, σ0.2.2 i ≠ some (k, v))
    (hBu : ∀ u i k v, σ0.2.1 u i = some (k, v) → ukey p O k = u)
    (A : LHist w → Option (Word w)) (LT : CH (w := w) p jP jB jC → Trace)
    (h : LHist w) (c : CH (w := w) p jP jB jC)
    (hc : c ∈ (stepM a.next (PkH p S₁ σ0) (mgH p O HP (jB := jB) (jC := jC))
      (Φ0H p O HP HB HC) h).support) :
    υH p S₁ S₂ a (sFH p a σ0 h) h c = sFH p a σ0 (nxA A LT h c) := by
  classical
  have eq := queried_nxA p a A LT h c
  cases hn : a.next h with
  | none =>
    simp only [υH, flPH_none S₁ S₂ a h hn, flH_none p S₁ S₂ a (sFH p a σ0 h) h hn, if_true,
      Function.update_eq_self]
    simp only [sFH, eq, hn, unv_none]
  | some k =>
    have e1 := flPH_some S₁ S₂ a hw h k hn
    by_cases hP : PkH p S₁ σ0 k
    · have e2 := (flH_sF p S₁ S₂ a σ0 hw hDP h k hn (hval h k hn)).mpr hP
      simp only [υH, e1, e2, if_true, Bool.false_eq_true, if_false, Function.update_eq_self, hn,
        cmdK]
      simp only [sFH, eq, hn, unv_snoc, Prod.mk.injEq, true_and]
      refine ⟨funext fun u => (unv_absent _ _ k (hPB k hP u)).symm,
        (unv_absent _ _ k (hPC k hP)).symm⟩
    · have e2 : flH p S₁ S₂ a (sFH p a σ0 h) h = false := by
        by_contra hc'
        exact hP ((flH_sF p S₁ S₂ a σ0 hw hDP h k hn (hval h k hn)).mp (by simpa using hc'))
      have ec := mem_stepM_not p O HP HB HC S₁ a σ0 hn hP hc
      have er : sFH p a σ0 (nxA A LT h c) = (unvisited σ0.1 (queried a h ++ [some k]),
          fun u => unvisited (σ0.2.1 u) (queried a h ++ [some k]),
          unvisited σ0.2.2 (queried a h ++ [some k])) := by
        simp only [sFH, eq, hn]
      rw [er]
      subst ec
      simp only [υH, e1, e2, Bool.false_eq_true, if_false, hn, cmdK, Φ0H]
      simp only [sFH, unv_snoc, Prod.mk.injEq, true_and, and_true]
      funext u
      by_cases eu : u = ukey p O k
      · subst eu; rw [Function.update_self]
      · rw [Function.update_of_ne eu]
        refine (unv_absent _ _ k fun i v e => eu ?_).symm
        exact (hBu u i k v e).symm
open Classical in
theorem lk_realP (hw : 16 ≤ w) (hDP : DistinctKeys σ0.1) (hDB : ∀ u, DistinctKeys (σ0.2.1 u))
    (hDC : DistinctKeys σ0.2.2)
    (hval : ∀ h k, a.next h = some k → some k ∉ queried a h)
    (hPB : ∀ k, PkH p S₁ σ0 k → ∀ u i v, σ0.2.1 u i ≠ some (k, v))
    (hPC : ∀ k, PkH p S₁ σ0 k → ∀ i v, σ0.2.2 i ≠ some (k, v))
    (hBu : ∀ u i k v, σ0.2.1 u i = some (k, v) → ukey p O k = u)
    (A0 : Word w → Option (Word w))
    (hAns : ∀ k, combAnswer S₁ S₂ (some k) (ansL (idealAnswer σ0.1 (some k))
      (if PkH p S₁ σ0 k then none else idealAnswer (σ0.2.1 (ukey p O k)) (some k))
      (if PkH p S₁ σ0 k then none else idealAnswer σ0.2.2 (some k))) = A0 k)
    (T : ℕ) :
    (lkSpec (κH p O HP HB HC S₁ S₂ a) (τH p LTP LTB LTC) (αH p S₁ S₂ a) (υH p S₁ S₂ a) T σ0
        []).map (fun x => (x.1, x.2.1)) =
      ((PMF.uniformOfFintype (Word w → YH p jB jC)).bind fun ψ =>
        realP a.next (nxA (AH a A0) (LTH p LTP LTB LTC))
          (mixO (PkH p S₁ σ0) (mgH p O HP) (Φ0H p O HP HB HC) ψ) T []).map
        (fun h => (sFH p a σ0 h, h)) := by
  have hl := lk_lazy (κH p O HP HB HC S₁ S₂ a) (τH p LTP LTB LTC) (αH p S₁ S₂ a) (υH p S₁ S₂ a)
    a.next (PkH p S₁ σ0) (mgH p O HP (jB := jB) (jC := jC)) (Φ0H p O HP HB HC) (AH a A0)
    (LTH p LTP LTB LTC) (sFH p a σ0) (fun _ => True)
    (fun h _ => kappa_step p O HP HB HC S₁ S₂ a σ0 hw hDP hval h)
    (fun h _ c hc => alpha_step p O HP HB HC S₁ S₂ a σ0 hw hDP hDB hDC hval A0 hAns h c hc)
    (fun h _ c _ => rfl)
    (fun h _ c hc => upsilon_step p O HP HB HC S₁ S₂ a σ0 hw hDP hval hPB hPC hBu _ _ h c hc)
    (fun _ _ _ _ => trivial) T [] trivial
  rw [sFH_nil] at hl
  rw [hl, lazy_mix a.next (nxA (AH a A0) (LTH p LTP LTB LTC)) (PkH p S₁ σ0)
    (mgH p O HP (jB := jB) (jC := jC)) (Φ0H p O HP HB HC) (fun h => {k | some k ∈ queried a h})
    (fun h d hd => hval h d hd) (fun h x k hk => ?_) (fun h d hd x => ?_) T []]
  · show some k ∈ queried a (nxA _ _ h x)
    rw [queried_nxA p a]; exact List.mem_append_left _ hk
  · show some d ∈ queried a (nxA _ _ h x)
    rw [queried_nxA p a, hd]; exact List.mem_append_right _ (List.mem_singleton_self _)
end inst
end CombX.C6LkInst
end
section
set_option autoImplicit false
namespace CombX.C6Ans
open OblivRAM OblivHT OblivHT2 CombX.Look CombX.C6LkInst
variable {w : ℕ}
def Src {n m : ℕ} (I : Fin n → Elem w) (S : Fin m → Elem w) : Prop :=
  ∀ j k v, S j = some (k, v) → ∃ i, I i = some (k, v)
def HasK {m : ℕ} (S : Fin m → Elem w) (k : Word w) : Prop := ∃ j v, S j = some (k, v)
section gen
variable {n m : ℕ} (I : Fin n → Elem w) (S : Fin m → Elem w)
theorem findKey_of_not (k : Word w) (h : ¬ HasK S k) : findKey S k = none := by
  unfold findKey; rw [dif_neg (show ¬ ∃ i v, S i = some (k, v) from h)]
theorem idealAnswer_of_not (k : Word w) (h : ¬ HasK S k) : idealAnswer S (some k) = none := by
  simp only [idealAnswer]; rw [dif_neg (show ¬ ∃ i v, S i = some (k, v) from h)]
theorem findKey_of_has (hI : DistinctKeys I) (hS : Src I S) (k v : Word w) (i0 : Fin n)
    (hi0 : I i0 = some (k, v)) (h : HasK S k) : findKey S k = some v := by
  obtain ⟨j, hj, hs⟩ := OblivRAMLib2.SecX.findKey_some S k h
  obtain ⟨i, hi⟩ := hS j k _ hj
  have := hI i i0 k _ v hi hi0
  subst this
  rw [hi0] at hi
  have e : (findKey S k).getD k = v := by
    have := (Prod.mk.inj (Option.some.inj hi)).2; exact this.symm
  rw [Option.isSome_iff_exists] at hs
  obtain ⟨x, hx⟩ := hs
  rw [hx] at e ⊢
  simp at e; rw [e]
theorem idealAnswer_of_has (hI : DistinctKeys I) (hS : Src I S) (k v : Word w) (i0 : Fin n)
    (hi0 : I i0 = some (k, v)) (h : HasK S k) : idealAnswer S (some k) = some v := by
  obtain ⟨j, hj, hs⟩ := OblivRAMLib2.SecX.idealAnswer_some S k h
  obtain ⟨i, hi⟩ := hS j k _ hj
  have := hI i i0 k _ v hi hi0
  subst this
  rw [hi0] at hi
  have e : (idealAnswer S (some k)).getD k = v := by
    have := (Prod.mk.inj (Option.some.inj hi)).2; exact this.symm
  rw [Option.isSome_iff_exists] at hs
  obtain ⟨x, hx⟩ := hs
  rw [hx] at e ⊢
  simp at e; rw [e]
theorem not_has_of_src (hS : Src I S) (k : Word w) (hk : ∀ i v, I i ≠ some (k, v)) :
    ¬ HasK S k := by
  rintro ⟨j, v, hj⟩
  obtain ⟨i, hi⟩ := hS j k v hj
  exact hk i v hi
end gen
open Classical in
theorem ans_partition {n nP nB nC m₁ m₂ B : ℕ} (I : Fin n → Elem w) (hI : DistinctKeys I)
    (X1 : Fin nP → Elem w) (S₁ : Fin m₁ → Elem w) (XB : Fin B → Fin nB → Elem w)
    (XC : Fin nC → Elem w) (S₂ : Fin m₂ → Elem w) (uk : Word w → Fin B)
    (h1 : Src I X1) (hS1 : Src I S₁) (hB : ∀ u, Src I (XB u)) (hC : Src I XC) (hS2 : Src I S₂)
    (hcov : ∀ i k v, I i = some (k, v) →
      HasK X1 k ∨ HasK S₁ k ∨ HasK (XB (uk k)) k ∨ HasK XC k ∨ HasK S₂ k)
    (k : Word w) :
    combAnswer S₁ S₂ (some k) (ansL (idealAnswer X1 (some k))
      (if HasK X1 k ∨ (findKey S₁ k).isSome = true then none else idealAnswer (XB (uk k)) (some k))
      (if HasK X1 k ∨ (findKey S₁ k).isSome = true then none else idealAnswer XC (some k))) =
      idealAnswer I (some k) := by
  by_cases hk : ∃ i v, I i = some (k, v)
  · obtain ⟨i0, v, hi0⟩ := hk
    rw [idealAnswer_of_has I I hI (fun j k v h => ⟨j, h⟩) k v i0 hi0 ⟨i0, v, hi0⟩]
    by_cases a1 : HasK S₁ k
    · simp [combAnswer, findKey_of_has I S₁ hI hS1 k v i0 hi0 a1]
    · have f1 := findKey_of_not S₁ k a1
      by_cases a2 : HasK S₂ k
      · simp [combAnswer, f1, findKey_of_has I S₂ hI hS2 k v i0 hi0 a2]
      · have f2 := findKey_of_not S₂ k a2
        simp only [combAnswer, f1, f2, Option.isSome_none, Bool.false_eq_true, or_false]
        by_cases a3 : HasK X1 k
        · simp [ansL, idealAnswer_of_has I X1 hI h1 k v i0 hi0 a3]
        · rw [idealAnswer_of_not X1 k a3, if_neg a3, if_neg a3]
          by_cases a4 : HasK (XB (uk k)) k
          · simp [ansL, idealAnswer_of_has I (XB (uk k)) hI (hB _) k v i0 hi0 a4]
          · rw [idealAnswer_of_not _ k a4]
            have a5 : HasK XC k := by
              rcases hcov i0 k v hi0 with h | h | h | h | h
              · exact absurd h a3
              · exact absurd h a1
              · exact absurd h a4
              · exact h
              · exact absurd h a2
            simp [ansL, idealAnswer_of_has I XC hI hC k v i0 hi0 a5]
  · have hk' : ∀ i v, I i ≠ some (k, v) := fun i v e => hk ⟨i, v, e⟩
    rw [idealAnswer_of_not I k (fun ⟨i, v, e⟩ => hk' i v e)]
    simp only [combAnswer, findKey_of_not S₁ k (not_has_of_src I S₁ hS1 k hk'),
      findKey_of_not S₂ k (not_has_of_src I S₂ hS2 k hk'),
      idealAnswer_of_not X1 k (not_has_of_src I X1 h1 k hk'),
      idealAnswer_of_not (XB (uk k)) k (not_has_of_src I _ (hB _) k hk'),
      idealAnswer_of_not XC k (not_has_of_src I XC hC k hk')]
    split_ifs <;> rfl
open Classical in
theorem hAns_of {nP nB nC m₁ m₂ n : ℕ} (p : LkP w) (O : Oracle w)
    (σ0 : CombX.HybPost.StH (w := w) p nP nB nC) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
    (I : Fin n → Elem w) (hI : DistinctKeys I)
    (h1 : Src I σ0.1) (hS1 : Src I S₁) (hB : ∀ u, Src I (σ0.2.1 u)) (hC : Src I σ0.2.2)
    (hS2 : Src I S₂)
    (hcov : ∀ i k v, I i = some (k, v) → HasK σ0.1 k ∨ HasK S₁ k ∨
      HasK (σ0.2.1 (ukey p O k)) k ∨ HasK σ0.2.2 k ∨ HasK S₂ k) (k : Word w) :
    combAnswer S₁ S₂ (some k) (ansL (idealAnswer σ0.1 (some k))
      (if PkH p S₁ σ0 k then none else idealAnswer (σ0.2.1 (ukey p O k)) (some k))
      (if PkH p S₁ σ0 k then none else idealAnswer σ0.2.2 (some k))) = idealAnswer I (some k) := by
  have h := ans_partition I hI σ0.1 S₁ σ0.2.1 σ0.2.2 S₂ (ukey p O) h1 hS1 hB hC hS2 hcov k
  convert h using 4 <;> exact Iff.rfl
end CombX.C6Ans
end
section
set_option autoImplicit false
namespace CombX.Fact0X
open OblivRAM OblivHT CombX.RouteA CombX.Fact0 CombX.FictBins
variable {w : ℕ}
def rpt (q : RA) (mem0 : Mem w) (p : Fin q.n) : Fin 3 → Word w :=
  if mem0 (3 * p.val) = Word.zero w then ![CombX.Look.wd w p.val, CombX.Look.wd w q.domD,
    CombX.Look.wd w q.tau]
  else ![mem0 (3 * p.val + 1), CombX.Look.wd w q.dom, CombX.Look.wd w q.tau]
theorem one_ne_zero_w (hw : 1 ≤ w) : Word.ofNat w 1 ≠ Word.zero w := by
  intro h
  have := congrArg Fin.val h
  simp only [Word.ofNat, Word.zero] at this
  have h2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  omega
theorem rpt_inj (q : RA) (hw : 1 ≤ w) (hnw : q.n < 2 ^ w)
    (hdom : CombX.Look.wd w q.dom ≠ CombX.Look.wd w q.domD)
    (J : Fin q.n → Elem w) (hJ : DistinctKeys J) : Function.Injective (rpt q (loadArr J)) := by
  have hflag : ∀ p : Fin q.n, loadArr J (3 * p.val) = encElem (J p) 0 := by
    intro p
    have := loadArr_rec J p.val 0 p.2 (by norm_num)
    simpa using this
  have hkey : ∀ p : Fin q.n, loadArr J (3 * p.val + 1) = encElem (J p) 1 := by
    intro p
    exact loadArr_rec J p.val 1 p.2 (by norm_num)
  have hz : (Word.ofNat w 1 = Word.zero w) ↔ False := iff_false_intro (one_ne_zero_w hw)
  intro p p' h
  unfold rpt at h
  rw [hflag, hflag] at h
  rcases hp : J p with _ | ⟨k, v⟩ <;> rcases hp' : J p' with _ | ⟨k', v'⟩ <;>
    simp only [hp, hp', encElem, Matrix.cons_val_zero, hz, if_true, if_false] at h
  ·
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero, CombX.Look.wd, Word.ofNat] at h0
    have := congrArg Fin.val h0
    simp only at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact Fin.ext this
  · exact absurd (congrFun h 1).symm (by simpa using hdom)
  · exact absurd (congrFun h 1) (by simpa using hdom)
  · rw [hkey, hkey, hp, hp'] at h
    have h0 := congrFun h 0
    simp only [encElem, Matrix.cons_val_one, Matrix.cons_val_zero] at h0
    subst h0
    exact hJ p p' k v v' hp hp'
end CombX.Fact0X
end
section
set_option autoImplicit false
namespace CombX.Fact0I
open OblivRAM OblivHT OblivRAMLib CombX.RouteA CombX.Fact0 CombX.Fact0X CombX.FictBins
variable {w : ℕ}
theorem rpt_eq (q : RA) (hw : 1 ≤ w) (J : Fin q.n → Elem w) (π : Equiv.Perm (Fin q.n))
    (p : Fin q.n) : rpt q (loadArr (J ∘ π)) p = rptI q J π (π p) := by
  have hflag : loadArr (J ∘ π) (3 * p.val) = encElem (J (π p)) 0 := by
    have := loadArr_rec (J ∘ π) p.val 0 p.2 (by norm_num)
    simpa using this
  have hkey : loadArr (J ∘ π) (3 * p.val + 1) = encElem (J (π p)) 1 :=
    loadArr_rec (J ∘ π) p.val 1 p.2 (by norm_num)
  unfold rpt rptI
  rw [hflag, hkey]
  rcases h : J (π p) with _ | ⟨k, v⟩
  · simp [encElem]
  · simp [encElem, one_ne_zero_w hw]
theorem rptI_inj (q : RA) (hw : 1 ≤ w) (hnw : q.n < 2 ^ w)
    (hdom : CombX.Look.wd w q.dom ≠ CombX.Look.wd w q.domD)
    (J : Fin q.n → Elem w) (hJ : DistinctKeys J) (π : Equiv.Perm (Fin q.n)) :
    Function.Injective (rptI q J π) := by
  have hJπ : DistinctKeys (J ∘ π) := fun i j k v v' hi hj =>
    π.injective (hJ (π i) (π j) k v v' hi hj)
  have h := rpt_inj q hw hnw hdom (J ∘ π) hJπ
  intro i j hij
  have e : ∀ x, rptI q J π x = rpt q (loadArr (J ∘ π)) (π.symm x) := fun x => by
    rw [rpt_eq q hw J π, Equiv.apply_symm_apply]
  rw [e, e] at hij
  exact π.symm.injective (h hij)
theorem cW_val {B K : ℕ} (hBK : K * B = 2 ^ w) (b : Fin B) (u : Fin K) :
    (cW hBK b u).val = b.val + B * u.val := by
  simp [cW, finProdFinEquiv_apply_val]
theorem cW_mod {B K : ℕ} (hBK : K * B = 2 ^ w) (b : Fin B) (u : Fin K) :
    (cW hBK b u).val % B = b.val := by
  rw [cW_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
end CombX.Fact0I
end
section
set_option autoImplicit false
namespace CombX.Outer140
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.PiF CombX.RouteA CombX.RouteB CombX.Samp CombX.CoarseGe CombX.Fact0 CombX.Fact0X CombX.Fact0I
open OblivCircuit (Rec readRecs Circuit)
variable {w : ℕ}
theorem qR_inj (q : RA) (hw : 1 ≤ w) (hnw : q.n < 2 ^ w)
    (hdom : CombX.Look.wd w q.dom ≠ CombX.Look.wd w q.domD) (J : Fin q.n → Elem w)
    (hJ : DistinctKeys J) : Function.Injective (qR q J) :=
  rptI_inj q hw hnw hdom J hJ 1
end CombX.Outer140
end
section
set_option autoImplicit false
namespace CombX.RealCloseQ
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.JunkB CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
variable {w : ℕ}
theorem gdL_len (g : BG w) {K : ℕ} (a : Lat g K) (h : GdL g a) : a.2.1.length = g.q.B :=
  CombX.Samp.seqL_len _ _ _ h.1
theorem gdL_sum (g : BG w) [iB : NeZero g.q.B] {K : ℕ} (a : Lat g K) (h : GdL g a) :
    a.2.1.sum = g.q.nK :=
  seqL_sum _ _ _ (Nat.pos_of_ne_zero iB.out) h.1
end CombX.RealCloseQ
end
section
set_option autoImplicit false
namespace CombX.Load
open OblivCircuit OptBins OblivRAMLib
theorem uprob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    uprob (fun ω => E ω ∨ F ω) ≤ uprob E + uprob F := by
  classical
  unfold uprob
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h1 := Finset.card_union_le (Finset.univ.filter E) (Finset.univ.filter F)
  have h2 : (Finset.univ.filter fun ω => E ω ∨ F ω).card ≤
      (Finset.univ.filter E ∪ Finset.univ.filter F).card :=
    Finset.card_le_card (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hx ⊢; exact hx)
  have h3 := h2.trans h1
  norm_cast
  convert h3 using 3
  rfl
theorem gload_of_close {n n' B μ' : ℕ} (δ : ℝ) (β : Fin n → Fin B) (f : Fin n' → Fin B)
    (h1 : (1 + δ) * n' ≤ (1 - δ) * n) (h2 : (1 + δ) * ((n' : ℝ) / B) ≤ μ') (hB : (0 : ℝ) < B)
    (hβ : ∀ j, |(load β j : ℝ) - (n : ℝ) / B| ≤ δ * ((n : ℝ) / B))
    (hf : ∀ j, |(load f j : ℝ) - (n' : ℝ) / B| ≤ δ * ((n' : ℝ) / B)) : GLoad μ' β f := by
  intro j
  have a := abs_le.mp (hβ j)
  have b := abs_le.mp (hf j)
  have hb' : (load f j : ℝ) ≤ (1 + δ) * ((n' : ℝ) / B) := by linarith [b.2]
  have ha' : (1 - δ) * ((n : ℝ) / B) ≤ (load β j : ℝ) := by linarith [a.1]
  have h1' : (1 + δ) * ((n' : ℝ) / B) ≤ (1 - δ) * ((n : ℝ) / B) := by
    rw [mul_div_assoc', mul_div_assoc']
    exact div_le_div_of_nonneg_right h1 hB.le
  constructor
  · exact_mod_cast hb'.trans (h1'.trans ha')
  · exact_mod_cast hb'.trans h2
theorem gload_bad (n n' B μ' : ℕ) (hB : 0 < B) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h1 : (1 + δ) * n' ≤ (1 - δ) * n) (h2 : (1 + δ) * ((n' : ℝ) / B) ≤ μ') :
    uprob (fun p : (Fin n → Fin B) × (Fin n' → Fin B) => ¬ GLoad μ' p.1 p.2) ≤
      2 * B * Real.exp (-(δ ^ 2) * ((n : ℝ) / B) / 3) +
        2 * B * Real.exp (-(δ ^ 2) * ((n' : ℝ) / B) / 3) := by
  have instNeA : Nonempty (Fin n → Fin B) := ⟨fun _ => ⟨0, hB⟩⟩
  have instNeB : Nonempty (Fin n' → Fin B) := ⟨fun _ => ⟨0, hB⟩⟩
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hsub : ∀ p : (Fin n → Fin B) × (Fin n' → Fin B), ¬ GLoad μ' p.1 p.2 →
      (∃ j, δ * ((n : ℝ) / B) < |(load p.1 j : ℝ) - (n : ℝ) / B|) ∨
      (∃ j, δ * ((n' : ℝ) / B) < |(load p.2 j : ℝ) - (n' : ℝ) / B|) := by
    intro p hp
    by_contra hc
    push Not at hc
    exact hp (gload_of_close δ p.1 p.2 h1 h2 hBR hc.1 hc.2)
  calc uprob (fun p : (Fin n → Fin B) × (Fin n' → Fin B) => ¬ GLoad μ' p.1 p.2)
      ≤ uprob (fun p : (Fin n → Fin B) × (Fin n' → Fin B) =>
          (∃ j, δ * ((n : ℝ) / B) < |(load p.1 j : ℝ) - (n : ℝ) / B|) ∨
          (∃ j, δ * ((n' : ℝ) / B) < |(load p.2 j : ℝ) - (n' : ℝ) / B|)) := uprob_mono hsub
    _ ≤ uprob (fun p : (Fin n → Fin B) × (Fin n' → Fin B) =>
          ∃ j, δ * ((n : ℝ) / B) < |(load p.1 j : ℝ) - (n : ℝ) / B|) +
        uprob (fun p : (Fin n → Fin B) × (Fin n' → Fin B) =>
          ∃ j, δ * ((n' : ℝ) / B) < |(load p.2 j : ℝ) - (n' : ℝ) / B|) := uprob_or_le _ _
    _ = uprob (fun f : Fin n → Fin B => ∃ j, δ * ((n : ℝ) / B) < |(load f j : ℝ) - (n : ℝ) / B|) +
        uprob (fun f : Fin n' → Fin B =>
          ∃ j, δ * ((n' : ℝ) / B) < |(load f j : ℝ) - (n' : ℝ) / B|) := by
      rw [uprob_fst (fun f : Fin n → Fin B =>
          ∃ j, δ * ((n : ℝ) / B) < |(load f j : ℝ) - (n : ℝ) / B|),
        uprob_snd (fun f : Fin n' → Fin B =>
          ∃ j, δ * ((n' : ℝ) / B) < |(load f j : ℝ) - (n' : ℝ) / B|)]
    _ ≤ _ := add_le_add (max_load n B hB δ hδ0 hδ1) (max_load n' B hB δ hδ0 hδ1)
end CombX.Load
end
section
set_option autoImplicit false
namespace CombX.C6Ukey
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.Outer140 CombX.Look CombX.Fact0 CombX.Fact0I CombX.Coarse CombX.CoarseGe
variable {w : ℕ}
section
variable (g : BG w) (p : LkP w) (hpB : p.B = g.q.B) (hpd : p.dom = g.q.dom) (hpt : p.tau = g.q.tau)
  (J : Fin g.q.n → Elem w) {K : ℕ} (hBK : K * g.q.B = 2 ^ w)
include hpd hpt in
theorem qR_some (i : Fin g.q.n) (k : Word w) (v : Word w) (hJi : J i = some (k, v)) :
    qR g.q.qA J i = ![k, wd w p.dom, wd w p.tau] := by
  unfold qR rptI
  rw [hJi, hpd, hpt]
  rfl
include hpB hpd hpt in
theorem ukey_in (hw : 1 ≤ w) (hnw : g.q.n < 2 ^ w) (hdom : wd w g.q.dom ≠ wd w g.q.domD)
    (hJ : DistinctKeys J) (a : Lat g K) (O : Oracle w) (c : Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n)
    (i : Fin g.q.n) (k : Word w) (v : Word w) (hJi : J i = some (k, v)) :
    (ukey p (OcD g J hBK a O c) k).val = (bOf g (βfun g a.1) (βfun_lt g a.1) a.2.1 (c i)).val := by
  unfold ukey hBk OcD CombX.Close140A.Oc
  simp only
  rw [← qR_some g p hpd hpt J i k v hJi,
    updM_q _ (qR_inj g.q.qA hw hnw hdom J hJ) O _ i, hpB, cW_mod]
include hpd in
theorem ukey_out (hdom : wd w g.q.dom ≠ wd w g.q.domD) (a : Lat g K) (O : Oracle w)
    (c : Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) (k : Word w)
    (hk : ∀ i v, J i ≠ some (k, v)) :
    ukey p (OcD g J hBK a O c) k = ukey p O k := by
  apply Fin.ext
  unfold ukey hBk OcD CombX.Close140A.Oc
  simp only
  rw [updM_other]
  intro i h
  unfold qR rptI at h
  rcases hJi : J i with _ | ⟨k', v'⟩
  · rw [hJi] at h
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_one] at h1
    rw [hpd] at h1
    exact hdom h1.symm
  · rw [hJi] at h
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero] at h0
    exact hk i v' (by rw [hJi, h0])
end
end CombX.C6Ukey
end
section
set_option autoImplicit false
namespace CombX.ExtRec
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.Place CombX.BuildG SmallX.EmbedR960 PerfORAM CombX.ExtG CombX.ExtTail CombX.RDUnif
open OblivCircuit (Circuit readRecs Rec)
variable {w : ℕ}
theorem mks_enc (hw : 1 ≤ w) {N : ℕ} (D : Fin N → Elem w) :
    mks (fun j => (encElem (D j) : Rec w 3)) = fun j => (D j).isSome := by
  funext j
  unfold mks mkC OptCompact.header
  cases hD : D j with
  | none =>
    simp only [hD, Option.isSome_none]
    show decide (Word.zero w = Word.ofNat w 1) = false
    simp only [decide_eq_false_iff_not]
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    have h2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    omega
  | some kv =>
    obtain ⟨k, v⟩ := kv
    simp only [hD, Option.isSome_some]
    show decide ((![Word.ofNat w 1, k, v] : Fin 3 → Word w) 0 = Word.ofNat w 1) = true
    simp
theorem rd_dec_unif {μ : ℕ} (hμ : μ < 2 ^ w) (x : Fin μ → Rec w 3)
    (hx : ∀ i, isDum x i → x i = fun _ => Word.zero w) (H : Finset (Equiv.Perm (Fin μ)))
    (hH : H.Nonempty) (hHc : ∀ ρ ∈ H, ∀ π ∈ SF (x ∘ ⇑ρ), ρ * π ∈ H) :
    (PMF.uniformOfFinset H hH).bind (fun ρ : Equiv.Perm (Fin μ) =>
      (PMF.uniformOfFintype (cRD w μ).Tape).map fun u i =>
        decElem (OptShuffle.output (cRD w μ) u (x ∘ ⇑ρ) i)) =
    (PMF.uniformOfFintype (Equiv.Perm (Fin μ))).map
      fun (π : Equiv.Perm (Fin μ)) (i : Fin μ) => decElem ((x ∘ ⇑π) i) := by
  have e1 := rd_unif hμ (fun _ => Word.zero w) x hx H hH hHc
  have e2 := congrArg (PMF.map fun y : Fin μ → Rec w 3 => fun i => decElem (y i)) e1
  rw [PMF.map_bind, PMF.map_comp] at e2
  simp only [PMF.map_comp] at e2
  exact e2
end CombX.ExtRec
end
section
set_option autoImplicit false
namespace CombX.C6Count
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.FictBins CombX.Roles CombX.PreSub CombX.PileIn CombX.SubIn CombX.PileLat CombX.CombSIn CombX.HybPost CombX.Look CombX.ExtRec CombX.ExtSrc CombX.SpecPi CombX.SpecS CombX.Compact CombX.Outer140 CombX.RoleMem CombX.BinsLat
open OblivCircuit (Rec)
variable {w : ℕ}
theorem rinv_spec {n : ℕ} {R : Type} (Ro : Fin n → R) (r : R) (i : Fin n) (h : rinv Ro r = some i) :
    Ro i = r := by
  unfold rinv at h
  split_ifs at h with hex
  · simp only [Option.some.injEq] at h
    rw [← h]; exact Classical.choose_spec hex
theorem dropS_ne {n : ℕ} {St : Finset (Fin n)} {I : Fin n → Elem w} {i : Fin n}
    (h : OblivHTSpec.dropS St I i ≠ none) : i ∉ St ∧ I i ≠ none := by
  unfold OblivHTSpec.dropS at h
  split_ifs at h with hi
  · exact absurd rfl h
  · exact ⟨hi, h⟩
theorem dropS_eq {n : ℕ} {St : Finset (Fin n)} {I : Fin n → Elem w} {i : Fin n} (hi : i ∉ St) :
    OblivHTSpec.dropS St I i = I i := by
  unfold OblivHTSpec.dropS; rw [if_neg hi]
section spec
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
  {jP : ℕ} (StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK)))
  {jB m L : ℕ} {Λ : Type} [iN : Nonempty Λ]
  (lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ))
  (stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ))
  {jC : ℕ} (StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m)))
  (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (cs : List (BCo Λ m))
noncomputable def posP (q : Fin (g.q.n - g.q.nK)) : Fin g.q.n :=
  σTC w g.q.n (mks (fun p => encElem (ovE g.q.μ (Lf t) β (J ∘ ⇑π) p)))
    ⟨q.val, lt_of_lt_of_le q.2 (Nat.sub_le _ _)⟩
def jOf (P : Fin (g.q.B * m)) : Fin g.q.B := ⟨P.val / m, div_lt_of_fin P⟩
def pOf (P : Fin (g.q.B * m)) : Fin m := ⟨P.val % m, Nat.mod_lt _ (pos_of_fin P)⟩
noncomputable def sOf (P : Fin (g.q.B * m)) : Option (Fin g.q.μ) :=
  stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J (RoJ g β hβ π t) (jOf g P)))
    (cLof cs (jOf g P)).1 ((cLof cs (jOf g P)).2 (pOf g P))
noncomputable def fS (θ : Fin g.q.B → Fin g.q.μ → Option (Fin L)) :
    SrcI (g.q.n - g.q.nK) g.q.B g.q.μ (g.q.B * m) → Option (Fin g.q.n)
  | .inl q => some (π (posP g β J t π q))
  | .inr (.inl ur) => ((θ ur.1 ur.2).bind (LBof g β hβ J t lay (HB := HB) O π cs ur.1)).bind
      fun s => rinv (RoJ g β hβ π t) (Sum.inl (ur.1, s))
  | .inr (.inr P) => (sOf g β hβ J t stp (HB := HB) O π cs P).bind
      fun s => rinv (RoJ g β hβ π t) (Sum.inl (jOf g P, s))
end spec
end CombX.C6Count
end
section
set_option autoImplicit false
namespace CombX.C6Mass
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.SpecPi CombX.SpecW CombX.BinsLat CombX.CombSIn CombX.PreSub
open OblivCircuit (uprob)
open scoped ENNReal
variable {w : ℕ}
open Classical in
theorem fill_bad {A γ : Type*} (W : PMF A) (G : A → Prop) (X : A → PMF γ) (I : PMF γ)
    (hle : ∀ z, ∑' a, W a * (if G a then X a z else 0) ≤ I z) :
    ∃ Y : PMF γ, W.bind (fun a => if G a then X a else Y) = I := by
  set gp : γ → ℝ≥0∞ := fun z => ∑' a, W a * (if G a then X a z else 0) with hgp
  set pb : ℝ≥0∞ := ∑' a, W a * (if G a then 0 else 1) with hpb
  have hmg : ∑' z, gp z = 1 - pb := by
    have h1 : ∑' z, gp z = ∑' a, W a * (if G a then 1 else 0) := by
      rw [hgp, ENNReal.tsum_comm]
      refine tsum_congr fun a => ?_
      rw [ENNReal.tsum_mul_left]
      split_ifs
      · rw [PMF.tsum_coe]
      · simp
    have h2 : ∑' a, W a * (if G a then (1 : ℝ≥0∞) else 0) + pb = 1 := by
      rw [hpb, ← ENNReal.tsum_add]
      have e : ∀ a, W a * (if G a then (1 : ℝ≥0∞) else 0) + W a * (if G a then 0 else 1) = W a :=
        fun a => by split_ifs <;> simp
      simp only [e]
      exact PMF.tsum_coe W
    have hpbt : pb ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq h2)
    rw [h1]
    exact ENNReal.eq_sub_of_add_eq hpbt h2
  have hpb1 : pb ≤ 1 := by
    have : pb ≤ ∑' a, W a := ENNReal.tsum_le_tsum fun a => by
      split_ifs <;> simp
    rwa [PMF.tsum_coe] at this
  by_cases h0 : pb = 0
  ·
    refine ⟨I, ?_⟩
    have hbad : ∀ a, W a ≠ 0 → G a := fun a ha => by
      by_contra hG
      have : W a * (if G a then 0 else 1) ≤ pb := ENNReal.le_tsum (f := fun a => W a * (if G a then 0 else 1)) a
      rw [if_neg hG, mul_one, h0] at this
      exact ha (le_antisymm this zero_le)
    have hgI : ∀ z, gp z = I z := by
      have hm : ∑' z, gp z = ∑' z, I z := by rw [hmg, h0, tsub_zero, PMF.tsum_coe]
      have hfin : ∑' z, gp z ≠ ⊤ := by rw [hmg]; exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
      intro z
      by_contra hz
      have hlt : gp z < I z := lt_of_le_of_ne (hle z) hz
      have := ENNReal.tsum_lt_tsum hfin (fun z => hle z) hlt
      rw [hm] at this
      exact lt_irrefl _ this
    ext z
    rw [PMF.bind_apply, ← hgI z]
    refine tsum_congr fun a => ?_
    by_cases ha : W a = 0
    · simp [ha]
    · rw [if_pos (hbad a ha), if_pos (hbad a ha)]
  ·
    have hpbt : pb ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hpb1
    have hgpt : ∀ z, gp z ≠ ⊤ := fun z => ne_top_of_le_ne_top (PMF.apply_ne_top I z) (hle z)
    let f : γ → ℝ≥0∞ := fun z => (I z - gp z) / pb
    have hf : HasSum f 1 := by
      have hs : ∑' z, (I z - gp z) = pb := by
        have hs1 : ∑' z, (I z - gp z) + ∑' z, gp z = 1 := by
          rw [← ENNReal.tsum_add]
          have hc : ∀ z, I z - gp z + gp z = I z := fun z => tsub_add_cancel_of_le (hle z)
          simp only [hc]
          exact PMF.tsum_coe I
        rw [hmg] at hs1
        have h1p : 1 - pb ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
        rw [ENNReal.eq_sub_of_add_eq h1p hs1, ENNReal.sub_sub_cancel ENNReal.one_ne_top hpb1]
      have : ∑' z, f z = 1 := by
        simp only [f, div_eq_mul_inv]
        rw [ENNReal.tsum_mul_right, hs, ENNReal.mul_inv_cancel h0 hpbt]
      rw [← this]
      exact ENNReal.summable.hasSum
    refine ⟨⟨f, hf⟩, ?_⟩
    ext z
    rw [PMF.bind_apply]
    have e : ∀ a, W a * (if G a then X a else (⟨f, hf⟩ : PMF γ)) z =
        W a * (if G a then X a z else 0) + W a * (if G a then 0 else 1) * f z := fun a => by
      by_cases hG : G a
      · have h1 : (if G a then X a else (⟨f, hf⟩ : PMF γ)) = X a := if_pos hG
        have h2 : (if G a then X a z else 0) = X a z := if_pos hG
        have h3 : (if G a then (0 : ℝ≥0∞) else 1) = 0 := if_pos hG
        rw [h1, h2, h3, mul_zero, zero_mul, add_zero]
      · have h1 : (if G a then X a else (⟨f, hf⟩ : PMF γ)) = ⟨f, hf⟩ := if_neg hG
        have h2 : (if G a then X a z else 0) = 0 := if_neg hG
        have h3 : (if G a then (0 : ℝ≥0∞) else 1) = 1 := if_neg hG
        rw [h1, h2, h3, mul_zero, zero_add, mul_one]
        rfl
    simp only [e]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    show gp z + pb * ((I z - gp z) / pb) = I z
    rw [ENNReal.mul_div_cancel h0 hpbt, add_tsub_cancel_of_le (hle z)]
end CombX.C6Mass
end
section
set_option autoImplicit false
namespace CombX.Params
open OblivCircuit OptBins CombX.Load
noncomputable def dlt (l : ℕ) : ℝ := 1 / (4 * (l : ℝ) ^ 2)
variable {n l : ℕ}
theorem two_pow_xx_le (hl : 1 ≤ l) : 2 ^ xx l ≤ l := Nat.pow_log_le_self 2 (by omega)
theorem lt_two_pow_xx : l < 2 ^ (xx l + 1) := Nat.lt_pow_succ_log_self (by norm_num) l
theorem xx_le_log (hl : 1 ≤ l) (hn : l ^ 11 ≤ n) : 9 * xx l ≤ Nat.log 2 n := by
  have h1 : 2 ^ (9 * xx l) ≤ n := by
    calc 2 ^ (9 * xx l) ≤ 2 ^ (11 * xx l) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ xx l) ^ 11 := by rw [← pow_mul]; ring_nf
      _ ≤ l ^ 11 := Nat.pow_le_pow_left (two_pow_xx_le hl) 11
      _ ≤ n := hn
  exact Nat.le_log_of_pow_le (by norm_num) h1
theorem bmu_eq (hl : 1 ≤ l) (hn : l ^ 11 ≤ n) : BB n l * mu l = 2 ^ Nat.log 2 n := by
  unfold BB mu; rw [← pow_add]; congr 1; have := xx_le_log hl hn; omega
theorem n_pos (hl : 1 ≤ l) (hn : l ^ 11 ≤ n) : 0 < n :=
  lt_of_lt_of_le (Nat.one_le_pow _ _ (by omega)) hn
theorem bmu_le (hl : 1 ≤ l) (hn : l ^ 11 ≤ n) : BB n l * mu l ≤ n := by
  rw [bmu_eq hl hn]; exact Nat.pow_log_le_self 2 (n_pos hl hn).ne'
theorem lt_bmu (hl : 1 ≤ l) (hn : l ^ 11 ≤ n) : n < 2 * (BB n l * mu l) := by
  rw [bmu_eq hl hn, ← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num) n
theorem l9_le (hl : 1 ≤ l) : l ^ 9 ≤ 512 * mu l := by
  have h := lt_two_pow_xx (l := l)
  have : l ^ 9 ≤ (2 ^ (xx l + 1)) ^ 9 := Nat.pow_le_pow_left h.le 9
  calc l ^ 9 ≤ (2 ^ (xx l + 1)) ^ 9 := this
    _ = 512 * mu l := by unfold mu; rw [← pow_mul]; ring_nf
theorem nP_ge (hl : 2 ≤ l) (hn : l ^ 11 ≤ n) : (n : ℝ) / (2 * (l : ℝ) ^ 2) ≤ nP n l := by
  unfold nP
  have hl2 : 0 < l ^ 2 := by positivity
  have hq : 2 ≤ n / l ^ 2 := by
    rw [Nat.le_div_iff_mul_le hl2]
    calc 2 * l ^ 2 ≤ l ^ 9 * l ^ 2 := Nat.mul_le_mul_right _ (by
          calc 2 ≤ 2 ^ 9 := by norm_num
            _ ≤ l ^ 9 := Nat.pow_le_pow_left hl 9)
      _ = l ^ 11 := by ring
      _ ≤ n := hn
  have hmod := Nat.div_add_mod n (l ^ 2)
  have hlt := Nat.mod_lt n hl2
  have hl2R : (0 : ℝ) < (l : ℝ) ^ 2 := by exact_mod_cast hl2
  rw [div_le_iff₀ (by positivity)]
  have hR : (n : ℝ) = (l : ℝ) ^ 2 * ((n / l ^ 2 : ℕ) : ℝ) + ((n % l ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hmod.symm
  have hltR : ((n % l ^ 2 : ℕ) : ℝ) < (l : ℝ) ^ 2 := by exact_mod_cast hlt
  have hqR : (2 : ℝ) ≤ ((n / l ^ 2 : ℕ) : ℝ) := by exact_mod_cast hq
  nlinarith
theorem nK_cast : (nK n l : ℝ) = n - nP n l := by unfold nK; rw [Nat.cast_sub nP_le]
theorem h1_param (hl : 2 ≤ l) (hn : l ^ 11 ≤ n) :
    (1 + dlt l) * (nK n l : ℝ) ≤ (1 - dlt l) * n := by
  have hp := nP_ge hl hn
  rw [nK_cast]
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have hl2R : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hd : dlt l * (2 * n) = (n : ℝ) / (2 * (l : ℝ) ^ 2) := by unfold dlt; field_simp; ring
  have hnn : (0 : ℝ) ≤ nP n l := by positivity
  have hd0 : 0 ≤ dlt l := by unfold dlt; positivity
  have t1 : dlt l * (2 * n) ≤ nP n l := hd ▸ hp
  have t2 : 0 ≤ dlt l * nP n l := mul_nonneg hd0 hnn
  nlinarith
theorem dlt_le_one (hl : 1 ≤ l) : dlt l ≤ 1 := by
  unfold dlt
  have : (1 : ℝ) ≤ l := by exact_mod_cast hl
  rw [div_le_one (by positivity)]; nlinarith
theorem dlt_nonneg : 0 ≤ dlt l := by unfold dlt; positivity
theorem h2_param (hl : 1 ≤ l) (hn : l ^ 11 ≤ n) :
    (1 + dlt l) * ((nK n l : ℝ) / BB n l) ≤ (muP l : ℕ) := by
  have hB : (0 : ℝ) < BB n l := by exact_mod_cast BB_pos
  have hlt : (n : ℝ) < 2 * (BB n l * mu l) := by exact_mod_cast lt_bmu hl hn
  have hK : (nK n l : ℝ) ≤ n := by
    rw [nK_cast]; have : (0 : ℝ) ≤ nP n l := by positivity
    linarith
  have hd := dlt_le_one hl
  have hq : (nK n l : ℝ) / BB n l ≤ 2 * mu l := by
    rw [div_le_iff₀ hB]; nlinarith
  have hq0 : 0 ≤ (nK n l : ℝ) / BB n l := by positivity
  unfold muP; push_cast
  nlinarith [dlt_nonneg (l := l)]
theorem expo_le (hl : 1 ≤ l) (hn : l ^ 11 ≤ n) (m : ℕ) (hm : (n : ℝ) / 2 ≤ m) :
    (l : ℝ) ^ 5 / 49152 ≤ dlt l ^ 2 * ((m : ℝ) / BB n l) / 3 := by
  have hB : (0 : ℝ) < BB n l := by exact_mod_cast BB_pos
  have hle : (BB n l : ℝ) * mu l ≤ n := by exact_mod_cast bmu_le hl hn
  have h9 : (l : ℝ) ^ 9 ≤ 512 * mu l := by exact_mod_cast l9_le hl
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hmB : (mu l : ℝ) / 2 ≤ (m : ℝ) / BB n l := by
    rw [le_div_iff₀ hB]; nlinarith
  have hl4 : (0 : ℝ) < (l : ℝ) ^ 4 := by positivity
  have e : dlt l ^ 2 = 1 / (16 * (l : ℝ) ^ 4) := by unfold dlt; field_simp; ring
  rw [e]
  have h1 : (l : ℝ) ^ 5 / 49152 = ((l : ℝ) ^ 9 / 1024) * (1 / (16 * (l : ℝ) ^ 4)) / 3 := by
    field_simp; ring
  rw [h1]
  have hpos : (0 : ℝ) ≤ 1 / (16 * (l : ℝ) ^ 4) := by positivity
  have : (l : ℝ) ^ 9 / 1024 ≤ (m : ℝ) / BB n l := by linarith
  have := mul_le_mul_of_nonneg_right this hpos
  linarith
theorem gload_param (hl : 2 ≤ l) (hn : l ^ 11 ≤ n) :
    uprob (fun p : (Fin n → Fin (BB n l)) × (Fin (nK n l) → Fin (BB n l)) =>
        ¬ GLoad (muP l) p.1 p.2) ≤ 4 * n * Real.exp (-((l : ℝ) ^ 5 / 49152)) := by
  have h := gload_bad n (nK n l) (BB n l) (muP l) BB_pos (dlt l) dlt_nonneg (dlt_le_one (by omega))
    (h1_param hl hn) (h2_param (by omega) hn)
  have hl1 : 1 ≤ l := by omega
  have hBn : (BB n l : ℝ) ≤ n := by
    have := bmu_le hl1 hn
    have : BB n l ≤ n := le_trans (Nat.le_mul_of_pos_right _ mu_pos) this
    exact_mod_cast this
  have hnK : (n : ℝ) / 2 ≤ nK n l := by
    rw [nK_cast]
    have hp : (nP n l : ℝ) ≤ n / 2 := by
      have : nP n l ≤ n / 2 := by
        unfold nP; apply Nat.div_le_div_left _ (by norm_num)
        have : 2 * 2 ≤ l * l := Nat.mul_le_mul hl hl
        nlinarith
      calc (nP n l : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
        _ ≤ (n : ℝ) / 2 := Nat.cast_div_le
    linarith
  have hn2 : (n : ℝ) / 2 ≤ n := by
    have : (0 : ℝ) ≤ n := by positivity
    linarith
  have e1 : Real.exp (-(dlt l ^ 2) * ((n : ℝ) / BB n l) / 3) ≤ Real.exp (-((l : ℝ) ^ 5 / 49152)) := by
    apply Real.exp_le_exp.mpr
    have := expo_le hl1 hn n hn2
    linarith [show -(dlt l ^ 2) * ((n : ℝ) / BB n l) / 3 = -(dlt l ^ 2 * ((n : ℝ) / BB n l) / 3) by ring]
  have e2 : Real.exp (-(dlt l ^ 2) * ((nK n l : ℝ) / BB n l) / 3) ≤
      Real.exp (-((l : ℝ) ^ 5 / 49152)) := by
    apply Real.exp_le_exp.mpr
    have := expo_le hl1 hn (nK n l) hnK
    linarith [show -(dlt l ^ 2) * ((nK n l : ℝ) / BB n l) / 3 =
      -(dlt l ^ 2 * ((nK n l : ℝ) / BB n l) / 3) by ring]
  have hE : 0 ≤ Real.exp (-((l : ℝ) ^ 5 / 49152)) := (Real.exp_pos _).le
  have hB0 : (0 : ℝ) ≤ BB n l := by positivity
  calc _ ≤ _ := h
    _ ≤ 2 * (n : ℝ) * Real.exp (-((l : ℝ) ^ 5 / 49152)) +
        2 * (n : ℝ) * Real.exp (-((l : ℝ) ^ 5 / 49152)) := by
      apply add_le_add
      · exact mul_le_mul (by linarith) e1 (Real.exp_pos _).le (by positivity)
      · exact mul_le_mul (by linarith) e2 (Real.exp_pos _).le (by positivity)
    _ = 4 * n * Real.exp (-((l : ℝ) ^ 5 / 49152)) := by ring
theorem gload_R2 (hl : 64 ≤ l) (hn : l ^ 11 ≤ n) :
    uprob (fun p : (Fin n → Fin (BB n l)) × (Fin (nK n l) → Fin (BB n l)) =>
        ¬ GLoad (muP l) p.1 p.2) ≤
      (n : ℝ) ^ 2 * ((l : ℝ) ^ ((l : ℝ) / 2))⁻¹ / 8 := by
  refine (gload_param (by omega) hn).trans ?_
  have hlR : (64 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast n_pos (by omega) hn
  have hrp : (l : ℝ) ^ ((l : ℝ) / 2) ≤ Real.exp ((l : ℝ) ^ 2 / 2) := by
    rw [Real.rpow_def_of_pos hl0]
    apply Real.exp_le_exp.mpr
    have := Real.log_le_sub_one_of_pos hl0
    nlinarith
  have hrp0 : 0 < (l : ℝ) ^ ((l : ℝ) / 2) := Real.rpow_pos_of_pos hl0 _
  have hkey : 32 * Real.exp (-((l : ℝ) ^ 5 / 49152)) * Real.exp ((l : ℝ) ^ 2 / 2) ≤ 1 := by
    have h32 : (32 : ℝ) ≤ Real.exp 8 := by
      have h2 : Real.exp 8 = (Real.exp 2 * Real.exp 2) * (Real.exp 2 * Real.exp 2) := by
        simp only [← Real.exp_add]; norm_num
      have h3 := Real.add_one_le_exp 2
      have h4 : 9 ≤ Real.exp 2 * Real.exp 2 := by nlinarith
      rw [h2]; nlinarith
    have hex : -((l : ℝ) ^ 5 / 49152) + (l : ℝ) ^ 2 / 2 + 8 ≤ 0 := by
      have h3 : (64 : ℝ) ^ 3 ≤ (l : ℝ) ^ 3 := by gcongr
      have h2 : (0 : ℝ) ≤ (l : ℝ) ^ 2 := by positivity
      nlinarith
    calc 32 * Real.exp (-((l : ℝ) ^ 5 / 49152)) * Real.exp ((l : ℝ) ^ 2 / 2)
        ≤ Real.exp 8 * Real.exp (-((l : ℝ) ^ 5 / 49152)) * Real.exp ((l : ℝ) ^ 2 / 2) := by
          gcongr
      _ = Real.exp (-((l : ℝ) ^ 5 / 49152) + (l : ℝ) ^ 2 / 2 + 8) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hex
      _ = 1 := Real.exp_zero
  have hE : 0 < Real.exp (-((l : ℝ) ^ 5 / 49152)) := Real.exp_pos _
  have hA : 32 * Real.exp (-((l : ℝ) ^ 5 / 49152)) * (l : ℝ) ^ ((l : ℝ) / 2) ≤ n := by
    calc 32 * Real.exp (-((l : ℝ) ^ 5 / 49152)) * (l : ℝ) ^ ((l : ℝ) / 2)
        ≤ 32 * Real.exp (-((l : ℝ) ^ 5 / 49152)) * Real.exp ((l : ℝ) ^ 2 / 2) := by gcongr
      _ ≤ 1 := hkey
      _ ≤ n := hnR
  rw [show (n : ℝ) ^ 2 * ((l : ℝ) ^ ((l : ℝ) / 2))⁻¹ / 8 =
      (n : ℝ) * ((n : ℝ) / (8 * (l : ℝ) ^ ((l : ℝ) / 2))) by field_simp]
  rw [show 4 * (n : ℝ) * Real.exp (-((l : ℝ) ^ 5 / 49152)) =
      (n : ℝ) * (4 * Real.exp (-((l : ℝ) ^ 5 / 49152))) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith
end CombX.Params
end
section
set_option autoImplicit false
namespace CombX.BudgetR2
open CombX.Params
theorem term_le (s N a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : (s + 1) * a ≤ 32 * N * b) :
    4 * ((s + 1).factorial : ℝ) / (32 * (N : ℝ)) ^ (s + 1) ≤
      4 * (b : ℝ) ^ (s + 1) / (a : ℝ) ^ (s + 1) := by
  have hf : ((s + 1).factorial : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ (s + 1) := by
    exact_mod_cast Nat.factorial_le_pow (s + 1)
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hR : ((s + 1 : ℕ) : ℝ) * a / b ≤ 32 * (N : ℝ) := by
    rw [div_le_iff₀ hbR]; exact_mod_cast h
  have hpos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) * a / b := by
    have : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
    positivity
  calc 4 * ((s + 1).factorial : ℝ) / (32 * (N : ℝ)) ^ (s + 1)
      ≤ 4 * ((s + 1 : ℕ) : ℝ) ^ (s + 1) / (32 * (N : ℝ)) ^ (s + 1) := by
        gcongr
    _ ≤ 4 * ((s + 1 : ℕ) : ℝ) ^ (s + 1) / (((s + 1 : ℕ) : ℝ) * a / b) ^ (s + 1) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_left₀ hpos.le hR _
    _ = 4 * (b : ℝ) ^ (s + 1) / (a : ℝ) ^ (s + 1) := by
        have : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
        rw [div_pow, mul_pow]
        field_simp
theorem eps_ge (n l : ℕ) (hl : 1 ≤ l) :
    (n : ℝ) ^ 2 / (l : ℝ) ^ l ≤ (n : ℝ) ^ 2 * ((l : ℝ) ^ ((l : ℝ) / 2))⁻¹ := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h1 : (l : ℝ) ^ ((l : ℝ) / 2) ≤ (l : ℝ) ^ l := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl1 (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
  have h0 : (0 : ℝ) < (l : ℝ) ^ ((l : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ h0 h1) (by positivity)
theorem frac_le (n l X Y : ℕ) (hl : 1 ≤ l) (hY : 0 < Y) (h : 16 * X * l ^ l ≤ n ^ 2 * Y) :
    (X : ℝ) / Y ≤ (n : ℝ) ^ 2 * ((l : ℝ) ^ ((l : ℝ) / 2))⁻¹ / 16 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (eps_ge n l hl) (by norm_num))
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hlR : (0 : ℝ) < (l : ℝ) ^ l := by
    have : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    positivity
  rw [div_div, div_le_div_iff₀ hYR (by positivity)]
  have : ((16 * X * l ^ l : ℕ) : ℝ) ≤ ((n ^ 2 * Y : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  nlinarith
variable {n l : ℕ}
theorem pile_R2 (hl : 64 ≤ l) (hn : l ^ 11 ≤ n) :
    4 * ((l + 1).factorial : ℝ) / (32 * ((nP n l : ℕ) : ℝ)) ^ (l + 1) ≤
      (n : ℝ) ^ 2 * ((l : ℝ) ^ ((l : ℝ) / 2))⁻¹ / 16 := by
  have hl0 : 0 < l := by omega
  have h9 : l ^ 9 ≤ nP n l := by
    unfold nP
    rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]
    exact hn
  have hP : (l + 1) * (8 * l ^ 8) ≤ 32 * nP n l * 1 := by
    have e : l ^ 9 = l * l ^ 8 := by ring
    have hl8 : 0 < l ^ 8 := by positivity
    rw [e] at h9
    nlinarith
  refine le_trans (term_le l (nP n l) (8 * l ^ 8) 1 (by positivity) one_pos hP) ?_
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ hl0) hn
  have key : 16 * (4 * 1 ^ (l + 1)) * l ^ l ≤ n ^ 2 * (8 * l ^ 8) ^ (l + 1) := by
    rw [one_pow, mul_one, mul_pow, ← pow_mul]
    have h64 : 64 ≤ 8 ^ (l + 1) := by
      calc 64 = 8 ^ 2 := by norm_num
        _ ≤ 8 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hll : l ^ l ≤ l ^ (8 * (l + 1)) := Nat.pow_le_pow_right hl0 (by omega)
    have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn1
    calc 16 * 4 * l ^ l = 64 * l ^ l := by ring
      _ ≤ 8 ^ (l + 1) * l ^ (8 * (l + 1)) := Nat.mul_le_mul h64 hll
      _ ≤ n ^ 2 * (8 ^ (l + 1) * l ^ (8 * (l + 1))) := Nat.le_mul_of_pos_left _ hn2
  have := frac_le n l (4 * 1 ^ (l + 1)) ((8 * l ^ 8) ^ (l + 1)) (by omega) (by positivity) key
  push_cast at this ⊢
  exact this
theorem BB_le (hl : 1 ≤ l) (hn : l ^ 11 ≤ n) : BB n l ≤ n :=
  le_trans (Nat.le_mul_of_pos_right _ mu_pos) (bmu_le hl hn)
theorem bins_R2 (hl : 64 ≤ l) (hn : l ^ 11 ≤ n) :
    (BB n l : ℝ) * (4 * ((l + 1).factorial : ℝ) / (32 * (muP l : ℝ)) ^ (l + 1)) ≤
      (n : ℝ) ^ 2 * ((l : ℝ) ^ ((l : ℝ) / 2))⁻¹ / 16 := by
  have hl0 : 0 < l := by omega
  have h9 := l9_le (l := l) (by omega)
  have hB : (l + 1) * l ^ 8 ≤ 32 * muP l * 8 := by
    unfold muP
    have e : l ^ 9 = l * l ^ 8 := by ring
    have hl8 : 0 < l ^ 8 := by positivity
    rw [e] at h9
    nlinarith
  have ht := term_le l (muP l) (l ^ 8) 8 (by positivity) (by norm_num) hB
  have hBn := BB_le (n := n) (l := l) (by omega) hn
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ hl0) hn
  have key : 16 * (BB n l * (4 * 8 ^ (l + 1))) * l ^ l ≤ n ^ 2 * (l ^ 8) ^ (l + 1) := by
    rw [← pow_mul]
    have h8 : 8 ^ (l + 1) ≤ l ^ (l + 1) := Nat.pow_le_pow_left (by omega) _
    have hnn : n ≤ n ^ 2 := by nlinarith
    calc 16 * (BB n l * (4 * 8 ^ (l + 1))) * l ^ l = 64 * BB n l * 8 ^ (l + 1) * l ^ l := by ring
      _ ≤ l * n * l ^ (l + 1) * l ^ l := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul _ h8
          exact Nat.mul_le_mul (by omega) hBn
      _ = n * l ^ (2 * l + 2) := by ring
      _ ≤ n ^ 2 * l ^ (8 * (l + 1)) :=
          Nat.mul_le_mul hnn (Nat.pow_le_pow_right hl0 (by omega))
  have hf := frac_le n l (BB n l * (4 * 8 ^ (l + 1))) ((l ^ 8) ^ (l + 1)) (by omega) (by positivity) key
  calc (BB n l : ℝ) * (4 * ((l + 1).factorial : ℝ) / (32 * (muP l : ℝ)) ^ (l + 1))
      ≤ (BB n l : ℝ) * (4 * ((8 : ℕ) : ℝ) ^ (l + 1) / ((l ^ 8 : ℕ) : ℝ) ^ (l + 1)) :=
        mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
    _ = ((BB n l * (4 * 8 ^ (l + 1)) : ℕ) : ℝ) / (((l ^ 8) ^ (l + 1) : ℕ) : ℝ) := by
        push_cast; ring
    _ ≤ _ := hf
theorem combS_R2 (hl : 64 ≤ l) (hn : l ^ 11 ≤ n) (mb : ℕ) (hmb : mb = 2 * (l + 1) ∨ mb = 0) :
    4 * ((l + 1).factorial : ℝ) / (32 * ((BB n l * mb : ℕ) : ℝ)) ^ (l + 1) ≤
      (n : ℝ) ^ 2 * ((l : ℝ) ^ ((l : ℝ) / 2))⁻¹ / 16 := by
  have hl0 : 0 < l := by omega
  have hε : 0 ≤ (n : ℝ) ^ 2 * ((l : ℝ) ^ ((l : ℝ) / 2))⁻¹ / 16 := by
    have : (0 : ℝ) < l := by exact_mod_cast hl0
    have := Real.rpow_pos_of_pos this ((l : ℝ) / 2)
    positivity
  rcases hmb with rfl | rfl
  ·
    have hlt := lt_bmu (n := n) (l := l) (by omega) hn
    have hmu : mu l ≤ l ^ 9 := by
      unfold mu; rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (two_pow_xx_le (l := l) (by omega)) 9
    have hl2 : l ^ 2 ≤ 2 * BB n l := by
      by_contra hc
      rw [not_le] at hc
      have h1 : 2 * (BB n l * mu l) ≤ 2 * BB n l * l ^ 9 := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hmu
      have h2 : 2 * BB n l * l ^ 9 < l ^ 2 * l ^ 9 :=
        Nat.mul_lt_mul_of_pos_right hc (by positivity)
      have h3 : l ^ 2 * l ^ 9 = l ^ 11 := by ring
      omega
    have hC : (l + 1) * (32 * l ^ 2) ≤ 32 * (BB n l * (2 * (l + 1))) * 1 := by
      have : 32 * (BB n l * (2 * (l + 1))) * 1 = (l + 1) * (32 * (2 * BB n l)) := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl2)
    refine le_trans (term_le l _ (32 * l ^ 2) 1 (by positivity) one_pos hC) ?_
    have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ hl0) hn
    have key : 16 * (4 * 1 ^ (l + 1)) * l ^ l ≤ n ^ 2 * (32 * l ^ 2) ^ (l + 1) := by
      rw [one_pow, mul_one, mul_pow, ← pow_mul]
      have h64 : 64 ≤ 32 ^ (l + 1) := by
        calc 64 ≤ 32 ^ 2 := by norm_num
          _ ≤ 32 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hll : l ^ l ≤ l ^ (2 * (l + 1)) := Nat.pow_le_pow_right hl0 (by omega)
      have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn1
      calc 16 * 4 * l ^ l = 64 * l ^ l := by ring
        _ ≤ 32 ^ (l + 1) * l ^ (2 * (l + 1)) := Nat.mul_le_mul h64 hll
        _ ≤ n ^ 2 * (32 ^ (l + 1) * l ^ (2 * (l + 1))) := Nat.le_mul_of_pos_left _ hn2
    have := frac_le n l (4 * 1 ^ (l + 1)) ((32 * l ^ 2) ^ (l + 1)) (by omega) (by positivity) key
    push_cast at this ⊢
    exact this
  · simp only [mul_zero, Nat.cast_zero, zero_pow (Nat.succ_ne_zero l), div_zero]
    exact hε
theorem del_R2 (hl : 64 ≤ l) (hn : l ^ 11 ≤ n) (mb : ℕ) (hmb : mb = 2 * (l + 1) ∨ mb = 0) :
    4 * ((l + 1).factorial : ℝ) / (32 * ((nP n l : ℕ) : ℝ)) ^ (l + 1) +
        (BB n l : ℝ) * (4 * ((l + 1).factorial : ℝ) / (32 * (muP l : ℝ)) ^ (l + 1)) +
        4 * ((l + 1).factorial : ℝ) / (32 * ((BB n l * mb : ℕ) : ℝ)) ^ (l + 1) ≤
      3 * ((n : ℝ) ^ 2 * ((l : ℝ) ^ ((l : ℝ) / 2))⁻¹) / 16 := by
  have h1 := pile_R2 hl hn
  have h2 := bins_R2 hl hn
  have h3 := combS_R2 hl hn mb hmb
  linarith
theorem del140_R2 {w : ℕ} (g : CombX.BuildG.BG w) (hl : 64 ≤ l) (hn : l ^ 11 ≤ n)
    (hgP : g.q.n - g.q.nK = nP n l) (hgB : g.q.B = BB n l) (hgμ : g.q.μ = muP l)
    (mb : ℕ) (hmb : mb = 2 * (l + 1) ∨ mb = 0) :
    CombX.Close140A.del140 g l l l mb ≤ 3 * ((n : ℝ) ^ 2 * ((l : ℝ) ^ ((l : ℝ) / 2))⁻¹) / 16 := by
  unfold CombX.Close140A.del140
  rw [hgP, hgB, hgμ]
  exact del_R2 hl hn mb hmb
end CombX.BudgetR2
end
section
set_option autoImplicit false
namespace CombX.C6Clip
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.SpecPi CombX.SpecW CombX.BinsLat CombX.CombSIn CombX.PreSub CombX.C6Mass CombX.PileLat
open OblivCircuit (uprob)
open scoped ENNReal
variable {w : ℕ}
theorem clipF_ok {n : ℕ} {β : Type} (m : ℕ) (St : (Fin n → Option β) → Finset (Fin n))
    (hv : Fin n → Option β) :
    (clipF m St hv).card ≤ m ∧ ∀ i ∈ clipF m St hv, (hv i).isSome = true := by
  unfold clipF; split_ifs with h
  · exact h
  · simp
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.JunkB CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
open CombX.SpecS
variable {w : ℕ}
section budget
open CombX.Params CombX.BudgetR2
theorem budget_R2C {n l : ℕ} {w : ℕ} (g : CombX.BuildG.BG w) (hl : 64 ≤ l) (hn : l ^ 11 ≤ n)
    (hgP : g.q.n - g.q.nK = nP n l) (hgB : g.q.B = BB n l) (hgμ : g.q.μ = muP l)
    (mb : ℕ) (hmb : mb = 2 * (l + 1) ∨ mb = 0) (G : ℝ)
    (hG : G ≤ (n : ℝ) ^ 2 * ((l : ℝ) ^ ((l : ℝ) / 2))⁻¹ / 8) :
    CombX.Close140A.del140 g l l l mb + G +
        (CombX.Close140A.del140 g l l l mb + CombX.Close140A.del140 g l l l mb) ≤
      (n : ℝ) ^ 2 * ((l : ℝ) ^ ((l : ℝ) / 2))⁻¹ := by
  have h := del140_R2 g hl hn hgP hgB hgμ mb hmb
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((l : ℝ) ^ ((l : ℝ) / 2))⁻¹ := by positivity
  linarith
end budget
end CombX.C6Clip
end
section
set_option autoImplicit false
namespace CombX.C6Hash
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.Retag OblivRAMLib.TwoChoice CombX.BadG CombX.BuildG CombX.Outer140 CombX.Fact0
open OblivCircuit (uprob)
section gen
variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]
def DepOn {γ : Type} (S : Set D) (F : (D → X) → γ) : Prop :=
  ∀ O O' : D → X, (∀ d ∈ S, O d = O' d) → F O = F O'
omit [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X] in
theorem DepOn.mono {γ : Type} {S T : Set D} {F : (D → X) → γ} (h : DepOn S F) (hST : S ⊆ T) :
    DepOn T F := fun O O' hO => h O O' fun d hd => hO d (hST hd)
omit [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X] in
theorem DepOn.pair {γ δ : Type} {S : Set D} {F : (D → X) → γ} {G : (D → X) → δ} (hF : DepOn S F)
    (hG : DepOn S G) : DepOn S (fun O => (F O, G O)) := fun O O' hO => by
  show (F O, G O) = (F O', G O')
  rw [hF O O' hO, hG O O' hO]
theorem uniform_map_fst {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {γ : Type}
    (f : α → γ) :
    (PMF.uniformOfFintype (α × β)).map (fun p => f p.1) = (PMF.uniformOfFintype α).map f := by
  rw [uniform_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  have hc : ∀ a, (PMF.uniformOfFintype β).map (fun _ => f a) = PMF.pure (f a) := fun a =>
    PMF.map_const _ _
  simp only [hc]
  exact PMF.bind_pure_comp f _
theorem uniform_map_snd {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {γ : Type}
    (g : β → γ) :
    (PMF.uniformOfFintype (α × β)).map (fun p => g p.2) = (PMF.uniformOfFintype β).map g := by
  rw [uniform_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  exact bind_const_eq _ _ _ fun _ => rfl
theorem indep2 {α β : Type} (S : Set D) [DecidablePred (· ∈ S)] (F : (D → X) → α)
    (G : (D → X) → β) (hF : DepOn S F) (hG : DepOn Sᶜ G) :
    (PMF.uniformOfFintype (D → X)).map (fun O => (F O, G O)) =
      ((PMF.uniformOfFintype (D → X)).map F).bind fun a =>
        ((PMF.uniformOfFintype (D → X)).map G).map (Prod.mk a) := by
  let e : (D → X) ≃ ({d // d ∈ S} → X) × ({d // ¬ d ∈ S} → X) :=
    Equiv.piEquivPiSubtypeProd (fun d => d ∈ S) (fun _ => X)
  have hu : PMF.uniformOfFintype (D → X) =
      (PMF.uniformOfFintype (({d // d ∈ S} → X) × ({d // ¬ d ∈ S} → X))).map e.symm :=
    (uniform_map_equiv e.symm).symm
  let a0 : {d // d ∈ S} → X := fun _ => Classical.arbitrary X
  let b0 : {d // ¬ d ∈ S} → X := fun _ => Classical.arbitrary X
  have eF : ∀ p : ({d // d ∈ S} → X) × ({d // ¬ d ∈ S} → X),
      F (e.symm p) = F (e.symm (p.1, b0)) := fun p =>
    hF _ _ fun d hd => by simp [e, Equiv.piEquivPiSubtypeProd, hd]
  have eG : ∀ p : ({d // d ∈ S} → X) × ({d // ¬ d ∈ S} → X),
      G (e.symm p) = G (e.symm (a0, p.2)) := fun p =>
    hG _ _ fun d hd => by
      have hd' : ¬ d ∈ S := hd
      simp [e, Equiv.piEquivPiSubtypeProd, hd']
  rw [hu, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  simp only [Function.comp_def, eF, eG]
  rw [uniform_map_fst (β := {d // ¬ d ∈ S} → X) (fun a => F (e.symm (a, b0))),
    uniform_map_snd (α := {d // d ∈ S} → X) (fun b => G (e.symm (a0, b))), uniform_prod,
    PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext fun a => ?_)
  simp only [Function.comp_def, PMF.map_comp]
theorem restrict_uniform {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → D)
    (hp : Function.Injective p) :
    (PMF.uniformOfFintype (D → X)).map (fun O i => O (p i)) = PMF.uniformOfFintype (ι → X) := by
  classical
  apply close_zero_eq
  intro E
  rw [PMF.toOuterMeasure_map_apply]
  have h1 := uniform_prob_eq (α := D → X) (fun O => (fun i => O (p i)) ∈ E)
  have h2 := uniform_prob_eq (α := ι → X) (fun F => F ∈ E)
  simp only [Set.ofPred_mem_eq] at h2
  have h1' : ((PMF.uniformOfFintype (D → X)).toOuterMeasure
      ((fun O i => O (p i)) ⁻¹' E)).toReal = uprob (fun O : D → X => (fun i => O (p i)) ∈ E) := h1
  rw [h1', h2, uprob_restrict p hp (fun y => y ∈ E)]
  simp
end gen
variable {w : ℕ}
def ud (d τ : ℕ) (O : Oracle w) (k : Word w) : Word w :=
  O ![k, Word.ofNat w d, Word.ofNat w τ]
def udS (d τ : ℕ) : Set (Fin 3 → Word w) :=
  {x | x 1 = Word.ofNat w d ∧ x 2 = Word.ofNat w τ}
theorem hshT_dep (j τ b : ℕ) : DepOn (tagS (w := w) τ b) (hshT (w := w) j τ b) := by
  intro O O' hO
  funext k
  simp only [hshT, hsh, Function.comp_apply]
  rw [hO _ (tagF_mem τ b _), hO _ (tagF_mem τ b _)]
theorem ud_dep (d τ : ℕ) : DepOn (udS (w := w) d τ) (ud (w := w) d τ) := by
  intro O O' hO
  funext k
  exact hO _ ⟨rfl, rfl⟩
theorem ud_uniform (d τ : ℕ) :
    (PMF.uniformOfFintype (Oracle w)).map (ud d τ) = PMF.uniformOfFintype (Word w → Word w) := by
  have hinj : Function.Injective (fun k : Word w => (![k, Word.ofNat w d, Word.ofNat w τ] :
      Fin 3 → Word w)) := fun k k' h => by
    have := congrFun h 0
    simpa using this
  exact restrict_uniform _ hinj
def hash4 (jP τP bP jB τB bB jC τC bC d τ : ℕ) (O : Oracle w) :
    (Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) × (Word w → Fin (2 ^ jB) × Fin (2 ^ jB)) ×
      (Word w → Fin (2 ^ jC) × Fin (2 ^ jC)) × (Word w → Word w) :=
  (hshT jP τP bP O, hshT jB τB bB O, hshT jC τC bC O, ud d τ O)
theorem hash4_law (hw : 1 ≤ w) {jP τP bP jB τB bB jC τC bC d τ : ℕ}
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w)
    (hPB : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τB bB)
    (hPC : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τC bC)
    (hBC : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hPU : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ udS (w := w) d τ)
    (hBU : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ udS (w := w) d τ)
    (hCU : ∀ x, x ∈ tagS (w := w) τC bC → x ∉ udS (w := w) d τ) :
    (PMF.uniformOfFintype (Oracle w)).map (hash4 jP τP bP jB τB bB jC τC bC d τ) =
      (PMF.uniformOfFintype (Word w → Fin (2 ^ jP) × Fin (2 ^ jP))).bind fun x =>
      (PMF.uniformOfFintype (Word w → Fin (2 ^ jB) × Fin (2 ^ jB))).bind fun y =>
      (PMF.uniformOfFintype (Word w → Fin (2 ^ jC) × Fin (2 ^ jC))).bind fun z =>
      (PMF.uniformOfFintype (Word w → Word w)).map fun u => (x, y, z, u) := by
  classical
  have e3 := indep2 (tagS (w := w) τC bC) (hshT jC τC bC) (ud d τ) (hshT_dep jC τC bC)
    ((ud_dep d τ).mono fun x hx hC => hCU x hC hx)
  rw [hshT_uniform τC bC hw hjC hbC, ud_uniform] at e3
  have e2 := indep2 (tagS (w := w) τB bB) (hshT jB τB bB) (fun O => (hshT jC τC bC O, ud d τ O))
    (hshT_dep jB τB bB) (DepOn.pair ((hshT_dep jC τC bC).mono fun x hx hB => hBC x hB hx)
      ((ud_dep d τ).mono fun x hx hB => hBU x hB hx))
  rw [hshT_uniform τB bB hw hjB hbB, e3] at e2
  have e1 := indep2 (tagS (w := w) τP bP) (hshT jP τP bP)
    (fun O => (hshT jB τB bB O, hshT jC τC bC O, ud d τ O)) (hshT_dep jP τP bP)
    (DepOn.pair ((hshT_dep jB τB bB).mono fun x hx hP => hPB x hP hx)
      (DepOn.pair ((hshT_dep jC τC bC).mono fun x hx hP => hPC x hP hx)
        ((ud_dep d τ).mono fun x hx hP => hPU x hP hx)))
  rw [hshT_uniform τP bP hw hjP hbP, e2] at e1
  unfold hash4
  rw [e1]
  refine congrArg _ (funext fun x => ?_)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
def mdB (B : ℕ) (hB : 0 < B) (x : Word w) : Fin B := ⟨x.val % B, Nat.mod_lt _ hB⟩
theorem mdB_uniform {B K : ℕ} (hB : 0 < B) [NeZero B] [NeZero K] (hBK : K * B = 2 ^ w) :
    (PMF.uniformOfFintype (Word w → Word w)).map (fun y k => mdB B hB (y k)) =
      PMF.uniformOfFintype (Word w → Fin B) := by
  let c : Fin K × Fin B ≃ Word w := finProdFinEquiv.trans (finCongr hBK)
  have hc : ∀ x : Fin K × Fin B, mdB B hB (c x) = x.2 := fun x => by
    apply Fin.ext
    exact CombX.Fact0I.cW_mod hBK x.2 x.1
  let E : (Word w → Fin K) × (Word w → Fin B) ≃ (Word w → Word w) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr (Equiv.refl _) c)
  have hE : ∀ z, (fun k => mdB B hB (E z k)) = z.2 := fun z => by
    funext k
    simp only [E, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
      Function.comp_apply, id_eq]
    rw [hc]
    rfl
  rw [← uniform_map_equiv E, PMF.map_comp]
  have e2 : ((fun y k => mdB B hB (y k)) ∘ ⇑E) = fun z => (fun b => b) z.2 := funext hE
  rw [e2, uniform_map_snd (fun b => b)]
  exact PMF.map_id _
theorem hash4u_law (hw : 1 ≤ w) (p : CombX.Look.LkP w) {K : ℕ} [NeZero K]
    (hBK : K * p.B = 2 ^ w) {jP τP bP jB τB bB jC τC bC : ℕ}
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w)
    (hPB : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τB bB)
    (hPC : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τC bC)
    (hBC : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hPU : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ udS (w := w) p.dom p.tau)
    (hBU : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ udS (w := w) p.dom p.tau)
    (hCU : ∀ x, x ∈ tagS (w := w) τC bC → x ∉ udS (w := w) p.dom p.tau) :
    (PMF.uniformOfFintype (Oracle w)).map
        (fun O => (hshT jP τP bP O, hshT jB τB bB O, hshT jC τC bC O, CombX.Look.ukey p O)) =
      (PMF.uniformOfFintype (Word w → Fin (2 ^ jP) × Fin (2 ^ jP))).bind fun x =>
      (PMF.uniformOfFintype (Word w → Fin (2 ^ jB) × Fin (2 ^ jB))).bind fun y =>
      (PMF.uniformOfFintype (Word w → Fin (2 ^ jC) × Fin (2 ^ jC))).bind fun z =>
      (PMF.uniformOfFintype (Word w → Fin p.B)).map fun u => (x, y, z, u) := by
  have e : (fun O => (hshT jP τP bP O, hshT jB τB bB O, hshT jC τC bC O, CombX.Look.ukey p O)) =
      (fun t : (Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) × (Word w → Fin (2 ^ jB) × Fin (2 ^ jB)) ×
        (Word w → Fin (2 ^ jC) × Fin (2 ^ jC)) × (Word w → Word w) =>
          (t.1, t.2.1, t.2.2.1, fun k => mdB p.B p.hB (t.2.2.2 k))) ∘
        hash4 jP τP bP jB τB bB jC τC bC p.dom p.tau := rfl
  rw [e, ← PMF.map_comp, hash4_law hw hjP hbP hjB hbB hjC hbC hPB hPC hBC hPU hBU hCU]
  simp only [PMF.map_bind]
  refine congrArg _ (funext fun x => congrArg _ (funext fun y => congrArg _ (funext fun z => ?_)))
  have : NeZero p.B := ⟨p.hB.ne'⟩
  rw [← mdB_uniform p.hB hBK, PMF.map_comp, PMF.map_comp]
  rfl
theorem ocD_tag (g : BG w) (J : Fin g.q.n → Elem w) {K : ℕ} (hBK : K * g.q.B = 2 ^ w)
    (a : Lat g K) (O : Oracle w) (c : Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) (τ b : ℕ)
    (hq : ∀ p, qR g.q.qA J p ∉ tagS τ b) :
    OcD g J hBK a O c ∘ tagF τ b = O ∘ tagF τ b := by
  funext x
  simp only [Function.comp_apply]
  unfold OcD CombX.Close140A.Oc
  exact updM_other _ _ _ _ fun p hp => hq p (by
    have hp' : qR g.q.qA J p = tagF τ b x := hp
    rw [hp']; exact tagF_mem τ b x)
theorem ocD_hshT (g : BG w) (J : Fin g.q.n → Elem w) {K : ℕ} (hBK : K * g.q.B = 2 ^ w)
    (a : Lat g K) (O : Oracle w) (c : Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) (j τ b : ℕ)
    (hq : ∀ p, qR g.q.qA J p ∉ tagS τ b) :
    hshT j τ b (OcD g J hBK a O c) = hshT j τ b O := by
  funext k
  unfold hshT
  rw [ocD_tag g J hBK a O c τ b hq]
end CombX.C6Hash
end
section
set_option autoImplicit false
namespace CombX.C6Orun
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.Retag OblivRAMLib.TwoChoice CombX.BuildG CombX.Outer140 CombX.Fact0 CombX.Look CombX.C6Hash CombX.C6Ukey CombX.CoarseGe CombX.SpecW CombX.BadG
open scoped ENNReal
variable {w : ℕ}
open Classical in
noncomputable def patchB {n B : ℕ} (J : Fin n → Elem w) (bin : Fin n → Fin B) (u : Word w → Fin B) :
    Word w → Fin B :=
  fun k => if h : ∃ i, ∃ v, J i = some (k, v) then bin (Classical.choose h) else u k
theorem patchB_in {n B : ℕ} (J : Fin n → Elem w) (hJ : DistinctKeys J) (bin : Fin n → Fin B)
    (u : Word w → Fin B) (i : Fin n) (k v : Word w) (hi : J i = some (k, v)) :
    patchB J bin u k = bin i := by
  classical
  have h : ∃ i, ∃ v, J i = some (k, v) := ⟨i, v, hi⟩
  unfold patchB
  rw [dif_pos h]
  obtain ⟨v', hv'⟩ := Classical.choose_spec h
  rw [hJ _ _ k v' v hv' hi]
theorem patchB_out {n B : ℕ} (J : Fin n → Elem w) (bin : Fin n → Fin B) (u : Word w → Fin B)
    (k : Word w) (hk : ∀ i v, J i ≠ some (k, v)) : patchB J bin u k = u k := by
  classical
  unfold patchB
  rw [dif_neg (by rintro ⟨i, v, hv⟩; exact hk i v hv)]
noncomputable def h4 (p : LkP w) (jP τP bP jB τB bB jC τC bC : ℕ) (O : Oracle w) :
    (Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) × (Word w → Fin (2 ^ jB) × Fin (2 ^ jB)) ×
      (Word w → Fin (2 ^ jC) × Fin (2 ^ jC)) × (Word w → Fin p.B) :=
  (hshT jP τP bP O, hshT jB τB bB O, hshT jC τC bC O, ukey p O)
noncomputable def pt {n jP jB jC B : ℕ} (J : Fin n → Elem w) (bin : Fin n → Fin B)
    (t : (Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) × (Word w → Fin (2 ^ jB) × Fin (2 ^ jB)) ×
      (Word w → Fin (2 ^ jC) × Fin (2 ^ jC)) × (Word w → Fin B)) :
    (Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) × (Word w → Fin (2 ^ jB) × Fin (2 ^ jB)) ×
      (Word w → Fin (2 ^ jC) × Fin (2 ^ jC)) × (Word w → Fin B) :=
  (t.1, t.2.1, t.2.2.1, patchB J bin t.2.2.2)
section orun
variable (g : BG w) (p : LkP w) (hpB : p.B = g.q.B) (hpd : p.dom = g.q.dom) (hpt : p.tau = g.q.tau)
  (J : Fin g.q.n → Elem w) {K : ℕ} (hBK : K * g.q.B = 2 ^ w)
noncomputable def binC (a : Lat g K) (c : Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) (i : Fin g.q.n) :
    Fin p.B :=
  Fin.cast hpB.symm (bOf g (βfun g a.1) (βfun_lt g a.1) a.2.1 (c i))
include hpd hpt in
theorem ukey_orun (hw : 1 ≤ w) (hnw : g.q.n < 2 ^ w) (hdom : wd w g.q.dom ≠ wd w g.q.domD)
    (hJ : DistinctKeys J) (a : Lat g K) (O : Oracle w) (c : Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) :
    ukey p (OcD g J hBK a O c) = patchB J (binC g p hpB a c) (ukey p O) := by
  funext k
  by_cases h : ∃ i, ∃ v, J i = some (k, v)
  · obtain ⟨i, v, hv⟩ := h
    rw [patchB_in J hJ _ _ i k v hv]
    apply Fin.ext
    rw [ukey_in g p hpB hpd hpt J hBK hw hnw hdom hJ a O c i k v hv]
    rfl
  · rw [patchB_out J _ _ k (fun i v hv => h ⟨i, v, hv⟩)]
    exact ukey_out g p hpd J hBK hdom a O c k (fun i v hv => h ⟨i, v, hv⟩)
include hpd hpt in
theorem h4_orun (hw : 1 ≤ w) (hnw : g.q.n < 2 ^ w) (hdom : wd w g.q.dom ≠ wd w g.q.domD)
    (hJ : DistinctKeys J) {jP τP bP jB τB bB jC τC bC : ℕ}
    (hqP : ∀ q, qR g.q.qA J q ∉ tagS τP bP) (hqB : ∀ q, qR g.q.qA J q ∉ tagS τB bB)
    (hqC : ∀ q, qR g.q.qA J q ∉ tagS τC bC)
    (a : Lat g K) (O : Oracle w) (c : Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) :
    h4 p jP τP bP jB τB bB jC τC bC (OcD g J hBK a O c) =
      pt J (binC g p hpB a c) (h4 p jP τP bP jB τB bB jC τC bC O) := by
  unfold h4 pt
  rw [ocD_hshT g J hBK a O c jP τP bP hqP, ocD_hshT g J hBK a O c jB τB bB hqB,
    ocD_hshT g J hBK a O c jC τC bC hqC, ukey_orun g p hpB hpd hpt J hBK hw hnw hdom hJ a O c]
theorem binC_inl (a : Lat g K) (c : Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) (i : Fin g.q.n)
    (j : Fin g.q.B) (hc : c i = Sum.inl j) : (binC g p hpB a c i).val = j.val := by
  unfold binC
  rw [Fin.val_cast, hc]
  rfl
end orun
noncomputable def law4 (jP jB jC B : ℕ) [NeZero B] :
    PMF ((Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) × (Word w → Fin (2 ^ jB) × Fin (2 ^ jB)) ×
      (Word w → Fin (2 ^ jC) × Fin (2 ^ jC)) × (Word w → Fin B)) :=
  (PMF.uniformOfFintype (Word w → Fin (2 ^ jP) × Fin (2 ^ jP))).bind fun x =>
    (PMF.uniformOfFintype (Word w → Fin (2 ^ jB) × Fin (2 ^ jB))).bind fun y =>
      (PMF.uniformOfFintype (Word w → Fin (2 ^ jC) × Fin (2 ^ jC))).bind fun z =>
        (PMF.uniformOfFintype (Word w → Fin B)).map fun u => (x, y, z, u)
theorem h4_law (hw : 1 ≤ w) (p : LkP w) [NeZero p.B] {K : ℕ} [NeZero K] (hBK : K * p.B = 2 ^ w)
    {jP τP bP jB τB bB jC τC bC : ℕ}
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w)
    (hPB : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τB bB)
    (hPC : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τC bC)
    (hBC : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hPU : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ udS (w := w) p.dom p.tau)
    (hBU : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ udS (w := w) p.dom p.tau)
    (hCU : ∀ x, x ∈ tagS (w := w) τC bC → x ∉ udS (w := w) p.dom p.tau) :
    (PMF.uniformOfFintype (Oracle w)).map (h4 p jP τP bP jB τB bB jC τC bC) =
      law4 jP jB jC p.B :=
  hash4u_law hw p hBK hjP hbP hjB hbB hjC hbC hPB hPC hBC hPU hBU hCU
noncomputable def lift4 {T γ : Type*} (h : Oracle w → T) (f : Oracle w → γ) (t : T) : γ := by
  classical
  exact if hx : ∃ O, h O = t then f (Classical.choose hx) else f (fun _ => Word.zero w)
theorem lift4_eq {T γ : Type*} (h : Oracle w → T) (f : Oracle w → γ)
    (hf : ∀ O O', h O = h O' → f O = f O') (O : Oracle w) : lift4 h f (h O) = f O := by
  classical
  have hx : ∃ O', h O' = h O := ⟨O, rfl⟩
  unfold lift4
  rw [dif_pos hx]
  exact hf _ _ (Classical.choose_spec hx)
section avg
variable (g : BG w) (p : LkP w) (hpB : p.B = g.q.B) (hpd : p.dom = g.q.dom) (hpt : p.tau = g.q.tau)
  (J : Fin g.q.n → Elem w) {K : ℕ} [NeZero K] (hBK : K * g.q.B = 2 ^ w)
  (hw : 1 ≤ w) (hnw : g.q.n < 2 ^ w) (hdom : wd w g.q.dom ≠ wd w g.q.domD) (hJ : DistinctKeys J)
  {jP τP bP jB τB bB jC τC bC : ℕ}
  (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w)
  (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w)
  (hPB : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τB bB)
  (hPC : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τC bC)
  (hBC : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
  (hPU : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ udS (w := w) p.dom p.tau)
  (hBU : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ udS (w := w) p.dom p.tau)
  (hCU : ∀ x, x ∈ tagS (w := w) τC bC → x ∉ udS (w := w) p.dom p.tau)
  (hqP : ∀ q, qR g.q.qA J q ∉ tagS τP bP) (hqB : ∀ q, qR g.q.qA J q ∉ tagS τB bB)
  (hqC : ∀ q, qR g.q.qA J q ∉ tagS τC bC)
include hpB hBK in
theorem hBKp : K * p.B = 2 ^ w := by rw [hpB]; exact hBK
include hpB hpd hpt hw hnw hdom hJ hjP hbP hjB hbB hjC hbC hPB hPC hBC hPU hBU hCU hqP hqB hqC in
theorem avg_orun {γ : Type} [iB : NeZero p.B] (F : Oracle w → PMF γ)
    (hF : ∀ O O', h4 p jP τP bP jB τB bB jC τC bC O = h4 p jP τP bP jB τB bB jC τC bC O' → F O = F O')
    (a : Lat g K) (c : Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) :
    (PMF.uniformOfFintype (Oracle w)).bind (fun O => F (OcD g J hBK a O c)) =
      (law4 jP jB jC p.B).bind fun t =>
        lift4 (h4 p jP τP bP jB τB bB jC τC bC) F (pt J (binC g p hpB a c) t) := by
  have e : ∀ O, F (OcD g J hBK a O c) =
      lift4 (h4 p jP τP bP jB τB bB jC τC bC) F (pt J (binC g p hpB a c) (h4 p jP τP bP jB τB bB jC τC bC O)) :=
    fun O => by
      rw [← h4_orun g p hpB hpd hpt J hBK hw hnw hdom hJ hqP hqB hqC a O c, lift4_eq _ F hF]
  simp only [e]
  rw [← h4_law hw p (hBKp g p hpB hBK) hjP hbP hjB hbB hjC hbC hPB hPC hBC hPU hBU hCU, PMF.bind_map]
  rfl
end avg
end CombX.C6Orun
end
section
set_option autoImplicit false
namespace CombX.C6Data
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.FictBins CombX.Roles CombX.PreSub CombX.PileIn CombX.SubIn CombX.PileLat CombX.CombSIn CombX.HybPost CombX.Look CombX.SpecPi CombX.Compact CombX.RoleMem CombX.BinsLat CombX.C6Count CombX.C6Ans
open OblivCircuit (Rec)
variable {w : ℕ}
section gen
variable {n : ℕ} (I : Fin n → Elem w)
theorem src_dropS {m : ℕ} (St : Finset (Fin m)) (X : Fin m → Elem w) (h : Src I X) :
    Src I (OblivHTSpec.dropS St X) := by
  intro j k v hj
  have hne : OblivHTSpec.dropS St X j ≠ none := by rw [hj]; exact Option.some_ne_none _
  rw [dropS_eq (dropS_ne hne).1] at hj
  exact h j k v hj
theorem src_placeArr {m m' : ℕ} (X : Fin m → Elem w) (A : Fin m' → Option (Fin m)) (h : Src I X) :
    Src I (placeArr X A) := by
  intro j k v hj
  unfold placeArr at hj
  rcases e : A j with _ | i
  · rw [e] at hj; exact absurd hj (by simp)
  · rw [e] at hj; exact h i k v hj
theorem placeArr_some {m m' : ℕ} (X : Fin m → Elem w) (A : Fin m' → Option (Fin m)) (j : Fin m')
    (kv : Word w × Word w) (hj : placeArr X A j = some kv) : ∃ i, A j = some i ∧ X i = some kv := by
  unfold placeArr at hj
  rcases e : A j with _ | i
  · rw [e] at hj; exact absurd hj (by simp)
  · rw [e] at hj; exact ⟨i, rfl, hj⟩
end gen
theorem dist_dropS {n : ℕ} (St : Finset (Fin n)) (X : Fin n → Elem w) (h : DistinctKeys X) :
    DistinctKeys (OblivHTSpec.dropS St X) := by
  intro i j k v v' hi hj
  unfold OblivHTSpec.dropS at hi hj
  split_ifs at hi hj
  exact h i j k v v' hi hj
section spec
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
  {jP : ℕ} (StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK)))
  {jB m L : ℕ} {Λ : Type} [iN : Nonempty Λ]
  (lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ))
  (stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ))
  {jC : ℕ} (StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m)))
  (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (cs : List (BCo Λ m))
theorem pIn_some (q : Fin (g.q.n - g.q.nK)) (kv : Word w × Word w)
    (h : pIn g β J t π q = some kv) :
    J (π (posP g β J t π q)) = some kv ∧
      ∃ r, RoJ g β hβ π t (π (posP g β J t π q)) = Sum.inr r := by
  have e : pIn g β J t π q = ovE g.q.μ (Lf t) β (J ∘ ⇑π) (posP g β J t π q) := rfl
  rw [e] at h
  have hk : ¬ kp g.q.μ (Lf t) β (posP g β J t π q) := by
    intro hk; unfold ovE at h; rw [if_pos hk] at h; exact absurd h (by simp)
  refine ⟨?_, ?_⟩
  · unfold ovE at h; rw [if_neg hk] at h; exact h
  · simp only [RoJ, Function.comp_apply, Equiv.symm_apply_apply]
    unfold rho
    rw [dif_neg hk]
    exact ⟨_, rfl⟩
theorem Xb_some (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (u : Fin g.q.B) (s : Fin g.q.μ)
    (kv : Word w × Word w) (h : Xb g J Ro u s = some kv) :
    ∃ i, Ro i = Sum.inl (u, s) ∧ J i = some kv := by
  unfold Xb at h
  rcases e : rinv Ro (Sum.inl (u, s)) with _ | i
  · rw [e] at h; exact absurd h (by simp)
  · rw [e] at h
    exact ⟨i, rinv_spec Ro _ i e, h⟩
theorem ICof_some (P : Fin (g.q.B * m)) (kv : Word w × Word w)
    (h : ICof g β hβ J t stp (HB := HB) O π cs P = some kv) :
    ∃ i s, RoJ g β hβ π t i = Sum.inl (jOf g P, s) ∧ J i = some kv := by
  have e : ICof g β hβ J t stp (HB := HB) O π cs P =
      stS g J (RoJ g β hβ π t) (stp := stp) (HB O) (cLof cs (jOf g P)).1 (cLof cs (jOf g P)).2
        (jOf g P) (pOf g P) := rfl
  rw [e] at h
  unfold stS at h
  obtain ⟨s, -, hs⟩ := placeArr_some _ _ _ kv h
  obtain ⟨i, hi, hJ⟩ := Xb_some g J _ _ s kv hs
  exact ⟨i, s, hi, hJ⟩
theorem pIn_J (q : Fin (g.q.n - g.q.nK)) (kv : Word w × Word w)
    (h : pIn g β J t π q = some kv) : J (π (posP g β J t π q)) = some kv := by
  have e : pIn g β J t π q = ovE g.q.μ (Lf t) β (J ∘ ⇑π) (posP g β J t π q) := rfl
  rw [e] at h
  unfold ovE at h
  split_ifs at h
  exact h
theorem src_pIn : Src J (pIn g β J t π) := fun q k v h =>
  ⟨_, pIn_J g β J t π q (k, v) h⟩
theorem src_Xb (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (u : Fin g.q.B) : Src J (Xb g J Ro u) :=
  fun s k v h => by
    obtain ⟨i, -, hi⟩ := Xb_some g J Ro u s (k, v) h
    exact ⟨i, hi⟩
theorem src_ICof : Src J (ICof g β hβ J t stp (HB := HB) O π cs) := fun P k v h => by
  obtain ⟨i, -, -, hi⟩ := ICof_some g β hβ J t stp O π cs P (k, v) h
  exact ⟨i, hi⟩
theorem src_XPof : Src J (XPof g β J t StP (HP := HP) O π) :=
  src_dropS J _ _ (src_pIn g β J t π)
theorem src_XBof (u : Fin g.q.B) : Src J (XBof g β hβ J t stp (HB := HB) O π cs u) :=
  src_dropS J _ _ (src_Xb g J _ u)
theorem src_XCof : Src J (XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs) :=
  src_dropS J _ _ (src_ICof g β hβ J t stp O π cs)
theorem src_S1 {m₁ : ℕ} (A1 : Fin m₁ → Option (Fin (g.q.n - g.q.nK))) :
    Src J (placeArr (pIn g β J t π) A1) :=
  src_placeArr J _ A1 (src_pIn g β J t π)
theorem src_S2 {m₂ : ℕ} (A2 : Fin m₂ → Option (Fin (g.q.B * m))) :
    Src J (placeArr (ICof g β hβ J t stp (HB := HB) O π cs) A2) :=
  src_placeArr J _ A2 (src_ICof g β hβ J t stp O π cs)
theorem dist_XPof (hJ : DistinctKeys J) : DistinctKeys (XPof g β J t StP (HP := HP) O π) :=
  dist_dropS _ _ (pIn_distinct g β J t π hJ)
theorem dist_XBof (hJ : DistinctKeys J) (u : Fin g.q.B) :
    DistinctKeys (XBof g β hβ J t stp (HB := HB) O π cs u) :=
  dist_dropS _ _ (CombX.BadG.Xb_distinct g J hJ _ u)
theorem dist_XCof (hJ : DistinctKeys J)
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p') :
    DistinctKeys (XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs) :=
  dist_dropS _ _ (combI_distinct g J hJ (RoJ g β hβ π t)
    (fun j => stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J (RoJ g β hβ π t) j))
      (cLof cs j).1 ∘ ⇑(cLof cs j).2)
    (fun j _ _ i h1 h2 => (cLof cs j).2.injective (hstp _ _ _ _ i h1 h2)))
theorem pk_src {m₁ : ℕ} (A1 : Fin m₁ → Option (Fin (g.q.n - g.q.nK))) (k : Word w)
    (h : (∃ i v, XPof g β J t StP (HP := HP) O π i = some (k, v)) ∨
      (findKey (placeArr (pIn g β J t π) A1) k).isSome = true) :
    ∃ q v, pIn g β J t π q = some (k, v) := by
  rcases h with ⟨i, v, hi⟩ | h
  · have hne : XPof g β J t StP (HP := HP) O π i ≠ none := by rw [hi]; exact Option.some_ne_none _
    have e := dropS_eq (St := StP (OblivHTSpec.hvec (OblivHTSpec.hsh jP (HP O)) (pIn g β J t π)))
      (I := pIn g β J t π) (dropS_ne hne).1
    exact ⟨i, v, e ▸ hi⟩
  · by_cases hk : HasK (placeArr (pIn g β J t π) A1) k
    · obtain ⟨j, v, hj⟩ := hk
      obtain ⟨q, -, hq⟩ := placeArr_some _ _ _ _ hj
      exact ⟨q, v, hq⟩
    · rw [findKey_of_not _ k hk] at h; exact absurd h (by simp)
theorem pIn_notXb (hJ : DistinctKeys J) (q : Fin (g.q.n - g.q.nK)) (k v : Word w)
    (hq : pIn g β J t π q = some (k, v)) (u : Fin g.q.B) (s : Fin g.q.μ) (v' : Word w) :
    Xb g J (RoJ g β hβ π t) u s ≠ some (k, v') := by
  intro hb
  obtain ⟨h1, r, hr⟩ := pIn_some g β hβ J t π q (k, v) hq
  obtain ⟨i, hi, hJi⟩ := Xb_some g J _ u s (k, v') hb
  have := hJ _ _ k v v' h1 hJi
  rw [this, hi] at hr
  exact absurd hr (by simp)
theorem pk_notB (hJ : DistinctKeys J) {m₁ : ℕ} (A1 : Fin m₁ → Option (Fin (g.q.n - g.q.nK)))
    (k : Word w)
    (h : (∃ i v, XPof g β J t StP (HP := HP) O π i = some (k, v)) ∨
      (findKey (placeArr (pIn g β J t π) A1) k).isSome = true)
    (u : Fin g.q.B) (s : Fin g.q.μ) (v' : Word w) :
    XBof g β hβ J t stp (HB := HB) O π cs u s ≠ some (k, v') := by
  intro hb
  obtain ⟨q, v, hq⟩ := pk_src g β J t StP O π A1 k h
  have hne : XBof g β hβ J t stp (HB := HB) O π cs u s ≠ none := by
    rw [hb]; exact Option.some_ne_none _
  unfold XBof at hb
  rw [dropS_eq (dropS_ne hne).1] at hb
  exact pIn_notXb g β hβ J t π hJ q k v hq u s v' hb
theorem pk_notC (hJ : DistinctKeys J) {m₁ : ℕ} (A1 : Fin m₁ → Option (Fin (g.q.n - g.q.nK)))
    (k : Word w)
    (h : (∃ i v, XPof g β J t StP (HP := HP) O π i = some (k, v)) ∨
      (findKey (placeArr (pIn g β J t π) A1) k).isSome = true)
    (P : Fin (g.q.B * m)) (v' : Word w) :
    XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs P ≠ some (k, v') := by
  intro hb
  obtain ⟨q, v, hq⟩ := pk_src g β J t StP O π A1 k h
  have hne : XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs P ≠ none := by
    rw [hb]; exact Option.some_ne_none _
  unfold XCof at hb
  rw [dropS_eq (dropS_ne hne).1] at hb
  obtain ⟨i, s, hi, hJi⟩ := ICof_some g β hβ J t stp O π cs P (k, v') hb
  obtain ⟨h1, r, hr⟩ := pIn_some g β hβ J t π q (k, v) hq
  have := hJ _ _ k v v' h1 hJi
  rw [this, hi] at hr
  exact absurd hr (by simp)
theorem bin_role {B' : ℕ} (uk : Word w → Fin B')
    (hU : ∀ i k v, J i = some (k, v) → ∀ u s, RoJ g β hβ π t i = Sum.inl (u, s) →
      (uk k).val = u.val)
    (u : Fin g.q.B) (s : Fin g.q.μ) (k v : Word w)
    (h : XBof g β hβ J t stp (HB := HB) O π cs u s = some (k, v)) : (uk k).val = u.val := by
  have hne : XBof g β hβ J t stp (HB := HB) O π cs u s ≠ none := by
    rw [h]; exact Option.some_ne_none _
  unfold XBof at h
  rw [dropS_eq (dropS_ne hne).1] at h
  obtain ⟨i, hi, hJi⟩ := Xb_some g J _ u s (k, v) h
  exact hU i k v hJi u s hi
include hβ in
theorem posP_surj (hw : 1 ≤ w) (hnw : g.q.n < 2 ^ w) (ht : t.length = g.q.B)
    (hs : t.sum = g.q.nK)
    (hG : ∀ j < g.q.B, Lf t j ≤ CombX.RouteA.cntL β g.q.n j ∧ Lf t j ≤ g.q.μ)
    (p0 : Fin g.q.n) (hp0 : (ovE g.q.μ (Lf t) β (J ∘ ⇑π) p0).isSome = true) :
    ∃ q, posP g β J t π q = p0 := by
  classical
  set x : Fin g.q.n → Rec w 3 := fun p => encElem (ovE g.q.μ (Lf t) β (J ∘ ⇑π) p) with hx
  have htc := (tc_out g.q.n hnw x (Classical.arbitrary _)).2
  have hmk : ∀ p, mkC (OptCompact.header (by norm_num) (x p)) =
      (ovE g.q.μ (Lf t) β (J ∘ ⇑π) p).isSome := fun p => mkC_enc hw _
  have hov : ovr g.q.μ (Lf t) β g.q.n = g.q.n - g.q.nK := by
    have h1 := ovr_total (μ := g.q.μ) (n := g.q.n) (B := g.q.B) (Lf t) β (fun p _ => hβ p) hG
    have h2 := sum_Lf t
    rw [ht, hs] at h2
    omega
  have hcnt : (Finset.univ.filter fun p =>
      mkC (OptCompact.header (by norm_num) (x p)) = true).card ≤ g.q.n - g.q.nK := by
    simp only [hmk]
    rw [← hov]
    calc _ ≤ (Finset.univ.filter fun p : Fin g.q.n => ¬ kp g.q.μ (Lf t) β p).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          intro hk; unfold ovE at hp; rw [if_pos hk] at hp; simp at hp
      _ = ovr g.q.μ (Lf t) β g.q.n := by
          unfold ovr cntP
          rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
          congr 1
          ext y
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, Finset.mem_range]
          constructor
          · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
          · rintro ⟨hy, hk⟩; exact ⟨⟨y, hy⟩, hk, rfl⟩
  set σ := σTC w g.q.n (mks x) with hσ
  have hlt : (σ.symm p0).val < g.q.n - g.q.nK := by
    by_contra hge
    have := tc_tail _ x (x ∘ ⇑σ) htc (g.q.n - g.q.nK) hcnt (σ.symm p0) (by omega)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    rw [hmk, hp0] at this
    exact absurd this (by simp)
  refine ⟨⟨(σ.symm p0).val, hlt⟩, ?_⟩
  show σ ⟨(σ.symm p0).val, _⟩ = p0
  simp
include hβ in
theorem pile_cov (hw : 1 ≤ w) (hnw : g.q.n < 2 ^ w) (ht : t.length = g.q.B)
    (hs : t.sum = g.q.nK)
    (hG : ∀ j < g.q.B, Lf t j ≤ CombX.RouteA.cntL β g.q.n j ∧ Lf t j ≤ g.q.μ)
    {m₁ : ℕ} (A1 : Fin m₁ → Option (Fin (g.q.n - g.q.nK)))
    (hA1 : ∀ q ∈ StP (OblivHTSpec.hvec (OblivHTSpec.hsh jP (HP O)) (pIn g β J t π)),
      ∃ j, A1 j = some q)
    (i : Fin g.q.n) (k v : Word w) (hi : J i = some (k, v)) (hk : ¬ kp g.q.μ (Lf t) β (π.symm i)) :
    HasK (XPof g β J t StP (HP := HP) O π) k ∨ HasK (placeArr (pIn g β J t π) A1) k := by
  classical
  have hov : ovE g.q.μ (Lf t) β (J ∘ ⇑π) (π.symm i) = some (k, v) := by
    unfold ovE; rw [if_neg hk]; simpa using hi
  obtain ⟨q, hq⟩ := posP_surj g β hβ J t π hw hnw ht hs hG (π.symm i) (by rw [hov]; rfl)
  have hpI : pIn g β J t π q = some (k, v) := by
    show ovE g.q.μ (Lf t) β (J ∘ ⇑π) (posP g β J t π q) = _
    rw [hq]; exact hov
  by_cases hqS : q ∈ StP (OblivHTSpec.hvec (OblivHTSpec.hsh jP (HP O)) (pIn g β J t π))
  · obtain ⟨j, hj⟩ := hA1 q hqS
    right
    exact ⟨j, v, by unfold placeArr; rw [hj]; exact hpI⟩
  · left
    exact ⟨q, v, by unfold XPof; rw [dropS_eq hqS]; exact hpI⟩
theorem cov_spec (hw : 1 ≤ w) (hnw : g.q.n < 2 ^ w) (ht : t.length = g.q.B)
    (hs : t.sum = g.q.nK)
    (hG : ∀ j < g.q.B, Lf t j ≤ CombX.RouteA.cntL β g.q.n j ∧ Lf t j ≤ g.q.μ)
    {m₁ m₂ : ℕ} (A1 : Fin m₁ → Option (Fin (g.q.n - g.q.nK))) (A2 : Fin m₂ → Option (Fin (g.q.B * m)))
    (hA1 : ∀ q ∈ StP (OblivHTSpec.hvec (OblivHTSpec.hsh jP (HP O)) (pIn g β J t π)),
      ∃ j, A1 j = some q)
    (hA2 : ∀ P ∈ StCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs, ∃ j, A2 j = some P)
    (uk : Word w → Fin g.q.B)
    (hU : ∀ i k v, J i = some (k, v) → ∀ u s, RoJ g β hβ π t i = Sum.inl (u, s) →
      (uk k).val = u.val)
    (i : Fin g.q.n) (k v : Word w) (hi : J i = some (k, v)) :
    HasK (XPof g β J t StP (HP := HP) O π) k ∨ HasK (placeArr (pIn g β J t π) A1) k ∨
      HasK (XBof g β hβ J t stp (HB := HB) O π cs (uk k)) k ∨
      HasK (XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs) k ∨
      HasK (placeArr (ICof g β hβ J t stp (HB := HB) O π cs) A2) k := by
  classical
  by_cases hk : kp g.q.μ (Lf t) β (π.symm i)
  · set u : Fin g.q.B := ⟨β (π.symm i), hβ _⟩ with hu
    set s : Fin g.q.μ := ⟨rk β (π.symm i), hk.2⟩ with hsd
    have hr : RoJ g β hβ π t i = Sum.inl (u, s) := by
      simp only [RoJ, Function.comp_apply]
      unfold rho; rw [dif_pos hk]
    have hinj : Function.Injective (RoJ g β hβ π t) :=
      (rho_inj (μ := g.q.μ) (Lf t) β (fun p _ => hβ p)).comp π.symm.injective
    have hXb : Xb g J (RoJ g β hβ π t) u s = some (k, v) := by
      unfold Xb; rw [← hr, rinv_some _ hinj i]; exact hi
    by_cases hpl : s ∈ OblivHTSpec.placedSet
        (stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J (RoJ g β hβ π t) u))
          (cLof cs u).1)
    · obtain ⟨p', hp'⟩ : ∃ p', stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O))
          (Xb g J (RoJ g β hβ π t) u)) (cLof cs u).1 p' = some s := by
        unfold OblivHTSpec.placedSet at hpl
        exact (Finset.mem_filter.mp hpl).2
      set pp := (cLof cs u).2.symm p' with hpp
      have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) pp.2
      have hPlt : m * u.val + pp.val < g.q.B * m := by
        have := u.2; have := pp.2
        nlinarith
      set P : Fin (g.q.B * m) := ⟨m * u.val + pp.val, hPlt⟩ with hP
      have hjP : jOf g P = u := by
        apply Fin.ext
        simp only [jOf, hP]
        rw [Nat.mul_add_div hm, Nat.div_eq_of_lt pp.2, Nat.add_zero]
      have hpP : pOf g P = pp := by
        apply Fin.ext
        simp only [pOf, hP]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt pp.2]
      have hIC : ICof g β hβ J t stp (HB := HB) O π cs P = some (k, v) := by
        show stS g J (RoJ g β hβ π t) (stp := stp) (HB O) (cLof cs (jOf g P)).1
          (cLof cs (jOf g P)).2 (jOf g P) (pOf g P) = _
        rw [hjP, hpP]
        unfold stS placeArr
        simp only [Function.comp_apply, hpp, Equiv.apply_symm_apply, hp']
        exact hXb
      by_cases hPS : P ∈ StCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs
      · obtain ⟨j, hj⟩ := hA2 P hPS
        right; right; right; right
        exact ⟨j, v, by unfold placeArr; rw [hj]; exact hIC⟩
      · right; right; right; left
        exact ⟨P, v, by unfold XCof; rw [dropS_eq hPS]; exact hIC⟩
    · right; right; left
      have e : uk k = u := Fin.ext (hU i k v hi u s hr)
      rw [e]
      exact ⟨s, v, by unfold XBof; rw [dropS_eq hpl]; exact hXb⟩
  · have hov : ovE g.q.μ (Lf t) β (J ∘ ⇑π) (π.symm i) = some (k, v) := by
      unfold ovE; rw [if_neg hk]; simpa using hi
    obtain ⟨q, hq⟩ := posP_surj g β hβ J t π hw hnw ht hs hG (π.symm i) (by rw [hov]; rfl)
    have hpI : pIn g β J t π q = some (k, v) := by
      show ovE g.q.μ (Lf t) β (J ∘ ⇑π) (posP g β J t π q) = _
      rw [hq]; exact hov
    by_cases hqS : q ∈ StP (OblivHTSpec.hvec (OblivHTSpec.hsh jP (HP O)) (pIn g β J t π))
    · obtain ⟨j, hj⟩ := hA1 q hqS
      right; left
      exact ⟨j, v, by unfold placeArr; rw [hj]; exact hpI⟩
    · left
      exact ⟨q, v, by unfold XPof; rw [dropS_eq hqS]; exact hpI⟩
end spec
theorem idealL_cover {n m : ℕ} (St : Finset (Fin n)) (hm : St.card ≤ m)
    (A : Fin m → Option (Fin n)) (hA : A ∈ (OblivRAMLib2.SecXComb.idealL m St).support) :
    ∀ i ∈ St, ∃ j, A j = some i := by
  unfold OblivRAMLib2.SecXComb.idealL at hA
  rw [PMF.support_map] at hA
  obtain ⟨σ, -, rfl⟩ := hA
  exact (OblivRAMLib2.SecXComb.injP_comp St _ (OblivRAMLib2.SecXComb.injP_canon St hm) σ).2.2
theorem clip_cover {n m : ℕ} {β : Type} (St : (Fin n → Option β) → Finset (Fin n))
    (hv : Fin n → Option β) (A : Fin m → Option (Fin n))
    (hA : A ∈ (OblivRAMLib2.SecXComb.idealL m (CombX.C6Clip.clipF m St hv)).support) :
    ∀ i ∈ CombX.C6Clip.clipF m St hv, ∃ j, A j = some i :=
  idealL_cover _ (CombX.C6Clip.clipF_ok m St hv).1 A hA
section assembly
open CombX.Outer140 CombX.CoarseGe CombX.C6Orun CombX.C6LkInst CombX.C6Lazy OblivRAMLib2.SecXCond CombX.RealCloseQ
open Classical in
noncomputable def rbin {n B μ B' : ℕ} (J : Fin n → Elem w) (Ro : Fin n → Role n B μ)
    (hB : B = B') (uk : Word w → Fin B') (k : Word w) : Fin B' :=
  if h : ∃ i v, J i = some (k, v) then
    (match Ro (Classical.choose h) with
      | Sum.inl (u, _) => Fin.cast hB u
      | Sum.inr _ => uk k)
  else uk k
end assembly
end CombX.C6Data
end
section
set_option autoImplicit false
namespace CombX.C6Rw
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.JunkB CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost CombX.C6Mass CombX.C6Orun CombX.C6LkInst CombX.C6Lazy OblivRAMLib2.SecXCond CombX.SpecS CombX.C6Clip CombX.C6Data CombX.C6Ans CombX.C6Count
open OblivCircuit (Rec readRecs Circuit)
open OblivCircuit (uprob)
open scoped ENNReal
variable {w : ℕ}
theorem bind_congr_on {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext z
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.mem_support_iff p a).not, not_not] at ha
    simp [ha]
noncomputable def sig0 (g : BG w) (p : LkP w) (hpB : p.B = g.q.B) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B)
    (J : Fin g.q.n → Elem w) (t : List ℕ) {HP HB HC : Oracle w → Oracle w} {jP : ℕ}
    (StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK)))
    {jB m : ℕ} {Λ : Type} [iN : Nonempty Λ]
    (stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ))
    {jC : ℕ} (StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m)))
    (O' : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (cs : List (BCo Λ m)) :
    StH (w := w) p (g.q.n - g.q.nK) g.q.μ (g.q.B * m) :=
  (XPof g β J t StP (HP := HP) O' π,
    fun u => XBof g β hβ J t stp (HB := HB) O' π cs (Fin.cast hpB u),
    XCof g β hβ J t stp StC (HB := HB) (HC := HC) O' π cs)
section genO
theorem ukey_roleG (g : BG w) (p : LkP w) (hpB : p.B = g.q.B) (J : Fin g.q.n → Elem w)
    {K : ℕ} (hJ : DistinctKeys J) (a : Lat g K) (π : Equiv.Perm (Fin g.q.n)) (O' : Oracle w)
    (uk : Word w → Fin p.B)
    (hU : ukey p O' = patchB J (binC g p hpB a (cvec g (βfun g a.1) (βfun_lt g a.1) a.2.1 π)) uk) :
    ∀ i k v, J i = some (k, v) → ∀ u s,
      RoJ g (βfun g a.1) (βfun_lt g a.1) π a.2.1 i = Sum.inl (u, s) →
      (ukey p O' k).val = u.val := by
  intro i k v hi u s hr
  rw [hU, patchB_in J hJ _ _ i k v hi]
  refine binC_inl g p hpB a _ i u ?_
  show CombX.Coarse.coarse (RoJ g (βfun g a.1) (βfun_lt g a.1) π a.2.1 i) = Sum.inl u
  rw [hr]; rfl
open Classical in
theorem lk_specG (g : BG w) [iB : NeZero g.q.B] (p : LkP w) (hpB : p.B = g.q.B)
    (adv : OblivHT.Adversary w g.q.n) (hJ : DistinctKeys adv.input)
    (hval : ∀ h k, adv.next h = some k → some k ∉ queried adv h)
    {K : ℕ} (hw : 16 ≤ w) (hnw : g.q.n < 2 ^ w)
    (a : Lat g K) (hGd : GdL g a) (O' : Oracle w) (π : Equiv.Perm (Fin g.q.n))
    (uk : Word w → Fin p.B)
    (hU : ukey p O' = patchB adv.input
      (binC g p hpB a (cvec g (βfun g a.1) (βfun_lt g a.1) a.2.1 π)) uk)
    {HP HB HC : Oracle w → Oracle w}
    {jP : ℕ} (StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK)))
    {jB m : ℕ} {Λ : Type} [iN : Nonempty Λ]
    (stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ))
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
    {jC : ℕ} (StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m)))
    (cs : List (BCo Λ m))
    {m₁ m₂ : ℕ} (A1 : Fin m₁ → Option (Fin (g.q.n - g.q.nK))) (A2 : Fin m₂ → Option (Fin (g.q.B * m)))
    (hA1 : ∀ q ∈ StP (OblivHTSpec.hvec (OblivHTSpec.hsh jP (HP O'))
        (pIn g (βfun g a.1) adv.input a.2.1 π)), ∃ j, A1 j = some q)
    (hA2 : ∀ P ∈ StCof g (βfun g a.1) (βfun_lt g a.1) adv.input a.2.1 stp StC (HB := HB) (HC := HC)
        O' π cs, ∃ j, A2 j = some P)
    {jP' jB' jC' : ℕ}
    (HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')) (HBf : Oracle w → Word w → SmallX.Bins jB')
    (HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC'))
    (LTP : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace) (LTB : SmallX.Bins jB' → Trace)
    (LTC : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace) (T : ℕ) :
    let σ0 := sig0 g p hpB (βfun g a.1) (βfun_lt g a.1) adv.input a.2.1 (HP := HP) (HB := HB)
      (HC := HC) StP stp StC O' π cs
    let S₁ := placeArr (pIn g (βfun g a.1) adv.input a.2.1 π) A1
    let S₂ := placeArr (ICof g (βfun g a.1) (βfun_lt g a.1) adv.input a.2.1 stp (HB := HB) O' π cs) A2
    (lkSpec (κH p O' HPf HBf HCf S₁ S₂ adv) (τH p LTP LTB LTC) (αH p S₁ S₂ adv) (υH p S₁ S₂ adv) T
        σ0 []).map (fun x => (x.1, x.2.1)) =
      ((PMF.uniformOfFintype (Word w → YH p jB' jC')).bind fun ψ =>
        realP adv.next (nxA (AH adv (fun k => idealAnswer adv.input (some k)))
          (LTH p LTP LTB LTC))
          (mixO (PkH p S₁ σ0) (mgH p O' HPf) (Φ0H p O' HPf HBf HCf) ψ) T []).map
        (fun h => (sFH p adv σ0 h, h)) := by
  intro σ0 S₁ S₂
  have hw1 : 1 ≤ w := by omega
  have ht := gdL_len g a hGd
  have hs := gdL_sum g a hGd
  have hU' := ukey_roleG g p hpB adv.input hJ a π O' uk hU
  refine lk_realP (S₁ := S₁) (S₂ := S₂) (σ0 := σ0) p O' HPf HBf HCf LTP LTB LTC adv hw
    (dist_XPof g _ adv.input a.2.1 StP O' π hJ)
    (fun u => dist_XBof g _ _ adv.input a.2.1 stp O' π cs hJ _)
    (dist_XCof g _ _ adv.input a.2.1 stp StC O' π cs hJ hstp) hval
    (fun k hk u i v => pk_notB g _ _ adv.input a.2.1 StP stp O' π cs hJ A1 k hk _ i v)
    (fun k hk i v => pk_notC g _ _ adv.input a.2.1 StP stp StC O' π cs hJ A1 k hk i v)
    (fun u i k v h => Fin.ext ((bin_role g _ _ adv.input a.2.1 stp O' π cs (ukey p O') hU'
      (Fin.cast hpB u) i k v h).trans (by simp)))
    (fun k => idealAnswer adv.input (some k))
    (fun k => hAns_of p O' σ0 S₁ S₂ adv.input hJ
      (src_XPof g _ adv.input a.2.1 StP O' π)
      (src_S1 g _ adv.input a.2.1 π A1)
      (fun u => src_XBof g _ _ adv.input a.2.1 stp O' π cs _)
      (src_XCof g _ _ adv.input a.2.1 stp StC O' π cs)
      (src_S2 g _ _ adv.input a.2.1 stp O' π cs A2)
      (fun i k v hi => cov_spec g _ _ adv.input a.2.1 StP stp StC O' π cs hw1 hnw ht hs hGd.2
        A1 A2 hA1 hA2 (fun k => Fin.cast hpB (ukey p O' k))
        (fun i k v hi u s hr => by rw [Fin.val_cast]; exact hU' i k v hi u s hr) i k v hi) k)
    T
open Classical in
theorem mix_roleG (g : BG w) (p : LkP w) (hpB : p.B = g.q.B)
    (adv : OblivHT.Adversary w g.q.n) (hJ : DistinctKeys adv.input)
    {K : ℕ} (hw1 : 1 ≤ w) (hnw : g.q.n < 2 ^ w) [iB : NeZero g.q.B]
    (a : Lat g K) (hGd : GdL g a) (O' : Oracle w) (π : Equiv.Perm (Fin g.q.n))
    (uk : Word w → Fin p.B)
    (hU : ukey p O' = patchB adv.input
      (binC g p hpB a (cvec g (βfun g a.1) (βfun_lt g a.1) a.2.1 π)) uk)
    {HP HB HC : Oracle w → Oracle w}
    {jP : ℕ} (StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK)))
    {jB m : ℕ} {Λ : Type} [iN : Nonempty Λ]
    (stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ))
    {jC : ℕ} (StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m)))
    (cs : List (BCo Λ m))
    {m₁ : ℕ} (A1 : Fin m₁ → Option (Fin (g.q.n - g.q.nK)))
    (hA1 : ∀ q ∈ StP (OblivHTSpec.hvec (OblivHTSpec.hsh jP (HP O'))
        (pIn g (βfun g a.1) adv.input a.2.1 π)), ∃ j, A1 j = some q)
    {jP' jB' jC' : ℕ}
    (HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')) (HBf : Oracle w → Word w → SmallX.Bins jB')
    (HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC'))
    (ψ : Word w → YH p jB' jC') :
    let σ0 := sig0 g p hpB (βfun g a.1) (βfun_lt g a.1) adv.input a.2.1 (HP := HP) (HB := HB)
      (HC := HC) StP stp StC O' π cs
    let S₁ := placeArr (pIn g (βfun g a.1) adv.input a.2.1 π) A1
    mixO (PkH p S₁ σ0) (mgH p O' HPf) (Φ0H p O' HPf HBf HCf) ψ =
      mixO (PkH p S₁ σ0) (mgH p O' HPf)
        (fun k => (HPf O' k, rbin adv.input (RoJ g (βfun g a.1) (βfun_lt g a.1) π a.2.1) hpB.symm
          uk k, HBf O' k, HCf O' k)) ψ := by
  intro σ0 S₁
  funext k
  unfold mixO
  by_cases hP : PkH p S₁ σ0 k
  · rw [if_pos hP, if_pos hP]
  rw [if_neg hP, if_neg hP]
  simp only [Φ0H, Prod.mk.injEq, true_and, and_true]
  unfold rbin
  by_cases hk : ∃ i v, adv.input i = some (k, v)
  · rw [dif_pos hk]
    obtain ⟨v, hv⟩ := Classical.choose_spec hk
    set i := Classical.choose hk
    rcases hr : RoJ g (βfun g a.1) (βfun_lt g a.1) π a.2.1 i with ⟨u, s⟩ | r
    · exact Fin.ext ((ukey_roleG g p hpB adv.input hJ a π O' uk hU i k v hv u s hr).trans (by simp))
    · exfalso
      have hkp : ¬ kp g.q.μ (Lf a.2.1) (βfun g a.1) (π.symm i) := by
        intro hkp
        simp only [RoJ, Function.comp_apply] at hr
        unfold rho at hr; rw [dif_pos hkp] at hr
        exact absurd hr (by simp)
      rcases pile_cov g _ (βfun_lt g a.1) adv.input a.2.1 StP O' π hw1 hnw (gdL_len g a hGd)
          (gdL_sum g a hGd) hGd.2 A1 hA1 i k v hv hkp with h | h
      · exact hP (Or.inl h)
      · obtain ⟨j, v', hj⟩ := h
        refine hP (Or.inr ?_)
        obtain ⟨-, -, hs⟩ := OblivRAMLib2.SecX.findKey_some S₁ k ⟨j, v', hj⟩
        exact hs
  · rw [dif_neg hk, hU]
    exact patchB_out adv.input _ _ k (fun i v hv => hk ⟨i, v, hv⟩)
end genO
section outer
variable (o : OG w)
  {L m : ℕ} {jP' jB jC' : ℕ} {Z₁ : Type}
  {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teP' teB teC' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {LTB : SmallX.Bins jB → Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  {κE₁ : (Fin L → Bool) → PMF Z₁} {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
noncomputable def tailR (tpre : Trace) (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (tr : Trace) (S1 S2 : Fin o.e.g.m → Elem w) (ℓ' : Fin o.e.g.q.B → Fin L → Option (Fin o.e.g.q.μ))
    (y : StH (w := w) o.p (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.μ (o.e.g.q.B * m) × LHist w) :
    PMF (Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m)) :=
  (CombX.PiF.piF o.e.g.q.B fun u =>
      κE₁ (SmallX.marks ((fun u => ℓ' (Fin.cast hpB u)) (Fin.cast hpB.symm u))
        (y.1.2.1 (Fin.cast hpB.symm u)))).bind fun z =>
    (PMF.uniformOfFintype (RDLoop.cRD w o.e.g.q.n).Tape).map fun u =>
      some (tpre ++ tr, S1, S2, y.2,
        (fun i => decElem (OptShuffle.output (RDLoop.cRD w o.e.g.q.n) u
          (yD o.e hn (DX (θ' := θ₁) o.e hpB (fun u => ℓ' (Fin.cast hpB u)) ι y.1 z)) i)),
        TX o.e teP' teB teC')
theorem psiR_split (O' : Oracle w) (adv : OblivHT.Adversary w o.e.g.q.n) (T : ℕ) (tpre : Trace)
    (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (tr : Trace) (S1 S2 : Fin o.e.g.m → Elem w)
    (σ : (Fin (o.e.g.q.n - o.e.g.q.nK) → Elem w) × (Fin o.e.g.q.B → Fin o.e.g.q.μ → Elem w) ×
      (Fin (o.e.g.q.B * m) → Elem w))
    (ℓ' : Fin o.e.g.q.B → Fin L → Option (Fin o.e.g.q.μ)) :
    PsiR o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
        (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) O' adv T tpre hpB hn ι
        tr S1 S2 σ ℓ' =
      ((lkSpec (κH o.p O' HPf HBf HCf S1 S2 adv) (τH o.p LTP' LTB LTC') (αH o.p S1 S2 adv)
        (υH o.p S1 S2 adv) T (σ.1, fun u => σ.2.1 (Fin.cast hpB u), σ.2.2) []).map
          (fun x => (x.1, x.2.1))).bind
        (tailR o (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) tpre hpB hn ι
          tr S1 S2 ℓ') := by
  rw [PMF.bind_map]
  rfl
theorem lift4_id {T γ : Type*} (h : Oracle w → T) (f : Oracle w → γ) (t : T) :
    lift4 h f t = f (lift4 h id t) := by
  classical
  unfold lift4
  split_ifs <;> rfl
theorem h4_lift4 {T : Type*} (h : Oracle w → T) (t : T) (hx : ∃ O, h O = t) :
    h (lift4 h id t) = t := by
  classical
  unfold lift4
  rw [dif_pos hx]
  exact Classical.choose_spec hx
theorem law4_mem (jP jB jC B : ℕ) [NeZero B]
    (x : (Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) × (Word w → Fin (2 ^ jB) × Fin (2 ^ jB)) ×
      (Word w → Fin (2 ^ jC) × Fin (2 ^ jC)) × (Word w → Fin B)) :
    x ∈ (law4 jP jB jC B).support := by
  unfold law4
  rw [PMF.mem_support_bind_iff]; refine ⟨x.1, by simp, ?_⟩
  rw [PMF.mem_support_bind_iff]; refine ⟨x.2.1, by simp, ?_⟩
  rw [PMF.mem_support_bind_iff]; refine ⟨x.2.2.1, by simp, ?_⟩
  rw [PMF.mem_support_map_iff]; exact ⟨x.2.2.2, by simp, rfl⟩
theorem h4_surj (hw : 1 ≤ w) (p : LkP w) [NeZero p.B] {K : ℕ} [NeZero K] (hBK : K * p.B = 2 ^ w)
    {jP τP bP jB τB bB jC τC bC : ℕ}
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w)
    (hPB : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τB bB)
    (hPC : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τC bC)
    (hBC : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hPU : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ CombX.C6Hash.udS (w := w) p.dom p.tau)
    (hBU : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ CombX.C6Hash.udS (w := w) p.dom p.tau)
    (hCU : ∀ x, x ∈ tagS (w := w) τC bC → x ∉ CombX.C6Hash.udS (w := w) p.dom p.tau)
    (x : (Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) × (Word w → Fin (2 ^ jB) × Fin (2 ^ jB)) ×
      (Word w → Fin (2 ^ jC) × Fin (2 ^ jC)) × (Word w → Fin p.B)) :
    ∃ O, h4 p jP τP bP jB τB bB jC τC bC O = x := by
  have hx := law4_mem (w := w) jP jB jC p.B x
  rw [← h4_law hw p hBK hjP hbP hjB hbB hjC hbC hPB hPC hBC hPU hBU hCU, PMF.support_map] at hx
  obtain ⟨O, -, hO⟩ := hx
  exact ⟨O, hO⟩
noncomputable def H3 (p : LkP w) (jP τP bP jB τB bB jC τC bC : ℕ) (O : Oracle w) :
    (Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) × (Word w → Fin (2 ^ jB) × Fin (2 ^ jB)) ×
      (Word w → Fin (2 ^ jC) × Fin (2 ^ jC)) :=
  ((h4 p jP τP bP jB τB bB jC τC bC O).1, (h4 p jP τP bP jB τB bB jC τC bC O).2.1,
    (h4 p jP τP bP jB τB bB jC τC bC O).2.2.1)
theorem H3_of_h4 (p : LkP w) (jP τP bP jB τB bB jC τC bC : ℕ) (O O' : Oracle w)
    (h : h4 p jP τP bP jB τB bB jC τC bC O = h4 p jP τP bP jB τB bB jC τC bC O') :
    H3 p jP τP bP jB τB bB jC τC bC O = H3 p jP τP bP jB τB bB jC τC bC O' := by
  unfold H3; rw [h]
end outer
end CombX.C6Rw
end
section
set_option autoImplicit false
namespace CombX.C6Unif
open scoped ENNReal
theorem map_unif_of_shift {Ω G : Type} [iUnif1 : Fintype G] [iUnif2 : Nonempty G] [iUnif3 : AddGroup G] (ν : PMF Ω)
    (S : Ω → G) (hτ : ∀ g : G, ∃ τ : Ω → Ω, ν.map τ = ν ∧ ∀ ω, S (τ ω) = S ω + g) :
    ν.map S = PMF.uniformOfFintype G := by
  classical
  set μ := ν.map S with hμ
  have hinv : ∀ g x, μ (x + g) = μ x := by
    intro g x
    obtain ⟨τ, h1, h2⟩ := hτ g
    have e : μ = μ.map (fun y => y + g) := by
      rw [hμ, PMF.map_comp]
      conv_lhs => rw [← h1]
      rw [PMF.map_comp]
      congr 1; funext ω; exact h2 ω
    conv_lhs => rw [e]
    rw [PMF.map_apply, tsum_eq_single x]
    · simp
    · intro y hy; rw [if_neg]; intro h; exact hy (add_right_cancel h.symm)
  have hc : ∀ x, μ x = μ 0 := by
    intro x
    have := hinv x 0
    rwa [zero_add] at this
  ext x
  rw [PMF.uniformOfFintype_apply, hc x]
  have hs : ∑ y : G, μ y = 1 := by rw [← μ.tsum_coe, tsum_fintype]
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  rw [mul_comm] at hs
  exact ENNReal.eq_inv_of_mul_eq_one_left hs
section hc
variable {D A Bn Zb Zc : Type} {n N : ℕ}
def HcG (idx : D → Option (Fin n)) (c : Fin n → Option Bn) (hp : D → A) (hb : D → Zb)
    (hc : D → Zc) (uk : D → Bn) (ψ : D → Bn × Zb × Zc) : D → A × Bn × Zb × Zc :=
  fun k => match idx k with
    | none => (hp k, uk k, hb k, hc k)
    | some i => match c i with
      | none => (hp k, ψ k)
      | some u => (hp k, u, hb k, hc k)
variable [iUnif4 : Fintype D] [iUnif5 : DecidableEq D] [iUnif6 : Fintype A] [iUnif7 : Nonempty A] [iUnif8 : AddCommGroup A]
  [iUnif9 : Fintype Bn] [iUnif10 : Nonempty Bn] [iUnif11 : AddCommGroup Bn] [iUnif12 : Fintype Zb] [iUnif13 : Nonempty Zb] [iUnif14 : AddCommGroup Zb]
  [iUnif15 : Fintype Zc] [iUnif16 : Nonempty Zc] [iUnif17 : AddCommGroup Zc]
abbrev Src5 (D A Bn Zb Zc : Type) :=
  (D → A) × (D → Zb) × (D → Zc) × (D → Bn) × (D → Bn × Zb × Zc)
abbrev Src (D A Bn Zb Zc : Type) (N : ℕ) := (Fin N → Bn) × Src5 D A Bn Zb Zc
def HcS (idx : D → Option (Fin n)) (pos : Fin n → Option (Fin N)) (s : Src D A Bn Zb Zc N) :
    D → A × Bn × Zb × Zc :=
  HcG idx (fun i => (pos i).map s.1) s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2
open Classical in
noncomputable def fsh (idx : D → Option (Fin n)) (pos : Fin n → Option (Fin N))
    (g : D → A × Bn × Zb × Zc) (j : Fin N) : Bn :=
  if h : ∃ k i, idx k = some i ∧ pos i = some j then (g (Classical.choose h)).2.1 else 0
theorem fsh_eq (idx : D → Option (Fin n)) (pos : Fin n → Option (Fin N))
    (hidx : ∀ k k' i, idx k = some i → idx k' = some i → k = k')
    (hpos : ∀ i i' j, pos i = some j → pos i' = some j → i = i')
    (g : D → A × Bn × Zb × Zc) (k : D) (i : Fin n) (j : Fin N) (hk : idx k = some i)
    (hi : pos i = some j) : fsh idx pos g j = (g k).2.1 := by
  have h : ∃ k i, idx k = some i ∧ pos i = some j := ⟨k, i, hk, hi⟩
  unfold fsh
  rw [dif_pos h]
  obtain ⟨i', h1, h2⟩ := Classical.choose_spec h
  have ei : i' = i := hpos _ _ _ h2 hi
  subst ei
  rw [hidx _ _ _ h1 hk]
theorem unif_Hc (idx : D → Option (Fin n)) (pos : Fin n → Option (Fin N))
    (hidx : ∀ k k' i, idx k = some i → idx k' = some i → k = k')
    (hpos : ∀ i i' j, pos i = some j → pos i' = some j → i = i') :
    (PMF.uniformOfFintype (Src D A Bn Zb Zc N)).map (HcS idx pos) =
      PMF.uniformOfFintype (D → A × Bn × Zb × Zc) := by
  refine map_unif_of_shift _ _ fun g => ?_
  let s0 : Src D A Bn Zb Zc N :=
    (fsh idx pos g, fun k => (g k).1, fun k => (g k).2.2.1, fun k => (g k).2.2.2, fun k => (g k).2.1,
      fun k => (g k).2)
  refine ⟨fun s => s + s0, OblivRAMLib.uniform_map_equiv (Equiv.addRight s0), fun s => ?_⟩
  funext k
  have hf := fun i j (hk : idx k = some i) (hi : pos i = some j) => fsh_eq idx pos hidx hpos g k i j hk hi
  unfold HcS HcG
  rcases hg : g k with ⟨g1, g2, g3, g4⟩
  rw [hg] at hf
  rcases hk : idx k with _ | i
  · simp only [hk, Pi.add_apply, Prod.fst_add, Prod.snd_add, s0, Prod.mk_add_mk, hg]
  · rcases hi : pos i with _ | j
    · simp only [hk, hi, Option.map_none, Pi.add_apply, Prod.fst_add, Prod.snd_add, s0,
        Prod.mk_add_mk, hg]
    · simp only [hk, hi, Option.map_some, Pi.add_apply, Prod.fst_add, Prod.snd_add, s0,
        Prod.mk_add_mk, hg, hf i j hk hi]
end hc
theorem perm_of_counts {n : ℕ} {R : Type} [iUnif18 : DecidableEq R] (c₁ c₂ : Fin n → R)
    (h : ∀ r, Fintype.card {i // c₁ i = r} = Fintype.card {i // c₂ i = r}) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, c₂ (τ i) = c₁ i :=
  ⟨Equiv.ofFiberEquiv (fun r => Fintype.equivOfCardEq (h r)),
    fun i => Equiv.ofFiberEquiv_map _ i⟩
theorem law_counts {n : ℕ} {R : Type} [iUnif19 : DecidableEq R] (c₁ c₂ : Fin n → R)
    (h : ∀ r, Fintype.card {i // c₁ i = r} = Fintype.card {i // c₂ i = r}) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun σ : Equiv.Perm (Fin n) => c₁ ∘ ⇑σ) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun σ : Equiv.Perm (Fin n) => c₂ ∘ ⇑σ) := by
  obtain ⟨τ, hτ⟩ := perm_of_counts c₁ c₂ h
  have e : (fun σ : Equiv.Perm (Fin n) => c₁ ∘ ⇑σ) =
      (fun σ : Equiv.Perm (Fin n) => c₂ ∘ ⇑σ) ∘ ⇑(Equiv.mulLeft τ) := by
    funext σ i
    simp only [Function.comp_apply, Equiv.coe_mulLeft, Equiv.Perm.coe_mul, hτ]
  rw [e, ← PMF.map_comp, OblivRAMLib.uniform_map_equiv]
theorem law_inv {n : ℕ} {R : Type} (c : Fin n → R) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
        (fun σ : Equiv.Perm (Fin n) => c ∘ ⇑σ.symm) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun σ : Equiv.Perm (Fin n) => c ∘ ⇑σ) := by
  have e : (fun σ : Equiv.Perm (Fin n) => c ∘ ⇑σ.symm) =
      (fun σ : Equiv.Perm (Fin n) => c ∘ ⇑σ) ∘ ⇑(Equiv.inv (Equiv.Perm (Fin n))) := by
    funext σ; rfl
  rw [e, ← PMF.map_comp, OblivRAMLib.uniform_map_equiv]
end CombX.C6Unif
end
section
set_option autoImplicit false
namespace CombX.C6Role
open CombX.Roles CombX.RouteA
variable {n B μ : ℕ}
def crs : Role n B μ → Option (Fin B)
  | Sum.inl (j, _) => some j
  | Sum.inr _ => none
def vf {N : ℕ} (f : Fin N → Fin B) (i : Fin n) : Option (Fin B) :=
  if h : i.val < N then some (f ⟨i.val, h⟩) else none
def posσ {N : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Option (Fin N) :=
  if h : (σ i).val < N then some ⟨(σ i).val, h⟩ else none
theorem vf_comp {N : ℕ} (f : Fin N → Fin B) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (vf f ∘ ⇑σ) i = (posσ σ i).map f := by
  unfold vf posσ
  simp only [Function.comp_apply]
  split_ifs <;> rfl
theorem posσ_inj {N : ℕ} (σ : Equiv.Perm (Fin n)) (i i' : Fin n) (j : Fin N)
    (h : posσ σ i = some j) (h' : posσ σ i' = some j) : i = i' := by
  unfold posσ at h h'
  split_ifs at h h' with h1 h2
  · simp only [Option.some.injEq] at h h'
    have e := congrArg Fin.val (h.trans h'.symm)
    simp only at e
    exact σ.injective (Fin.ext e)
theorem card_fin_filter (P : ℕ → Prop) [iRole1 : DecidablePred P] :
    ((Finset.univ : Finset (Fin n)).filter fun i => P i.val).card =
      ((Finset.range n).filter P).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i.2, hi⟩
  · rintro ⟨hx, hp⟩; exact ⟨⟨x, hx⟩, hp, rfl⟩
theorem crs_rho (L : ℕ → ℕ) (β : ℕ → ℕ) (hβ : ∀ p < n, β p < B) (i : Fin n) (j : Fin B) :
    crs (rho L β hβ (μ := μ) i) = some j ↔ β i.val = j.val ∧ kp μ L β i.val := by
  unfold rho
  split_ifs with h
  · simp only [crs, Option.some.injEq]
    constructor
    · intro e; exact ⟨by rw [← e], h⟩
    · intro e; exact Fin.ext e.1
  · simp only [crs, reduceCtorEq, false_iff]
    exact fun e => h e.2
theorem count_rho (L : ℕ → ℕ) (β : ℕ → ℕ) (hβ : ∀ p < n, β p < B)
    (hG : ∀ j < B, L j ≤ cntL β n j ∧ L j ≤ μ) (j : Fin B) :
    Fintype.card {i : Fin n // crs (rho L β hβ (μ := μ) i) = some j} = L j.val := by
  classical
  rw [Fintype.card_subtype]
  have e : ((Finset.univ : Finset (Fin n)).filter fun i => crs (rho L β hβ (μ := μ) i) = some j) =
      (Finset.univ : Finset (Fin n)).filter fun i => (fun p => β p = j.val ∧ kp μ L β p) i.val := by
    refine Finset.filter_congr fun i _ => crs_rho L β hβ i j
  rw [e, card_fin_filter (fun p => β p = j.val ∧ kp μ L β p)]
  exact kept_bin L β hβ j.val (hG j.val j.2).1 (hG j.val j.2).2
theorem vf_lt {N : ℕ} (f : Fin N → Fin B) (i : Fin n) (j : Fin B) (h : vf f i = some j) :
    i.val < N := by
  unfold vf at h
  split_ifs at h with h1
  exact h1
theorem count_vf {N : ℕ} (f : Fin N → Fin B) (hN : N ≤ n) (j : Fin B) :
    Fintype.card {i : Fin n // vf f i = some j} = OptBins.load f j := by
  classical
  rw [Fintype.card_subtype]
  unfold OptBins.load
  refine Finset.card_bij (fun i hi => (⟨i.val, vf_lt f i j (Finset.mem_filter.mp hi).2⟩ : Fin N))
    ?_ ?_ ?_
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold vf at h
    rw [dif_pos (vf_lt f i j (Finset.mem_filter.mp hi).2)] at h
    exact Option.some.inj h
  · intro i hi i' hi' e
    exact Fin.ext (by simpa using congrArg Fin.val e)
  · intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    refine ⟨⟨k.val, lt_of_lt_of_le k.2 hN⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold vf
    rw [dif_pos k.2]
    simp [hk']
theorem count_none {R : Type} [iRole2 : Fintype R] [iRole3 : DecidableEq R] (c₁ c₂ : Fin n → Option R)
    (h : ∀ r, Fintype.card {i // c₁ i = some r} = Fintype.card {i // c₂ i = some r}) :
    Fintype.card {i // c₁ i = none} = Fintype.card {i // c₂ i = none} := by
  classical
  have tot : ∀ c : Fin n → Option R, Fintype.card {i // c i = none} +
      ∑ r : R, Fintype.card {i // c i = some r} = n := by
    intro c
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Option R))) (f := c) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin, Fintype.sum_option] at this
    simp only [Fintype.card_subtype]
    exact this.symm
  have t1 := tot c₁
  have t2 := tot c₂
  simp only [h] at t1
  omega
theorem role_law (L : ℕ → ℕ) (β : ℕ → ℕ) (hβ : ∀ p < n, β p < B)
    (hG : ∀ j < B, L j ≤ cntL β n j ∧ L j ≤ μ) {N : ℕ} (hN : N ≤ n) (f : Fin N → Fin B)
    (hf : ∀ j : Fin B, OptBins.load f j = L j.val) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
        (fun π : Equiv.Perm (Fin n) => crs ∘ rho L β hβ (μ := μ) ∘ ⇑π.symm) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
        (fun σ : Equiv.Perm (Fin n) => vf f ∘ ⇑σ) := by
  classical
  have hs : ∀ j : Fin B, Fintype.card {i // (crs ∘ rho L β hβ (μ := μ)) i = some j} =
      Fintype.card {i : Fin n // vf f i = some j} := by
    intro j
    rw [Function.comp_def, count_rho L β hβ hG j, count_vf f hN j, hf j]
  have e := CombX.C6Unif.law_inv (crs ∘ rho L β hβ (μ := μ))
  have e2 := CombX.C6Unif.law_counts (R := Option (Fin B)) (crs ∘ rho L β hβ (μ := μ)) (vf (n := n) f)
    (fun r => by
      rcases r with _ | j
      · exact count_none _ _ hs
      · exact hs j)
  exact e.trans e2
section core
open CombX.C6Unif
variable {D A Zb Zc : Type} [iRole4 : Fintype D] [iRole5 : DecidableEq D] [iRole6 : Fintype A] [iRole7 : Nonempty A] [iRole8 : AddCommGroup A]
  [iRole9 : Fintype Zb] [iRole10 : Nonempty Zb] [iRole11 : AddCommGroup Zb] [iRole12 : Fintype Zc] [iRole13 : Nonempty Zc] [iRole14 : AddCommGroup Zc]
def Hf (idx : D → Option (Fin n)) (c : Fin n → Option (Fin B)) (s : Src5 D A (Fin B) Zb Zc) :
    D → A × Fin B × Zb × Zc :=
  HcG idx c s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
theorem hcS_vf {N : ℕ} (idx : D → Option (Fin n)) (σ : Equiv.Perm (Fin n)) (f : Fin N → Fin B)
    (s : Src5 D A (Fin B) Zb Zc) :
    HcS idx (posσ σ) (f, s) = Hf idx (vf f ∘ ⇑σ) s := by
  unfold HcS Hf
  congr 1
  funext i
  exact (vf_comp f σ i).symm
theorem unif_vf [iRole15 : NeZero B] {N : ℕ} (idx : D → Option (Fin n))
    (hidx : ∀ k k' i, idx k = some i → idx k' = some i → k = k') (σ : Equiv.Perm (Fin n)) :
    (PMF.uniformOfFintype (Fin N → Fin B)).bind (fun f =>
        (PMF.uniformOfFintype (Src5 D A (Fin B) Zb Zc)).map (Hf idx (vf f ∘ ⇑σ))) =
      PMF.uniformOfFintype (D → A × Fin B × Zb × Zc) := by
  have hu := OblivRAMLib.uniform_prod (α := Fin N → Fin B) (β := Src5 D A (Fin B) Zb Zc)
  rw [← unif_Hc (N := N) idx (posσ σ) hidx (posσ_inj σ)]
  erw [hu]
  rw [PMF.map_bind]
  refine congrArg _ (funext fun f => ?_)
  rw [PMF.map_comp]
  congr 1
  funext s
  exact (hcS_vf idx σ f s).symm
open Classical in
theorem hH_core [iRole16 : NeZero B] {N : ℕ} (G : (Fin N → Fin B) → Prop)
    (cπ : (Fin N → Fin B) → Equiv.Perm (Fin n) → Fin n → Option (Fin B))
    (hc : ∀ f, G f → (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (cπ f) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun σ : Equiv.Perm (Fin n) => vf f ∘ ⇑σ))
    (idx : D → Option (Fin n)) (hidx : ∀ k k' i, idx k = some i → idx k' = some i → k = k')
    (O : D → A × Fin B × Zb × Zc) :
    ∑' f, (PMF.uniformOfFintype (Fin N → Fin B)) f * (if G f then
        ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
          (PMF.uniformOfFintype (Src5 D A (Fin B) Zb Zc)).map (Hf idx (cπ f π))) O else 0) ≤
      PMF.uniformOfFintype (D → A × Fin B × Zb × Zc) O := by
  have key : ∀ f, G f → ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
      (PMF.uniformOfFintype (Src5 D A (Fin B) Zb Zc)).map (Hf idx (cπ f π))) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun σ =>
        (PMF.uniformOfFintype (Src5 D A (Fin B) Zb Zc)).map (Hf idx (vf f ∘ ⇑σ)) := by
    intro f hf
    have e1 := PMF.bind_map (PMF.uniformOfFintype (Equiv.Perm (Fin n))) (cπ f)
      (fun c => (PMF.uniformOfFintype (Src5 D A (Fin B) Zb Zc)).map (Hf idx c))
    have e2 := PMF.bind_map (PMF.uniformOfFintype (Equiv.Perm (Fin n)))
      (fun σ : Equiv.Perm (Fin n) => vf f ∘ ⇑σ)
      (fun c => (PMF.uniformOfFintype (Src5 D A (Fin B) Zb Zc)).map (Hf idx c))
    rw [hc f hf] at e1
    exact e1.symm.trans e2
  calc ∑' f, (PMF.uniformOfFintype (Fin N → Fin B)) f * (if G f then
        ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
          (PMF.uniformOfFintype (Src5 D A (Fin B) Zb Zc)).map (Hf idx (cπ f π))) O else 0)
      ≤ ∑' f, (PMF.uniformOfFintype (Fin N → Fin B)) f *
        ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun σ =>
          (PMF.uniformOfFintype (Src5 D A (Fin B) Zb Zc)).map (Hf idx (vf f ∘ ⇑σ))) O := by
        refine ENNReal.tsum_le_tsum fun f => ?_
        by_cases hf : G f
        · rw [if_pos hf, key f hf]
        · rw [if_neg hf, mul_zero]; exact zero_le
    _ = ((PMF.uniformOfFintype (Fin N → Fin B)).bind fun f =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun σ =>
          (PMF.uniformOfFintype (Src5 D A (Fin B) Zb Zc)).map (Hf idx (vf f ∘ ⇑σ))) O := by
        rw [PMF.bind_apply]
    _ = PMF.uniformOfFintype (D → A × Fin B × Zb × Zc) O := by
        rw [PMF.bind_comm]
        rw [OblivRAMLib.bind_const_eq _ _ _ fun σ => unif_vf idx hidx σ]
end core
theorem tsum_map {α β : Type} (p : PMF α) (g : α → β) (X : β → ENNReal) :
    ∑' y, (p.map g) y * X y = ∑' x, p x * X (g x) := by
  classical
  simp only [PMF.map_apply]
  simp only [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (g x) (fun y hy => by rw [if_neg (fun e => hy e)]; simp)]
  simp
theorem seqL_avg [iB : NeZero B] (N : ℕ) (X : List ℕ → ENNReal) :
    ∑' L, (CombX.Mult.seqL B N) L * X L =
      ∑' f : Fin N → Fin B, (PMF.uniformOfFintype (Fin N → Fin B)) f * X (List.ofFn (OptBins.load f)) := by
  obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, (Nat.succ_pred_eq_of_ne_zero iB.out).symm⟩
  rw [CombX.Mult.seqL_eq, tsum_map]
theorem getD_ofFn (L : Fin B → ℕ) (j : Fin B) : (List.ofFn L).getD j.val 0 = L j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp
end CombX.C6Role
end
section
set_option autoImplicit false
namespace CombX.C6A1
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.FictBins CombX.Roles CombX.PreSub CombX.PileIn CombX.SubIn CombX.PileLat CombX.CombSIn CombX.HybPost CombX.Look CombX.SpecPi CombX.Compact CombX.RoleMem CombX.BinsLat CombX.C6Count CombX.C6Ans CombX.C6Data CombX.C6Rw CombX.C6LkInst CombX.C6Lazy CombX.RealCloseQ CombX.C6Orun CombX.CoarseGe CombX.Outer140
variable {w : ℕ}
open Classical in
noncomputable def idxJ {n : ℕ} (J : Fin n → Elem w) (k : Word w) : Option (Fin n) :=
  if h : ∃ i v, J i = some (k, v) then some (Classical.choose h) else none
theorem idxJ_some {n : ℕ} (J : Fin n → Elem w) (k : Word w) (i : Fin n) (h : idxJ J k = some i) :
    ∃ v, J i = some (k, v) := by
  unfold idxJ at h
  split_ifs at h with hk
  · cases h
    exact Classical.choose_spec hk
theorem idxJ_inj {n : ℕ} (J : Fin n → Elem w) (k k' : Word w) (i : Fin n)
    (h : idxJ J k = some i) (h' : idxJ J k' = some i) : k = k' := by
  obtain ⟨v, hv⟩ := idxJ_some J k i h
  obtain ⟨v', hv'⟩ := idxJ_some J k' i h'
  rw [hv] at hv'
  exact (Prod.mk.inj (Option.some.inj hv')).1
def crsJ {n B μ B' : ℕ} (hB : B = B') (Ro : Fin n → Role n B μ) (i : Fin n) : Option (Fin B') :=
  (CombX.C6Role.crs (Ro i)).map (Fin.cast hB)
open Classical in
theorem mix_hcg (g : BG w) (p : LkP w) (hpB : p.B = g.q.B)
    (adv : OblivHT.Adversary w g.q.n) (hJ : DistinctKeys adv.input)
    {K : ℕ} (hw1 : 1 ≤ w) (hnw : g.q.n < 2 ^ w) [iB : NeZero g.q.B]
    (a : Lat g K) (hGd : GdL g a) (O' : Oracle w) (π : Equiv.Perm (Fin g.q.n))
    (uk : Word w → Fin p.B)
    {HP HB HC : Oracle w → Oracle w}
    {jP : ℕ} (StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK)))
    {jB m : ℕ} {Λ : Type} [iN : Nonempty Λ]
    (stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ))
    {jC : ℕ} (StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m)))
    (cs : List (BCo Λ m))
    {m₁ : ℕ} (A1 : Fin m₁ → Option (Fin (g.q.n - g.q.nK)))
    (hA1 : ∀ q ∈ StP (OblivHTSpec.hvec (OblivHTSpec.hsh jP (HP O'))
        (pIn g (βfun g a.1) adv.input a.2.1 π)), ∃ j, A1 j = some q)
    {jP' jB' jC' : ℕ}
    (HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')) (HBf : Oracle w → Word w → SmallX.Bins jB')
    (HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC'))
    (ψ : Word w → YH p jB' jC') :
    let σ0 := sig0 g p hpB (βfun g a.1) (βfun_lt g a.1) adv.input a.2.1 (HP := HP) (HB := HB)
      (HC := HC) StP stp StC O' π cs
    let S₁ := placeArr (pIn g (βfun g a.1) adv.input a.2.1 π) A1
    mixO (PkH p S₁ σ0) (mgH p O' HPf)
        (fun k => (HPf O' k, rbin adv.input (RoJ g (βfun g a.1) (βfun_lt g a.1) π a.2.1) hpB.symm
          uk k, HBf O' k, HCf O' k)) ψ =
      CombX.C6Unif.HcG (idxJ adv.input)
        (crsJ hpB.symm (RoJ g (βfun g a.1) (βfun_lt g a.1) π a.2.1))
        (HPf O') (HBf O') (HCf O') uk ψ := by
  intro σ0 S₁
  funext k
  have hpk : PkH p S₁ σ0 k → ∃ i v r, adv.input i = some (k, v) ∧
      RoJ g (βfun g a.1) (βfun_lt g a.1) π a.2.1 i = Sum.inr r := by
    intro hP
    obtain ⟨q, v, hq⟩ := pk_src g (βfun g a.1) adv.input a.2.1 StP O' π A1 k hP
    obtain ⟨h1, r, hr⟩ := pIn_some g (βfun g a.1) (βfun_lt g a.1) adv.input a.2.1 π q (k, v) hq
    exact ⟨_, v, r, h1, hr⟩
  unfold mixO CombX.C6Unif.HcG
  by_cases hk : ∃ i v, adv.input i = some (k, v)
  · have hidx : idxJ adv.input k = some (Classical.choose hk) := by
      unfold idxJ; rw [dif_pos hk]
    obtain ⟨v, hv⟩ := Classical.choose_spec hk
    set i := Classical.choose hk with hi
    rw [hidx]
    simp only
    unfold rbin
    rw [dif_pos hk]
    rcases hr : RoJ g (βfun g a.1) (βfun_lt g a.1) π a.2.1 i with ⟨u, s⟩ | r
    · have hP : ¬ PkH p S₁ σ0 k := by
        intro hP
        obtain ⟨i', v', r, h1, h2⟩ := hpk hP
        have := hJ _ _ k v v' hv h1
        rw [← this, hr] at h2
        exact absurd h2 (by simp)
      rw [if_neg hP]
      simp only [crsJ, hr, CombX.C6Role.crs, Option.map_some]
    · have hkp : ¬ kp g.q.μ (Lf a.2.1) (βfun g a.1) (π.symm i) := by
        intro hkp
        simp only [RoJ, Function.comp_apply] at hr
        unfold rho at hr; rw [dif_pos hkp] at hr
        exact absurd hr (by simp)
      have hP : PkH p S₁ σ0 k := by
        rcases pile_cov g _ (βfun_lt g a.1) adv.input a.2.1 StP O' π hw1 hnw (gdL_len g a hGd)
            (gdL_sum g a hGd) hGd.2 A1 hA1 i k v hv hkp with h | h
        · exact Or.inl h
        · obtain ⟨j, v', hj⟩ := h
          refine Or.inr ?_
          obtain ⟨-, -, hs⟩ := OblivRAMLib2.SecX.findKey_some S₁ k ⟨j, v', hj⟩
          exact hs
      rw [if_pos hP]
      simp only [crsJ, hr, CombX.C6Role.crs, Option.map_none]
      rfl
  · have hidx : idxJ adv.input k = none := by
      unfold idxJ; rw [dif_neg hk]
    rw [hidx]
    have hP : ¬ PkH p S₁ σ0 k := by
      intro hP
      obtain ⟨i', v', r, h1, -⟩ := hpk hP
      exact hk ⟨i', v', h1⟩
    rw [if_neg hP]
    unfold rbin
    dsimp only
    rw [dif_neg hk]
end CombX.C6A1
end
section
set_option autoImplicit false
namespace CombX.C6HH
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.Look CombX.Roles CombX.PreSub CombX.RoleMem CombX.C6A1 CombX.RealCloseQ CombX.Outer140 CombX.C6Unif CombX.C6Role
open scoped ENNReal
open Classical in
theorem map_ind {α β : Type} (q : PMF α) (F : α → β) (b : β) :
    (q.map F) b = ∑' a, q a * (if F a = b then 1 else 0) := by
  rw [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases h : F a = b
  · rw [if_pos h.symm, if_pos h, mul_one]
  · rw [if_neg (fun e => h e.symm), if_neg h, mul_zero]
theorem tsum_bind {α β : Type} (q : PMF α) (G : α → PMF β) (X : β → ℝ≥0∞) :
    ∑' b, (q.bind G) b * X b = ∑' a, q a * ∑' b, (G a) b * X b := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => tsum_congr fun b => ?_
  ring
theorem tsum_cast {N B B' : ℕ} [iC1 : NeZero B] [iC2 : NeZero B'] (h : B = B') (X : (Fin N → Fin B) → ℝ≥0∞) :
    ∑' f, (PMF.uniformOfFintype (Fin N → Fin B)) f * X f =
      ∑' f', (PMF.uniformOfFintype (Fin N → Fin B')) f' * X (Fin.cast h.symm ∘ f') := by
  subst h
  rfl
section src
variable {D A Zb Zc Bn Tt : Type} [iH1 : Fintype D] [iH2 : Fintype A] [iH3 : Nonempty A]
  [iH4 : Fintype Zb] [iH5 : Nonempty Zb] [iH6 : Fintype Zc] [iH7 : Nonempty Zc] [iH8 : Fintype Bn]
  [iH9 : Nonempty Bn] [iH10 : DecidableEq D]
def mk5 (x : (D → A) × (D → Zb) × (D → Zc) × (D → Bn)) (ψ : D → Bn × Zb × Zc) :
    Src5 D A Bn Zb Zc :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2, ψ)
def e5 : ((D → A) × (D → Zb) × (D → Zc) × (D → Bn)) × (D → Bn × Zb × Zc) ≃ Src5 D A Bn Zb Zc where
  toFun x := mk5 x.1 x.2
  invFun s := ((s.1, s.2.1, s.2.2.1, s.2.2.2.1), s.2.2.2.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
theorem src_unif (law : PMF Tt) (φ : Tt → (D → A) × (D → Zb) × (D → Zc) × (D → Bn))
    (hφ : law.map φ = PMF.uniformOfFintype _) :
    (law.bind fun t => (PMF.uniformOfFintype (D → Bn × Zb × Zc)).map (mk5 (φ t))) =
      PMF.uniformOfFintype (Src5 D A Bn Zb Zc) := by
  have e1 : (law.bind fun t => (PMF.uniformOfFintype (D → Bn × Zb × Zc)).map (mk5 (φ t))) =
      (law.map φ).bind fun x => (PMF.uniformOfFintype (D → Bn × Zb × Zc)).map (mk5 x) := by
    rw [PMF.bind_map]; rfl
  rw [e1, hφ, ← OblivRAMLib.uniform_map_equiv (e5 (D := D) (A := A) (Zb := Zb) (Zc := Zc) (Bn := Bn)),
    OblivRAMLib.uniform_prod (α := (D → A) × (D → Zb) × (D → Zc) × (D → Bn))
      (β := D → Bn × Zb × Zc), PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [PMF.map_comp]
  rfl
end src
section real
variable {w : ℕ}
open Classical in
theorem hH_real (g : BG w) [iB : NeZero g.q.B] (p : LkP w) [iBp : NeZero p.B] (hpB : p.B = g.q.B)
    {K : ℕ} (βv : Fin g.q.n → Fin g.q.B) (u0 : Fin g.q.n → Fin K)
    {A Zb Zc Tt : Type} [iR1 : Fintype A] [iR2 : Nonempty A] [iR3 : AddCommGroup A]
    [iR4 : Fintype Zb] [iR5 : Nonempty Zb] [iR6 : AddCommGroup Zb]
    [iR7 : Fintype Zc] [iR8 : Nonempty Zc] [iR9 : AddCommGroup Zc]
    (law : PMF Tt) (φ : Tt → (Word w → A) × (Word w → Zb) × (Word w → Zc) × (Word w → Fin p.B))
    (hφ : law.map φ = PMF.uniformOfFintype _)
    (J : Fin g.q.n → Elem w) (hnK : g.q.nK ≤ g.q.n)
    (O : Word w → A × Fin p.B × Zb × Zc) :
    ∑' L, (CombX.Mult.seqL g.q.B g.q.nK) L * ∑' t, law t *
      ∑' π, (PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))) π *
        ∑' ψ, (PMF.uniformOfFintype (Word w → Fin p.B × Zb × Zc)) ψ *
          (if GdL g (βv, L, u0) ∧
              HcG (idxJ J) (crsJ hpB.symm (RoJ g (βfun g βv) (βfun_lt g βv) π L))
                (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 ψ = O then 1 else 0) ≤
      PMF.uniformOfFintype (Word w → A × Fin p.B × Zb × Zc) O := by
  set N := g.q.nK
  set Y : List ℕ → ℝ≥0∞ := fun L => ∑' t, law t *
      ∑' π, (PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))) π *
        ∑' ψ, (PMF.uniformOfFintype (Word w → Fin p.B × Zb × Zc)) ψ *
          (if GdL g (βv, L, u0) ∧
              HcG (idxJ J) (crsJ hpB.symm (RoJ g (βfun g βv) (βfun_lt g βv) π L))
                (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 ψ = O then 1 else 0) with hY
  show ∑' L, (CombX.Mult.seqL g.q.B N) L * Y L ≤ _
  rw [seqL_avg N Y, tsum_cast hpB.symm]
  set Lof : (Fin N → Fin p.B) → List ℕ := fun f' =>
    List.ofFn (OptBins.load (Fin.cast hpB ∘ f')) with hLof
  set G : (Fin N → Fin p.B) → Prop := fun f' => GdL g (βv, Lof f', u0) with hG
  set cπ : (Fin N → Fin p.B) → Equiv.Perm (Fin g.q.n) → Fin g.q.n → Option (Fin p.B) :=
    fun f' π => crsJ hpB.symm (RoJ g (βfun g βv) (βfun_lt g βv) π (Lof f')) with hcπ
  have hc : ∀ f', G f' → (PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))).map (cπ f') =
      (PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))).map
        (fun σ : Equiv.Perm (Fin g.q.n) => vf f' ∘ ⇑σ) := by
    intro f' hf
    have hL := role_law (μ := g.q.μ) (Lf (Lof f')) (βfun g βv) (fun p _ => βfun_lt g βv p)
      (fun j hj => hf.2 j hj) hnK (Fin.cast hpB ∘ f')
      (fun j => by simp only [hLof, Lf]; rw [getD_ofFn])
    have hm := congrArg (PMF.map (fun c : Fin g.q.n → Option (Fin g.q.B) =>
      fun i => (c i).map (Fin.cast hpB.symm))) hL
    rw [PMF.map_comp, PMF.map_comp] at hm
    convert hm using 2
    · funext σ i; rfl
    · funext σ i; simp only [Function.comp_apply, vf]; split_ifs <;> simp
  refine le_trans (le_of_eq ?_) (hH_core G cπ hc (idxJ J) (idxJ_inj J) O)
  refine tsum_congr fun f' => ?_
  congr 1
  by_cases hf : G f'
  · rw [if_pos hf]
    simp only [hY]
    rw [← src_unif law φ hφ]
    simp only [PMF.map_bind, PMF.map_comp, PMF.bind_apply, map_ind]
    have hf' : GdL g (βv, Lof f', u0) := hf
    simp only [hLof] at hf'
    simp only [hf', true_and]
    simp only [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun π => tsum_congr fun t => tsum_congr fun ψ => ?_
    simp only [Function.comp_apply, Hf, mk5, hcπ, hLof]
    ring
  · rw [if_neg hf]
    simp only [hY]
    refine ENNReal.tsum_eq_zero.mpr fun t => ?_
    rw [ENNReal.tsum_eq_zero.mpr fun π => ?_, mul_zero]
    rw [ENNReal.tsum_eq_zero.mpr fun ψ => ?_, mul_zero]
    rw [if_neg (fun x => hf x.1), mul_zero]
end real
end CombX.C6HH
end
section
set_option autoImplicit false
namespace CombX.C6Glue
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.SecXCond
open scoped ENNReal
variable {w n : ℕ} {X : Type} [iXf : Fintype X] [iXn : Nonempty X]
noncomputable def iidTr (LT : X → Trace) : ℕ → PMF (List Trace)
  | 0 => PMF.pure []
  | T + 1 => (PMF.uniformOfFintype X).bind fun x => (iidTr LT T).map fun trs => LT x :: trs
theorem iidTr_len (LT : X → Trace) : ∀ T, ∀ trs ∈ (iidTr LT T).support, trs.length = T := by
  intro T
  induction T with
  | zero =>
    intro trs htrs
    simp only [iidTr, PMF.support_pure, Set.mem_singleton_iff] at htrs
    rw [htrs]; rfl
  | succ T ih =>
    intro trs htrs
    simp only [iidTr, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at htrs
    obtain ⟨x, -, l, hl, rfl⟩ := htrs
    simp [ih l hl]
noncomputable def simG (Ptb : PMF Trace) (LT : X → Trace) (TX : Trace) (T : ℕ) :
    PMF (List Trace) :=
  Ptb.bind fun tb => (iidTr LT T).map fun trs => tb :: (trs ++ [TX])
noncomputable def ansI (a : OblivHT.Adversary w n) (h : LHist w) : Option (Word w) :=
  idealAnswer a.input (a.next h)
theorem ideal_lk (a : OblivHT.Adversary w n) (LT : X → Trace) (TX : Trace) :
    ∀ T (h : LHist w) (P : List Trace), P.length = h.length + 1 →
      (iidTr LT T).map (fun trs => idealLookups a (fun i => (P ++ (trs ++ [TX])).getD i []) T h) =
        idealP (nxA (ansI a) LT) T h := by
  intro T
  induction T with
  | zero =>
    intro h P _
    simp only [iidTr, idealLookups, idealP, PMF.pure_map]
  | succ T ih =>
    intro h P hP
    simp only [iidTr, idealP, PMF.map_bind, PMF.map_comp]
    refine congrArg (PMF.bind (PMF.uniformOfFintype X)) (funext fun x => ?_)
    have e : ((fun trs => idealLookups a (fun i => (P ++ (trs ++ [TX])).getD i []) (T + 1) h) ∘
        fun trs => LT x :: trs) = fun trs =>
          idealLookups a (fun i => ((P ++ [LT x]) ++ (trs ++ [TX])).getD i []) T
            (nxA (ansI a) LT h x) := by
      funext trs
      simp only [Function.comp_apply, idealLookups]
      have e1 : (fun i => (P ++ ((LT x :: trs) ++ [TX])).getD i []) =
          fun i => ((P ++ [LT x]) ++ (trs ++ [TX])).getD i [] := by
        funext i; simp [List.append_assoc]
      have e2 : (P ++ ((LT x :: trs) ++ [TX])).getD (h.length + 1) [] = LT x := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        simp [hP]
      rw [e2, e1]
      rfl
    rw [e]
    exact ih _ _ (by simp [nxA, hP])
noncomputable def postX {m₁ m₂ : ℕ} (I : Fin n → Elem w) (Q : List (Option (Word w))) (tb : Trace)
    (h : LHist w) (TX : Trace) (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) :
    PMF (Option (OutcomeX w n m₁ m₂)) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind fun (σ₁ : Equiv.Perm (Fin m₁)) =>
  (PMF.uniformOfFintype (Equiv.Perm (Fin m₂))).bind fun (σ₂ : Equiv.Perm (Fin m₂)) =>
  (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun (σ : Equiv.Perm (Fin n)) =>
    some (tb, placeArr I f.1 ∘ ⇑σ₁, placeArr I f.2 ∘ ⇑σ₂, h,
      (fun i => by
        classical
        exact if Placed f.1 i ∨ Placed f.2 i then none
          else unvisited I Q i) ∘ ⇑σ,
      TX)
theorem bind_congr_supp {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    rw [ha, zero_mul, zero_mul]
def condQ {Ans : Type} (LT : X → Trace) (O : Word w → X) (Q : List (Option (Word w)))
    (h : List (Ans × Trace)) : Prop :=
  ∀ (i : ℕ) (d : Word w), Q[i]? = some (some d) → ∀ e : Ans × Trace, e ∈ h[i]? → LT (O d) = e.2
omit iXf iXn in
theorem cond_iff (a : OblivHT.Adversary w n) (LT : X → Trace) (O : Word w → X) (h : LHist w) :
    OblivRAMLib2.SecXCond.cond a.next LT O [] h ↔ condQ LT O (queried a h) h := by
  unfold OblivRAMLib2.SecXCond.cond condQ queried
  constructor
  · intro hc i d hq e he
    have hi : i < h.length := by
      by_contra hi
      rw [List.getElem?_eq_none (by omega)] at he; simp at he
    rw [List.getElem?_map, List.getElem?_range hi] at hq
    simp only [Option.map_some, Option.some.injEq] at hq
    exact hc i d (Nat.zero_le _) hq e he
  · intro hc i d _ hq e he
    have hi : i < h.length := by
      by_contra hi
      rw [List.getElem?_eq_none (by omega)] at he; simp at he
    refine hc i d ?_ e he
    rw [List.getElem?_map, List.getElem?_range hi]
    simp [hq]
section kernel
variable {Ω : Type} {m₁ m₂ : ℕ}
open Classical in
noncomputable def wgt (μ : PMF Ω) (G : Ω → Prop) (H : Ω → Word w → X) (tb : Ω → Trace)
    (LT : X → Trace) (Q : List (Option (Word w))) (tb₀ : Trace) (h : LHist w) (ω : Ω) : ℝ≥0∞ :=
  μ ω * (if G ω ∧ tb ω = tb₀ ∧ condQ LT (H ω) Q h then 1 else 0)
omit iXf iXn in
theorem wgt_le (μ : PMF Ω) (G : Ω → Prop) (H : Ω → Word w → X) (tb : Ω → Trace)
    (LT : X → Trace) (Q : List (Option (Word w))) (tb₀ : Trace) (h : LHist w) (ω : Ω) :
    wgt μ G H tb LT Q tb₀ h ω ≤ μ ω := by
  unfold wgt; split_ifs <;> simp
omit iXf iXn in
theorem wgt_tsum_ne_top (μ : PMF Ω) (G : Ω → Prop) (H : Ω → Word w → X) (tb : Ω → Trace)
    (LT : X → Trace) (Q : List (Option (Word w))) (tb₀ : Trace) (h : LHist w) :
    ∑' ω, wgt μ G H tb LT Q tb₀ h ω ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
    (ENNReal.tsum_le_tsum fun ω => wgt_le μ G H tb LT Q tb₀ h ω)
def fNone : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n)) := (fun _ => none, fun _ => none)
open Classical in
noncomputable def kapW (μ : PMF Ω) (G : Ω → Prop) (H : Ω → Word w → X) (tb : Ω → Trace)
    (F : Ω → PMF ((Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n)))) (LT : X → Trace)
    (Q : List (Option (Word w))) (tb₀ : Trace) (h : LHist w) :
    PMF ((Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) :=
  if hZ : ∑' ω, wgt μ G H tb LT Q tb₀ h ω = 0 then PMF.pure fNone
  else (PMF.normalize (wgt μ G H tb LT Q tb₀ h) hZ (wgt_tsum_ne_top μ G H tb LT Q tb₀ h)).bind F
noncomputable def kapG (μ : (Fin n → Elem w) → PMF Ω) (G : (Fin n → Elem w) → Ω → Prop)
    (H : (Fin n → Elem w) → Ω → Word w → X) (tb : (Fin n → Elem w) → Ω → Trace)
    (F : (Fin n → Elem w) → Ω → PMF ((Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))))
    (LT : X → Trace) : StashKernel w n m₁ m₂ :=
  fun I Q tb₀ h => kapW (μ I) (G I) (H I) (tb I) (F I) LT Q tb₀ h
def PlOK (I : Fin n → Elem w) (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) : Prop :=
  (∀ p q i, f.1 p = some i → f.1 q = some i → p = q) ∧
    (∀ p q i, f.2 p = some i → f.2 q = some i → p = q) ∧
    (∀ p q i, f.1 p = some i → f.2 q = some i → False) ∧
    (∀ p i, f.1 p = some i → (I i).isSome) ∧ (∀ p i, f.2 p = some i → (I i).isSome)
theorem kapG_ok (μ : (Fin n → Elem w) → PMF Ω) (G : (Fin n → Elem w) → Ω → Prop)
    (H : (Fin n → Elem w) → Ω → Word w → X) (tb : (Fin n → Elem w) → Ω → Trace)
    (F : (Fin n → Elem w) → Ω → PMF ((Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))))
    (LT : X → Trace) (hF : ∀ I ω, G I ω → ∀ f ∈ (F I ω).support, PlOK I f) :
    KernelOK (kapG μ G H tb F LT) := by
  intro I Q tb₀ h f hf
  suffices PlOK I f from this
  unfold kapG kapW at hf
  split_ifs at hf with hZ
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hf
    subst hf
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [fNone]
  · rw [PMF.support_bind] at hf
    simp only [Set.mem_iUnion] at hf
    obtain ⟨ω, hω, hf⟩ := hf
    rw [PMF.mem_support_iff, PMF.normalize_apply] at hω
    have hw : wgt (μ I) (G I) (H I) (tb I) LT Q tb₀ h ω ≠ 0 := fun e => hω (by rw [e, zero_mul])
    unfold wgt at hw
    split_ifs at hw with hg
    · exact hF I ω hg.1 f hf
    · simp at hw
open Classical in
theorem key_le (a : OblivHT.Adversary w n) (μ : PMF Ω) (G : Ω → Prop) (H : Ω → Word w → X)
    (tb : Ω → Trace) (F : Ω → PMF ((Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))))
    (LT : X → Trace) (Ptb : PMF Trace) (T : ℕ) (tb₀ : Trace) (h : LHist w)
    (hU : ∑' ω, μ ω * (if G ω ∧ tb ω = tb₀ then realP a.next (nxA (ansI a) LT) (H ω) T [] h
        else 0) ≤ Ptb tb₀ * idealP (nxA (ansI a) LT) T [] h)
    (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) :
    ∑' ω, μ ω * (if G ω ∧ tb ω = tb₀ then realP a.next (nxA (ansI a) LT) (H ω) T [] h * F ω f
        else 0) ≤
      Ptb tb₀ * idealP (nxA (ansI a) LT) T [] h *
        kapW μ G H tb F LT (queried a h) tb₀ h f := by
  obtain ⟨c, hc⟩ := realP_factor a.next (ansI a) LT T [] h
  set W := wgt μ G H tb LT (queried a h) tb₀ h with hW
  have e1 : ∀ ω, μ ω * (if G ω ∧ tb ω = tb₀ then realP a.next (nxA (ansI a) LT) (H ω) T [] h
      else 0) = c * W ω := by
    intro ω
    rw [hW]; unfold wgt
    rw [hc, ← cond_iff a LT (H ω) h]
    by_cases g1 : G ω ∧ tb ω = tb₀
    · by_cases g2 : OblivRAMLib2.SecXCond.cond a.next LT (H ω) [] h
      · rw [if_pos g1, if_pos g2, if_pos ⟨g1.1, g1.2, g2⟩]; ring
      · rw [if_pos g1, if_neg g2, if_neg (fun x => g2 x.2.2)]; simp
    · rw [if_neg g1, if_neg (fun x => g1 ⟨x.1, x.2.1⟩)]; simp
  have e2 : ∀ ω, μ ω * (if G ω ∧ tb ω = tb₀ then realP a.next (nxA (ansI a) LT) (H ω) T [] h *
      F ω f else 0) = c * (W ω * F ω f) := by
    intro ω
    have := e1 ω
    by_cases g1 : G ω ∧ tb ω = tb₀
    · rw [if_pos g1] at this ⊢
      rw [← mul_assoc, this]; ring
    · rw [if_neg g1] at this ⊢
      rw [mul_zero] at this ⊢
      rw [← mul_assoc, ← this, zero_mul]
  simp only [e1] at hU
  simp only [e2]
  rw [ENNReal.tsum_mul_left] at hU ⊢
  by_cases hZ : ∑' ω, W ω = 0
  · have h0 : ∀ ω, W ω = 0 := fun ω => (ENNReal.tsum_eq_zero.mp hZ) ω
    simp [h0]
  · have hk : kapW μ G H tb F LT (queried a h) tb₀ h f =
        (∑' ω, W ω)⁻¹ * ∑' ω, W ω * F ω f := by
      unfold kapW
      rw [dif_neg hZ, PMF.bind_apply]
      simp only [PMF.normalize_apply]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun ω => ?_
      ring
    rw [hk]
    have hZt : ∑' ω, W ω ≠ ⊤ := wgt_tsum_ne_top μ G H tb LT (queried a h) tb₀ h
    calc c * ∑' ω, W ω * F ω f
        = (c * ∑' ω, W ω) * ((∑' ω, W ω)⁻¹ * ∑' ω, W ω * F ω f) := by
          rw [show (c * ∑' ω, W ω) * ((∑' ω, W ω)⁻¹ * ∑' ω, W ω * F ω f) =
            c * ((∑' ω, W ω) * (∑' ω, W ω)⁻¹) * ∑' ω, W ω * F ω f by ring,
            ENNReal.mul_inv_cancel hZ hZt, mul_one]
      _ ≤ _ := by gcongr
theorem prod_apply {P R : Type} (μ₁ : PMF P) (ν : P → PMF R) (p : P) (r : R) :
    (μ₁.bind fun p => (ν p).map (Prod.mk p)) (p, r) = μ₁ p * ν p r := by
  rw [PMF.bind_apply, tsum_eq_single p]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single r]
    · simp
    · intro r' hr; simp [Ne.symm hr]
  · intro p' hp
    rw [PMF.map_apply]
    simp [Ne.symm hp]
open Classical in
theorem hU_split {P R : Type} (a : OblivHT.Adversary w n) (μ₁ : PMF P) (ν : P → PMF R)
    (G : P × R → Prop) (H : P × R → Word w → X) (tbP : P → Trace) (LT : X → Trace) (T : ℕ)
    (hp : ∀ p h, ∑' r, ν p r * (if G (p, r) then realP a.next (nxA (ansI a) LT) (H (p, r)) T [] h
        else 0) ≤ idealP (nxA (ansI a) LT) T [] h)
    (tb₀ : Trace) (h : LHist w) :
    ∑' ω, (μ₁.bind fun p => (ν p).map (Prod.mk p)) ω *
        (if G ω ∧ tbP ω.1 = tb₀ then realP a.next (nxA (ansI a) LT) (H ω) T [] h else 0) ≤
      (μ₁.map tbP) tb₀ * idealP (nxA (ansI a) LT) T [] h := by
  rw [ENNReal.tsum_prod' (f := fun ω : P × R => _), PMF.map_apply, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun p => ?_
  simp only [prod_apply]
  by_cases ht : tbP p = tb₀
  · rw [if_pos ht.symm]
    calc ∑' r, μ₁ p * ν p r * (if G (p, r) ∧ tbP p = tb₀ then
          realP a.next (nxA (ansI a) LT) (H (p, r)) T [] h else 0)
        = μ₁ p * ∑' r, ν p r * (if G (p, r) then
          realP a.next (nxA (ansI a) LT) (H (p, r)) T [] h else 0) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun r => ?_
          simp only [ht, and_true]; ring
      _ ≤ μ₁ p * idealP (nxA (ansI a) LT) T [] h := by gcongr; exact hp p h
  · rw [if_neg (fun e => ht e.symm), zero_mul]
    refine le_of_eq (ENNReal.tsum_eq_zero.mpr fun r => ?_)
    rw [if_neg (fun x => ht x.2), mul_zero]
omit iXf iXn in
theorem queried_nxA (a : OblivHT.Adversary w n) (LT : X → Trace) (h : LHist w) (x : X) :
    queried a (nxA (ansI a) LT h x) = queried a h ++ [a.next h] := by
  unfold queried nxA
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [List.take_append_of_le_length (by omega)]
  · simp
open Classical in
theorem lazy_le (a : OblivHT.Adversary w n) (hval : ∀ h k, a.next h = some k → some k ∉ queried a h)
    (LT : X → Trace) {R : Type} (ν : PMF R) (G : R → Prop) (H : R → Word w → X)
    (hH : ∀ O, ∑' r, ν r * (if G r ∧ H r = O then 1 else 0) ≤
      PMF.uniformOfFintype (Word w → X) O) (T : ℕ) (h₀ : LHist w) :
    ∑' r, ν r * (if G r then realP a.next (nxA (ansI a) LT) (H r) T [] h₀ else 0) ≤
      idealP (nxA (ansI a) LT) T [] h₀ := by
  have hl := adaptive_lazy a.next (nxA (ansI a) LT) (fun h => {d | some d ∈ queried a h})
    (fun h d hd => hval h d hd)
    (fun h x d hd => by
      simp only [Set.mem_ofPred_eq, queried_nxA] at hd ⊢
      exact List.mem_append_left _ hd)
    (fun h d hd x => by
      simp only [Set.mem_ofPred_eq, queried_nxA, hd]
      exact List.mem_append_right _ (List.mem_singleton_self _)) T []
  rw [← hl, PMF.bind_apply]
  have e : ∀ r, ν r * (if G r then realP a.next (nxA (ansI a) LT) (H r) T [] h₀ else 0) =
      ∑' O : Word w → X, ν r * (if G r ∧ H r = O then 1 else 0) *
        realP a.next (nxA (ansI a) LT) O T [] h₀ := by
    intro r
    rw [tsum_eq_single (H r) (fun O hO => by rw [if_neg (fun x => hO x.2.symm)]; simp)]
    by_cases hg : G r
    · simp [hg]
    · simp [hg]
  rw [tsum_congr e, ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun O => ?_
  rw [ENNReal.tsum_mul_right]
  gcongr
  exact hH O
end kernel
end CombX.C6Glue
end
section
set_option autoImplicit false
namespace CombX.C6Lz
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.Look CombX.Roles CombX.PreSub CombX.RoleMem CombX.C6A1 CombX.RealCloseQ CombX.Outer140 CombX.C6Unif CombX.C6Role CombX.C6HH CombX.C6Glue OblivRAMLib2.SecXCond
open scoped ENNReal
variable {w : ℕ}
section real
variable (g : BG w) (p : LkP w) (hpB : p.B = g.q.B) (βv : Fin g.q.n → Fin g.q.B)
  {A Zb Zc Tt : Type}
variable [iR1 : Fintype A] [iR2 : Nonempty A] [iR3 : AddCommGroup A]
  [iR4 : Fintype Zb] [iR5 : Nonempty Zb] [iR6 : AddCommGroup Zb]
  [iR7 : Fintype Zc] [iR8 : Nonempty Zc] [iR9 : AddCommGroup Zc]
noncomputable def nuS (law : PMF Tt) : PMF (List ℕ × Tt × Equiv.Perm (Fin g.q.n) ×
    (Word w → Fin p.B × Zb × Zc)) :=
  (CombX.Mult.seqL g.q.B g.q.nK).bind fun L => law.bind fun t =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))).bind fun π =>
      (PMF.uniformOfFintype (Word w → Fin p.B × Zb × Zc)).map fun ψ => (L, t, π, ψ)
noncomputable def HrS (φ : Tt → (Word w → A) × (Word w → Zb) × (Word w → Zc) × (Word w → Fin p.B))
    (J : Fin g.q.n → Elem w)
    (r : List ℕ × Tt × Equiv.Perm (Fin g.q.n) × (Word w → Fin p.B × Zb × Zc)) :
    Word w → A × Fin p.B × Zb × Zc :=
  HcG (idxJ J) (crsJ hpB.symm (RoJ g (βfun g βv) (βfun_lt g βv) r.2.2.1 r.1))
    (φ r.2.1).1 (φ r.2.1).2.1 (φ r.2.1).2.2.1 (φ r.2.1).2.2.2 r.2.2.2
open Classical in
theorem hH_nuS [iB : NeZero g.q.B] [iBp : NeZero p.B] {K : ℕ} (u0 : Fin g.q.n → Fin K)
    (law : PMF Tt) (φ : Tt → (Word w → A) × (Word w → Zb) × (Word w → Zc) × (Word w → Fin p.B))
    (hφ : law.map φ = PMF.uniformOfFintype _)
    (J : Fin g.q.n → Elem w) (hnK : g.q.nK ≤ g.q.n) (O : Word w → A × Fin p.B × Zb × Zc) :
    ∑' r, (nuS g p (Zb := Zb) (Zc := Zc) law) r *
        (if GdL g (βv, r.1, u0) ∧ HrS g p hpB βv φ J r = O then 1 else 0) ≤
      PMF.uniformOfFintype (Word w → A × Fin p.B × Zb × Zc) O := by
  unfold nuS
  simp only [tsum_bind, C6Role.tsum_map]
  exact hH_real g p hpB βv u0 law φ hφ J hnK O
open Classical in
theorem hp_real [iB : NeZero g.q.B] [iBp : NeZero p.B] {K : ℕ} (u0 : Fin g.q.n → Fin K)
    (law : PMF Tt) (φ : Tt → (Word w → A) × (Word w → Zb) × (Word w → Zc) × (Word w → Fin p.B))
    (hφ : law.map φ = PMF.uniformOfFintype _) (hnK : g.q.nK ≤ g.q.n)
    (adv : OblivHT.Adversary w g.q.n)
    (hval : ∀ h k, adv.next h = some k → some k ∉ queried adv h)
    (LT : A × Fin p.B × Zb × Zc → Trace) (T : ℕ) (h₀ : LHist w) :
    ∑' r, (nuS g p (Zb := Zb) (Zc := Zc) law) r * (if GdL g (βv, r.1, u0) then
        realP adv.next (nxA (ansI adv) LT) (HrS g p hpB βv φ adv.input r) T [] h₀ else 0) ≤
      idealP (nxA (ansI adv) LT) T [] h₀ :=
  lazy_le adv hval LT (nuS g p law) (fun r => GdL g (βv, r.1, u0)) (HrS g p hpB βv φ adv.input)
    (fun O => by convert hH_nuS g p hpB βv u0 law φ hφ adv.input hnK O) T h₀
end real
end CombX.C6Lz
end
section
set_option autoImplicit false
namespace CombX.C6GlueA
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.SecXCond CombX.C6Glue
open scoped ENNReal
variable {w n : ℕ} {X : Type} [iXf : Fintype X] [iXn : Nonempty X] {Ω : Type} {m₁ m₂ : ℕ}
omit iXf iXn in
open Classical in
theorem spread {Z : Type} (M : PMF Ω) (G : Ω → Prop) (tb : Ω → Trace) (P : Ω → PMF (LHist w))
    (K : Ω → Trace → LHist w → PMF Z) (z : Z) :
    ∑' ω, M ω * (if G ω then ((P ω).bind (K ω (tb ω))) z else 0) =
      ∑' (tb₀ : Trace) (h : LHist w), ∑' ω, M ω *
        (if G ω ∧ tb ω = tb₀ then P ω h * K ω tb₀ h z else 0) := by
  have eA : ∀ ω, M ω * (if G ω then ((P ω).bind (K ω (tb ω))) z else 0) =
      ∑' (tb₀ : Trace) (h : LHist w), M ω *
        (if G ω ∧ tb ω = tb₀ then P ω h * K ω tb₀ h z else 0) := by
    intro ω
    rw [tsum_eq_single (tb ω) (fun tb₀ hne => by
      refine ENNReal.tsum_eq_zero.mpr fun h => ?_
      rw [if_neg (fun x => hne x.2.symm)]; simp)]
    simp only [and_true]
    by_cases hg : G ω
    · simp only [if_pos hg, PMF.bind_apply]
      rw [← ENNReal.tsum_mul_left]
    · simp only [if_neg hg, mul_zero, tsum_zero]
  rw [tsum_congr eA, ENNReal.tsum_comm]
  refine tsum_congr fun tb₀ => ?_
  rw [ENNReal.tsum_comm]
end CombX.C6GlueA
end
section
set_option autoImplicit false
namespace CombX.C6W
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.JunkB CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost CombX.C6Mass CombX.C6Orun CombX.C6LkInst CombX.C6Lazy OblivRAMLib2.SecXCond CombX.SpecS CombX.C6Clip CombX.C6Data CombX.C6Ans CombX.C6Count
open OblivCircuit (Rec readRecs Circuit)
open OblivCircuit (uprob)
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6Lz
open scoped ENNReal
variable {w : ℕ}
theorem bind_swap3 {α β γ δ : Type} (p1 : PMF α) (p2 : PMF β) (Q : α → PMF γ) (Q0 : PMF γ)
    (K : α → β → γ → PMF δ) (hQ : ∀ a ∈ p1.support, Q a = Q0) :
    (p1.bind fun a => p2.bind fun b => (Q a).bind (K a b)) =
      Q0.bind fun c => p1.bind fun a => p2.bind fun b => K a b c := by
  rw [bind_congr_on p1 _ (fun a => p2.bind fun b => Q0.bind (K a b)) fun a ha => by rw [hQ a ha]]
  simp_rw [PMF.bind_comm p2 Q0]
  rw [PMF.bind_comm]
theorem ah_ansI {n : ℕ} (adv : OblivHT.Adversary w n) :
    AH adv (fun k => idealAnswer adv.input (some k)) = ansI adv := by
  funext h
  unfold AH ansI
  cases adv.next h <;> rfl
open Classical in
theorem rearr {Bv Lt U Tt Pp Cc Ψ Z : Type} (PB : PMF Bv) (PL : PMF Lt) (PU : PMF U) (PT : PMF Tt)
    (PP : PMF Pp) (PC : PMF Cc) (PΨ : PMF Ψ) (G : Bv × Lt × U → Prop)
    (Y : Bv × Lt × U → Tt → Pp → Cc → Ψ → PMF Z) (u0 : U)
    (hG : ∀ b l u, G (b, l, u) ↔ G (b, l, u0)) (hY : ∀ b l u, Y (b, l, u) = Y (b, l, u0)) (z : Z) :
    ∑' a, (PB.bind fun b => PL.bind fun l => PU.map fun u => (b, l, u)) a *
        (if G a then (PT.bind fun t => PP.bind fun π => PC.bind fun c => PΨ.bind fun ψ =>
          Y a t π c ψ) z else 0) =
      ∑' ω, ((PB.bind fun b => PC.map (Prod.mk b)).bind fun p =>
          (PL.bind fun l => PT.bind fun t => PP.bind fun π => PΨ.map fun ψ => (l, t, π, ψ)).map
            (Prod.mk p)) ω *
        (if G (ω.1.1, ω.2.1, u0) then
          (Y (ω.1.1, ω.2.1, u0) ω.2.2.1 ω.2.2.2.1 ω.1.2 ω.2.2.2.2) z else 0) := by
  simp only [CombX.C6HH.tsum_bind, CombX.C6Role.tsum_map]
  refine tsum_congr fun b => ?_
  congr 1
  have eU : ∀ l, ∑' u, PU u * (if G (b, l, u) then (PT.bind fun t => PP.bind fun π =>
      PC.bind fun c => PΨ.bind fun ψ => Y (b, l, u) t π c ψ) z else 0) =
      (if G (b, l, u0) then (PT.bind fun t => PP.bind fun π =>
        PC.bind fun c => PΨ.bind fun ψ => Y (b, l, u0) t π c ψ) z else 0) := by
    intro l
    simp only [hG b l, hY b l]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp only [eU]
  have eI : ∀ l, (if G (b, l, u0) then (PT.bind fun t => PP.bind fun π =>
      PC.bind fun c => PΨ.bind fun ψ => Y (b, l, u0) t π c ψ) z else 0) =
      ∑' t, PT t * ∑' π, PP π * ∑' c, PC c * ∑' ψ, PΨ ψ *
        (if G (b, l, u0) then (Y (b, l, u0) t π c ψ) z else 0) := by
    intro l
    by_cases hg : G (b, l, u0)
    · simp only [if_pos hg, PMF.bind_apply]
    · simp only [if_neg hg, mul_zero, tsum_zero]
  simp only [eI, ← ENNReal.tsum_mul_left]
  conv_rhs => rw [ENNReal.tsum_comm]
  refine tsum_congr fun l => ?_
  conv_rhs => rw [ENNReal.tsum_comm]
  refine tsum_congr fun t => ?_
  conv_rhs => rw [ENNReal.tsum_comm]
  refine tsum_congr fun π => tsum_congr fun c => tsum_congr fun ψ => ?_
  ring
section outer
variable (o : OG w)
  {L m : ℕ} {jP' jB jC' : ℕ} {Z₁ : Type}
  {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teP' teB teC' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {LTB : SmallX.Bins jB → Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  {κE₁ : (Fin L → Bool) → PMF Z₁} {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
noncomputable def tailW (adv : OblivHT.Adversary w o.e.g.q.n) (hpB : o.p.B = o.e.g.q.B)
    (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    {K : ℕ} (a : Lat o.e.g K) (O' : Oracle w) (π : Equiv.Perm (Fin o.e.g.q.n))
    (τP bP τB bB τC bC : ℕ) {jP jC : ℕ} {Λ : Type} [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (cs : List (BCo Λ m)) (h : LHist w) :
    PMF (Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m)) :=
  (OblivRAMLib2.SecXComb.idealL o.e.g.m (StPof o.e.g (βfun o.e.g a.1) adv.input a.2.1
      (clipF o.e.g.m StP) (HP := fun O => O ∘ tagF τP bP) O' π)).bind fun A1 =>
    (OblivRAMLib2.SecXComb.idealL o.e.g.m (StCof o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1)
        adv.input a.2.1 stp (clipF o.e.g.m StC) (HB := fun O => O ∘ tagF τB bB)
        (HC := fun O => O ∘ tagF τC bC) O' π cs)).bind fun A2 =>
      tailR o (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
        (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι (trS o.e.g tbP tb cs)
        (placeArr (pIn o.e.g (βfun o.e.g a.1) adv.input a.2.1 π) A1)
        (placeArr (ICof o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1 stp
          (HB := fun O => O ∘ tagF τB bB) O' π cs) A2)
        (LBof o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1 lay
          (HB := fun O => O ∘ tagF τB bB) O' π cs)
        (sFH o.p adv (sig0 o.e.g o.p hpB (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1
              (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
              (HC := fun O => O ∘ tagF τC bC) (clipF o.e.g.m StP) stp (clipF o.e.g.m StC)
              O' π cs) h, h)
noncomputable def Ot (jP τP bP τB bB jC τC bC : ℕ)
    (t : (Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) × (Word w → Fin (2 ^ jB) × Fin (2 ^ jB)) ×
      (Word w → Fin (2 ^ jC) × Fin (2 ^ jC)) × (Word w → Fin o.p.B)) : Oracle w :=
  lift4 (h4 o.p jP τP bP jB τB bB jC τC bC) id t
noncomputable def phiW (jP τP bP τB bB jC τC bC : ℕ)
    (t : (Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) × (Word w → Fin (2 ^ jB) × Fin (2 ^ jB)) ×
      (Word w → Fin (2 ^ jC) × Fin (2 ^ jC)) × (Word w → Fin o.p.B)) :
    (Word w → Fin (2 ^ jP') × Fin (2 ^ jP')) × (Word w → SmallX.Bins jB) ×
      (Word w → Fin (2 ^ jC') × Fin (2 ^ jC')) × (Word w → Fin o.p.B) :=
  (HPf (Ot o jP τP bP τB bB jC τC bC t), HBf (Ot o jP τP bP τB bB jC τC bC t),
    HCf (Ot o jP τP bP τB bB jC τC bC t), t.2.2.2)
noncomputable def muW [iB : NeZero o.e.g.q.B] (jP jC : ℕ) [iBp : NeZero o.p.B]
    (Λ : Type) [iF : Fintype Λ] [iN : Nonempty Λ] (ν : PMF Trace) :
    PMF (((Fin o.e.g.q.n → Fin o.e.g.q.B) × List (BCo Λ m)) ×
      (List ℕ × ((Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) × (Word w → Fin (2 ^ jB) × Fin (2 ^ jB)) ×
        (Word w → Fin (2 ^ jC) × Fin (2 ^ jC)) × (Word w → Fin o.p.B)) ×
        Equiv.Perm (Fin o.e.g.q.n) × (Word w → YH o.p jB jC'))) :=
  ((PMF.uniformOfFintype (Fin o.e.g.q.n → Fin o.e.g.q.B)).bind fun b =>
      (lpL (ρB (Λ := Λ) (m := m) ν) o.e.g.q.B).map (Prod.mk b)).bind fun p =>
    (nuS o.e.g o.p (Zb := SmallX.Bins jB) (Zc := Fin (2 ^ jC') × Fin (2 ^ jC'))
      (law4 (w := w) jP jB jC o.p.B)).map (Prod.mk p)
noncomputable def mu1W [iB : NeZero o.e.g.q.B] (Λ : Type) [iF : Fintype Λ] [iN : Nonempty Λ]
    (ν : PMF Trace) : PMF ((Fin o.e.g.q.n → Fin o.e.g.q.B) × List (BCo Λ m)) :=
  (PMF.uniformOfFintype (Fin o.e.g.q.n → Fin o.e.g.q.B)).bind fun b =>
    (lpL (ρB (Λ := Λ) (m := m) ν) o.e.g.q.B).map (Prod.mk b)
noncomputable def tbW {Λ : Type} (tbP tb : Trace)
    (p : (Fin o.e.g.q.n → Fin o.e.g.q.B) × List (BCo Λ m)) : Trace :=
  trAll o.e.g.q (βfun o.e.g p.1) ++ trS o.e.g tbP tb p.2
noncomputable def PtbW [iB : NeZero o.e.g.q.B] (Λ : Type) [iF : Fintype Λ] [iN : Nonempty Λ]
    (ν : PMF Trace) (tbP tb : Trace) : PMF Trace :=
  (mu1W o (m := m) Λ ν).map (tbW o tbP tb)
open Classical in
theorem hU_world (adv : OblivHT.Adversary w o.e.g.q.n)
    (hval : ∀ h k, adv.next h = some k → some k ∉ queried adv h) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iBp : NeZero o.p.B] (hpB : o.p.B = o.e.g.q.B)
    (τP bP τB bB τC bC jP jC : ℕ) (Λ : Type) [iF : Fintype Λ] [iN : Nonempty Λ]
    (ν : PMF Trace) (tbP tb : Trace) (u0 : Fin o.e.g.q.n → Fin K)
    (hφ : (law4 (w := w) jP jB jC o.p.B).map
        (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC) =
      PMF.uniformOfFintype _)
    (hnK : o.e.g.q.nK ≤ o.e.g.q.n) (tb₀ : Trace) (h : LHist w) :
    ∑' ω, (muW o (m := m) (jB := jB) (jC' := jC') jP jC Λ ν) ω *
        (if GdL o.e.g (ω.1.1, ω.2.1, u0) ∧ tbW o tbP tb ω.1 = tb₀ then
          realP adv.next (nxA (ansI adv) (LTH o.p LTP' LTB LTC'))
            (HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf)
              jP τP bP τB bB jC τC bC) adv.input ω.2) T [] h else 0) ≤
      (PtbW o (m := m) Λ ν tbP tb) tb₀ * idealP (nxA (ansI adv) (LTH o.p LTP' LTB LTC')) T [] h :=
  hU_split adv (mu1W o (m := m) Λ ν)
    (fun _ => nuS o.e.g o.p (Zb := SmallX.Bins jB) (Zc := Fin (2 ^ jC') × Fin (2 ^ jC'))
      (law4 (w := w) jP jB jC o.p.B))
    (fun ω => GdL o.e.g (ω.1.1, ω.2.1, u0))
    (fun ω => HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf)
      jP τP bP τB bB jC τC bC) adv.input ω.2)
    (tbW o tbP tb) (LTH o.p LTP' LTB LTC') T
    (fun p h₀ => hp_real o.e.g o.p hpB p.1 u0 _ _ hφ hnK adv hval _ T h₀) tb₀ h
end outer
end CombX.C6W
end
section
set_option autoImplicit false
namespace CombX.C6E
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.SecXCond CombX.C6Glue CombX.C6GlueA
open scoped ENNReal
variable {w n : ℕ} {X : Type} [iXf : Fintype X] [iXn : Nonempty X] {Ω : Type} {m₁ m₂ : ℕ}
noncomputable def postG (tb : Trace) (S1 : Fin m₁ → Elem w) (S2 : Fin m₂ → Elem w) (h : LHist w)
    (Ex : PMF (Fin n → Elem w)) (TX : Trace) : PMF (Option (OutcomeX w n m₁ m₂)) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind fun (σ₁ : Equiv.Perm (Fin m₁)) =>
  (PMF.uniformOfFintype (Equiv.Perm (Fin m₂))).bind fun (σ₂ : Equiv.Perm (Fin m₂)) =>
  Ex.map fun e => some (tb, S1 ∘ ⇑σ₁, S2 ∘ ⇑σ₂, h, e, TX)
noncomputable def maskX (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) : Fin n → Elem w :=
  fun i => by
    classical
    exact if Placed f.1 i ∨ Placed f.2 i then none
      else unvisited I Q i
noncomputable def exI (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) : PMF (Fin n → Elem w) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun (σ : Equiv.Perm (Fin n)) => maskX I Q f ∘ ⇑σ
theorem postX_eq (I : Fin n → Elem w) (Q : List (Option (Word w))) (tb : Trace) (h : LHist w)
    (TX : Trace) (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) :
    postX I Q tb h TX f = postG tb (placeArr I f.1) (placeArr I f.2) h (exI I Q f) TX := by
  unfold postX postG exI
  simp only [PMF.map_comp]
  rfl
theorem postG_bind (tb : Trace) (S1 : Fin m₁ → Elem w) (S2 : Fin m₂ → Elem w) (h : LHist w)
    (Ex : PMF (Fin n → Elem w)) (TX : Trace) :
    postG tb S1 S2 h Ex TX = Ex.bind fun e => postG tb S1 S2 h (PMF.pure e) TX := by
  unfold postG
  simp only [PMF.pure_map]
  simp only [← PMF.bind_pure_comp]
  rw [PMF.bind_comm Ex]
  refine congrArg _ (funext fun σ₁ => ?_)
  rw [PMF.bind_comm Ex]
  rfl
open Classical in
theorem lhs_form (μ : PMF Ω) (G : Ω → Prop) (tb : Ω → Trace) (tb₀ : Trace) (R : Ω → ℝ≥0∞)
    (fW : Ω → (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) (I : Fin n → Elem w)
    (h : LHist w) (TX : Trace) (Ex : Ω → PMF (Fin n → Elem w)) (z : Option (OutcomeX w n m₁ m₂)) :
    ∑' ω, μ ω * (if G ω ∧ tb ω = tb₀ then
        R ω * (postG tb₀ (placeArr I (fW ω).1) (placeArr I (fW ω).2) h (Ex ω) TX) z else 0) =
      ∑' (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) (e : Fin n → Elem w),
        (postG tb₀ (placeArr I f.1) (placeArr I f.2) h (PMF.pure e) TX) z *
          ∑' ω, μ ω * (if G ω ∧ tb ω = tb₀ ∧ fW ω = f then R ω * Ex ω e else 0) := by
  simp only [← ENNReal.tsum_mul_left]
  conv_rhs => enter [1, f]; rw [ENNReal.tsum_comm]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun ω => ?_
  rw [tsum_eq_single (fW ω) (fun f hf => ENNReal.tsum_eq_zero.mpr fun e => by
    rw [if_neg (fun x => hf x.2.2.symm)]; simp)]
  by_cases hg : G ω ∧ tb ω = tb₀
  · rw [if_pos hg, postG_bind, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun e => ?_
    rw [if_pos ⟨hg.1, hg.2, rfl⟩]
    ring
  · rw [if_neg hg, mul_zero]
    refine (ENNReal.tsum_eq_zero.mpr fun e => ?_).symm
    rw [if_neg (fun x => hg ⟨x.1, x.2.1⟩)]; simp
end CombX.C6E
end
section
set_option autoImplicit false
namespace CombX.C6WE
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.JunkB CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost CombX.C6Mass CombX.C6Orun CombX.C6LkInst CombX.C6Lazy OblivRAMLib2.SecXCond CombX.SpecS CombX.C6Clip CombX.C6Data CombX.C6Ans CombX.C6Count
open OblivCircuit (Rec readRecs Circuit)
open OblivCircuit (uprob)
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6Lz
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6Lz CombX.C6W CombX.C6E
open scoped ENNReal
variable {w : ℕ}
noncomputable def idxE {n N : ℕ} (J : Fin n → Elem w) (S : Fin N → Elem w) (q : Fin N) :
    Option (Fin n) := by
  classical
  exact if hq : ∃ i, (S q).isSome ∧ J i = S q then some (Classical.choose hq) else none
noncomputable def relF {n N m : ℕ} (J : Fin n → Elem w) (S : Fin N → Elem w)
    (A : Fin m → Option (Fin N)) : Fin m → Option (Fin n) :=
  fun p => (A p).bind (idxE J S)
theorem placeArr_relF {n N m : ℕ} (J : Fin n → Elem w) (S : Fin N → Elem w)
    (A : Fin m → Option (Fin N)) (hS : ∀ q kv, S q = some kv → ∃ i, J i = some kv) :
    placeArr J (relF J S A) = placeArr S A := by
  funext p
  unfold placeArr relF
  rcases hA : A p with _ | q
  · rfl
  · simp only [Option.bind_some]
    rcases hq : S q with _ | kv
    · have : idxE J S q = none := by
        unfold idxE
        rw [dif_neg]
        rintro ⟨i, hi, -⟩
        rw [hq] at hi; exact absurd hi (by simp)
      rw [this]
    · obtain ⟨i, hi⟩ := hS q kv hq
      have hex : ∃ i, (S q).isSome ∧ J i = S q := ⟨i, by rw [hq]; rfl, by rw [hi, hq]⟩
      have : idxE J S q = some (Classical.choose hex) := by
        unfold idxE; rw [dif_pos hex]
      rw [this]
      simp only
      rw [(Classical.choose_spec hex).2, hq]
section outer
variable (o : OG w)
  {L m : ℕ} {jP' jB jC' : ℕ} {Z₁ : Type}
  {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teP' teB teC' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {LTB : SmallX.Bins jB → Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  {κE₁ : (Fin L → Bool) → PMF Z₁} {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
noncomputable def ExR (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (ℓ' : Fin o.e.g.q.B → Fin L → Option (Fin o.e.g.q.μ))
    (y : StH (w := w) o.p (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.μ (o.e.g.q.B * m) × LHist w) :
    PMF (Fin o.e.g.q.n → Elem w) :=
  (CombX.PiF.piF o.e.g.q.B fun u =>
      κE₁ (SmallX.marks ((fun u => ℓ' (Fin.cast hpB u)) (Fin.cast hpB.symm u))
        (y.1.2.1 (Fin.cast hpB.symm u)))).bind fun z =>
    (PMF.uniformOfFintype (RDLoop.cRD w o.e.g.q.n).Tape).map fun u =>
      (fun i => decElem (OptShuffle.output (RDLoop.cRD w o.e.g.q.n) u
        (yD o.e hn (DX (θ' := θ₁) o.e hpB (fun u => ℓ' (Fin.cast hpB u)) ι y.1 z)) i))
theorem tailR_eq (tpre : Trace) (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (tr : Trace) (S1 S2 : Fin o.e.g.m → Elem w) (ℓ' : Fin o.e.g.q.B → Fin L → Option (Fin o.e.g.q.μ))
    (y : StH (w := w) o.p (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.μ (o.e.g.q.B * m) × LHist w) :
    tailR o (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) tpre hpB hn ι tr
        S1 S2 ℓ' y =
      (ExR o (κE₁ := κE₁) (θ₁ := θ₁) hpB hn ι ℓ' y).map fun e =>
        some (tpre ++ tr, S1, S2, y.2, e, TX o.e teP' teB teC') := by
  unfold tailR ExR
  rw [PMF.map_bind]
  simp only [PMF.map_comp]
  rfl
open Classical in
theorem tailW_postG (adv : OblivHT.Adversary w o.e.g.q.n) (hpB : o.p.B = o.e.g.q.B)
    (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    {K : ℕ} (a : Lat o.e.g K) (O' : Oracle w) (π : Equiv.Perm (Fin o.e.g.q.n))
    (τP bP τB bB τC bC : ℕ) {jP jC : ℕ} {Λ : Type} [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (cs : List (BCo Λ m)) (h : LHist w) :
    tailW o (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) adv hpB hn ι a O' π
        τP bP τB bB τC bC StP lay stp StC tbP tb cs h =
      postG (tbW o tbP tb (a.1, cs))
        (placeArr adv.input (relF adv.input (pIn o.e.g (βfun o.e.g a.1) adv.input a.2.1 π)
          (OblivRAMLib2.SecXComb.canon o.e.g.m (StPof o.e.g (βfun o.e.g a.1) adv.input a.2.1
            (clipF o.e.g.m StP) (HP := fun O => O ∘ tagF τP bP) O' π))))
        (placeArr adv.input (relF adv.input (ICof o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1)
            adv.input a.2.1 stp (HB := fun O => O ∘ tagF τB bB) O' π cs)
          (OblivRAMLib2.SecXComb.canon o.e.g.m (StCof o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1)
            adv.input a.2.1 stp (clipF o.e.g.m StC) (HB := fun O => O ∘ tagF τB bB)
            (HC := fun O => O ∘ tagF τC bC) O' π cs))))
        h
        (ExR o (κE₁ := κE₁) (θ₁ := θ₁) hpB hn ι
          (LBof o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1 lay
            (HB := fun O => O ∘ tagF τB bB) O' π cs)
          (sFH o.p adv (sig0 o.e.g o.p hpB (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1
              (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
              (HC := fun O => O ∘ tagF τC bC) (clipF o.e.g.m StP) stp (clipF o.e.g.m StC)
              O' π cs) h, h))
        (TX o.e teP' teB teC') := by
  rw [placeArr_relF _ _ _ (fun q kv hq =>
      ⟨_, (pIn_some o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1 π q kv hq).1⟩),
    placeArr_relF _ _ _ (fun q kv hq => by
      obtain ⟨i, -, -, hi⟩ := ICof_some o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1
        stp (HB := fun O => O ∘ tagF τB bB) O' π cs q kv hq
      exact ⟨i, hi⟩)]
  unfold tailW postG OblivRAMLib2.SecXComb.idealL
  simp only [PMF.bind_map, tailR_eq]
  rfl
end outer
end CombX.C6WE
end
section
set_option autoImplicit false
namespace CombX.C6L3
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.JunkB CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost CombX.C6Mass CombX.C6Orun CombX.C6LkInst CombX.C6Lazy OblivRAMLib2.SecXCond CombX.SpecS CombX.C6Clip CombX.C6Data CombX.C6Ans CombX.C6Count
open OblivCircuit (Rec readRecs Circuit)
open OblivCircuit (uprob)
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6Lz
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6Lz CombX.C6W CombX.C6E
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6GlueA CombX.C6Lz CombX.C6W CombX.C6E CombX.C6WE
open scoped ENNReal
variable {w : ℕ}
section outer
variable (o : OG w)
  {L m : ℕ} {jP' jB jC' : ℕ} {Z₁ : Type}
  {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teP' teB teC' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {LTB : SmallX.Bins jB → Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  {κE₁ : (Fin L → Bool) → PMF Z₁} {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
abbrev OmW (jP jC : ℕ) (Λ : Type) :=
  ((Fin o.e.g.q.n → Fin o.e.g.q.B) × List (BCo Λ m)) ×
    (List ℕ × ((Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) × (Word w → Fin (2 ^ jB) × Fin (2 ^ jB)) ×
        (Word w → Fin (2 ^ jC) × Fin (2 ^ jC)) × (Word w → Fin o.p.B)) ×
      Equiv.Perm (Fin o.e.g.q.n) × (Word w → YH o.p jB jC'))
noncomputable def fW (τP bP τB bB τC bC jP jC : ℕ) {Λ : Type} [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (J : Fin o.e.g.q.n → Elem w) (ω : OmW o (jB := jB) (jC' := jC') (m := m) jP jC Λ) :
    (Fin o.e.g.m → Option (Fin o.e.g.q.n)) × (Fin o.e.g.m → Option (Fin o.e.g.q.n)) :=
  (relF J (pIn o.e.g (βfun o.e.g ω.1.1) J ω.2.1 ω.2.2.2.1)
      (OblivRAMLib2.SecXComb.canon o.e.g.m (StPof o.e.g (βfun o.e.g ω.1.1) J ω.2.1
        (clipF o.e.g.m StP) (HP := fun O => O ∘ tagF τP bP)
        (Ot o jP τP bP τB bB jC τC bC ω.2.2.1) ω.2.2.2.1)),
    relF J (ICof o.e.g (βfun o.e.g ω.1.1) (βfun_lt o.e.g ω.1.1) J ω.2.1 stp
        (HB := fun O => O ∘ tagF τB bB) (Ot o jP τP bP τB bB jC τC bC ω.2.2.1) ω.2.2.2.1 ω.1.2)
      (OblivRAMLib2.SecXComb.canon o.e.g.m (StCof o.e.g (βfun o.e.g ω.1.1) (βfun_lt o.e.g ω.1.1)
        J ω.2.1 stp (clipF o.e.g.m StC) (HB := fun O => O ∘ tagF τB bB)
        (HC := fun O => O ∘ tagF τC bC) (Ot o jP τP bP τB bB jC τC bC ω.2.2.1) ω.2.2.2.1 ω.1.2)))
noncomputable def ExW (adv : OblivHT.Adversary w o.e.g.q.n) (hpB : o.p.B = o.e.g.q.B)
    (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (τP bP τB bB τC bC jP jC : ℕ) {Λ : Type} [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (ω : OmW o (jB := jB) (jC' := jC') (m := m) jP jC Λ) (h : LHist w) :
    PMF (Fin o.e.g.q.n → Elem w) :=
  ExR o (κE₁ := κE₁) (θ₁ := θ₁) hpB hn ι
    (LBof o.e.g (βfun o.e.g ω.1.1) (βfun_lt o.e.g ω.1.1) adv.input ω.2.1 lay
      (HB := fun O => O ∘ tagF τB bB) (Ot o jP τP bP τB bB jC τC bC ω.2.2.1) ω.2.2.2.1 ω.1.2)
    (sFH o.p adv (sig0 o.e.g o.p hpB (βfun o.e.g ω.1.1) (βfun_lt o.e.g ω.1.1) adv.input ω.2.1
        (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
        (HC := fun O => O ∘ tagF τC bC) (clipF o.e.g.m StP) stp (clipF o.e.g.m StC)
        (Ot o jP τP bP τB bB jC τC bC ω.2.2.1) ω.2.2.2.1 ω.1.2) h, h)
end outer
end CombX.C6L3
end
section
set_option autoImplicit false
namespace CombX.C6X
open OblivRAM OblivHT OblivHT2 CombX.C6E CombX.RDUnif CombX.RDLoop CombX.FictRD
open scoped ENNReal
variable {w n : ℕ}
theorem unifFS_map {α β : Type} [DecidableEq β] (H : Finset α) (hH : H.Nonempty) (e : α ≃ β) :
    (PMF.uniformOfFinset H hH).map e =
      PMF.uniformOfFinset (H.map e.toEmbedding) (hH.map) := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) (fun a ha => by
    rw [if_neg (fun hb => ha (by rw [hb]; simp))])]
  rw [if_pos (by simp), PMF.uniformOfFinset_apply, PMF.uniformOfFinset_apply, Finset.card_map]
  have : b ∈ H.map e.toEmbedding ↔ e.symm b ∈ H := by
    simp only [Finset.mem_map_equiv]
  by_cases hb : e.symm b ∈ H
  · rw [if_pos hb, if_pos (this.mpr hb)]
  · rw [if_neg hb, if_neg (fun h => hb (this.mp h))]
theorem avg_act {Ω α Γ : Type} (M : Ω → ℝ≥0∞) (Ex : Ω → PMF α) (Y : PMF α) (e : α)
    (H : Finset Γ) (hH : H.Nonempty) (g : Γ → Ω ≃ Ω)
    (hM : ∀ γ ∈ H, ∀ ω, M (g γ ω) = M ω)
    (hY : ∀ ω, M ω ≠ 0 → (PMF.uniformOfFinset H hH).bind (fun γ => Ex (g γ ω)) = Y) :
    ∑' ω, M ω * Ex ω e = ∑' ω, M ω * Y e := by
  set S := ∑' ω, M ω * Ex ω e with hS
  have key : ∀ γ ∈ H, ∑' ω, M ω * Ex (g γ ω) e = S := by
    intro γ hγ
    rw [hS, ← (g γ).tsum_eq (fun ω => M ω * Ex ω e)]
    refine tsum_congr fun ω => ?_
    rw [hM γ hγ ω]
  have e1 : ∀ ω, M ω * Y e = M ω * ((PMF.uniformOfFinset H hH).bind (fun γ => Ex (g γ ω))) e := by
    intro ω
    by_cases h0 : M ω = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [hY ω h0]
  rw [tsum_congr e1]
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  have e2 : ∀ γ, ∑' ω, M ω * ((PMF.uniformOfFinset H hH) γ * Ex (g γ ω) e) =
      (PMF.uniformOfFinset H hH) γ * S := by
    intro γ
    by_cases hγ : γ ∈ H
    · rw [← key γ hγ, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun ω => ?_
      ring
    · rw [PMF.uniformOfFinset_apply_of_notMem hH hγ]
      simp
  rw [tsum_congr e2, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
open Classical in
noncomputable def SymU (U : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun γ => ∀ i, i ∉ U → γ i = i
theorem mem_SymU (U : Finset (Fin n)) (γ : Equiv.Perm (Fin n)) :
    γ ∈ SymU U ↔ ∀ i, i ∉ U → γ i = i := by
  classical
  unfold SymU; simp
theorem SymU_ne (U : Finset (Fin n)) : (SymU U).Nonempty :=
  ⟨1, (mem_SymU U 1).mpr fun _ _ => rfl⟩
def conjE (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun γ := τ⁻¹ * γ * τ
  invFun ρ := τ * ρ * τ⁻¹
  left_inv γ := by simp only; group
  right_inv ρ := by simp only; group
noncomputable def rdDec (x : Fin n → OblivCircuit.Rec w 3) : PMF (Fin n → Elem w) :=
  (PMF.uniformOfFintype (cRD w n).Tape).map fun u i =>
    decElem (OptShuffle.output (cRD w n) u x i)
theorem rd_relab (hw : 1 ≤ w) (hn : n < 2 ^ w) (x0 : Fin n → Elem w) (U : Finset (Fin n))
    (hU : ∀ i, i ∉ U → x0 i = none) (τ : Equiv.Perm (Fin n)) :
    (PMF.uniformOfFinset (SymU U) (SymU_ne U)).bind
        (fun γ => rdDec (fun p => encElem (x0 (γ (τ p))))) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun (σ : Equiv.Perm (Fin n)) => x0 ∘ ⇑σ := by
  classical
  set x : Fin n → OblivCircuit.Rec w 3 := fun p => encElem (x0 (τ p)) with hx
  set H' := (SymU U).map (conjE τ).toEmbedding with hH'
  have hH'ne : H'.Nonempty := (SymU_ne U).map
  have hmem : ∀ ρ, ρ ∈ H' ↔ ∀ p, τ p ∉ U → ρ p = p := by
    intro ρ
    rw [hH', Finset.mem_map_equiv, mem_SymU]
    constructor
    · intro h p hp
      have := h (τ p) hp
      simp only [conjE, Equiv.coe_fn_symm_mk, Equiv.Perm.coe_mul, Function.comp_apply] at this
      have h2 := congrArg τ.symm this
      simpa [Equiv.Perm.inv_def] using h2
    · intro h i hi
      simp only [conjE, Equiv.coe_fn_symm_mk, Equiv.Perm.coe_mul, Function.comp_apply]
      have := h (τ⁻¹ i) (by simpa using hi)
      rw [this]; simp
  have eL : (PMF.uniformOfFinset (SymU U) (SymU_ne U)).bind
        (fun γ => rdDec (fun p => encElem (x0 (γ (τ p))))) =
      (PMF.uniformOfFinset H' hH'ne).bind fun ρ => rdDec (x ∘ ⇑ρ) := by
    have hu : PMF.uniformOfFinset H' hH'ne =
        (PMF.uniformOfFinset (SymU U) (SymU_ne U)).map (conjE τ) :=
      (unifFS_map (SymU U) (SymU_ne U) (conjE τ)).symm
    rw [hu, PMF.bind_map]
    congr 1
    funext γ
    simp only [Function.comp_apply, hx, conjE, Equiv.coe_fn_mk, Equiv.Perm.coe_mul]
    congr 1
    funext p
    simp
  rw [eL]
  have hdum : ∀ i, isDum x i → x i = fun _ => Word.zero w := by
    intro i hi
    have := isDum_enc hw (fun s => x0 (τ s)) i hi
    rw [hx]; simp only
    rw [this]; rfl
  have hHc : ∀ ρ ∈ H', ∀ π ∈ SF (x ∘ ⇑ρ), ρ * π ∈ H' := by
    intro ρ hρ π hπ
    rw [hmem] at hρ ⊢
    rw [mem_SF] at hπ
    intro p hp
    have hρp := hρ p hp
    have hd : isDum (x ∘ ⇑ρ) p := by
      apply encElem_none_isDum hw
      simp only [Function.comp_apply, hρp, hx, hU _ hp]
    rw [Equiv.Perm.coe_mul, Function.comp_apply, hπ p hd, hρp]
  have hR := ExtRec.rd_dec_unif hn x hdum H' hH'ne hHc
  unfold rdDec
  rw [hR]
  have e3 : (fun (π : Equiv.Perm (Fin n)) (i : Fin n) => decElem ((x ∘ ⇑π) i)) =
      (fun σ : Equiv.Perm (Fin n) => x0 ∘ ⇑σ) ∘ (Equiv.mulLeft τ) := by
    funext π i
    simp only [hx, Function.comp_apply, Equiv.coe_mulLeft, Equiv.Perm.coe_mul,
      CombX.PileIn.decElem_encElem hw]
  rw [e3, ← PMF.map_comp, OblivRAMLib.uniform_map_equiv]
open Classical in
noncomputable def UX {m₁ m₂ : ℕ} (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun i => maskX I Q f i ≠ none
theorem maskX_off {m₁ m₂ : ℕ} (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) (i : Fin n) (hi : i ∉ UX I Q f) :
    maskX I Q f i = none := by
  classical
  unfold UX at hi
  simpa using hi
open Classical in
theorem hX_act {Ω : Type} {m₁ m₂ : ℕ} (hw : 1 ≤ w) (hn : n < 2 ^ w) (I : Fin n → Elem w)
    (Q : List (Option (Word w))) (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n)))
    (μ : PMF Ω) (C : Ω → Prop) (R : Ω → ℝ≥0∞) (Ex : Ω → PMF (Fin n → Elem w))
    (g : Equiv.Perm (Fin n) → Ω ≃ Ω)
    (hμ : ∀ γ ∈ SymU (UX I Q f), ∀ ω, μ (g γ ω) = μ ω)
    (hC : ∀ γ ∈ SymU (UX I Q f), ∀ ω, C (g γ ω) ↔ C ω)
    (hR : ∀ γ ∈ SymU (UX I Q f), ∀ ω, C ω → R (g γ ω) = R ω)
    (hrep : ∀ ω, C ω → R ω ≠ 0 → ∃ (Z : Type) (ν : PMF Z) (τ : Z → Equiv.Perm (Fin n)),
      ∀ γ ∈ SymU (UX I Q f),
        Ex (g γ ω) = ν.bind fun z => rdDec (fun p => encElem (maskX I Q f (γ (τ z p)))))
    (e : Fin n → Elem w) :
    ∑' ω, μ ω * (if C ω then R ω * Ex ω e else 0) ≤
      ∑' ω, μ ω * (if C ω then R ω * exI I Q f e else 0) := by
  set M : Ω → ℝ≥0∞ := fun ω => μ ω * (if C ω then R ω else 0) with hMd
  have eq1 : ∀ (F : Ω → ℝ≥0∞), (fun ω => μ ω * (if C ω then R ω * F ω else 0)) =
      fun ω => M ω * F ω := by
    intro F; funext ω
    rw [hMd]; simp only
    split_ifs <;> ring
  rw [eq1 (fun ω => Ex ω e), eq1 (fun _ => exI I Q f e)]
  refine le_of_eq (avg_act M Ex (exI I Q f) e (SymU (UX I Q f)) (SymU_ne _) g ?_ ?_)
  · intro γ hγ ω
    rw [hMd]; simp only
    rw [hμ γ hγ ω]
    by_cases hc : C ω
    · rw [if_pos ((hC γ hγ ω).mpr hc), if_pos hc, hR γ hγ ω hc]
    · rw [if_neg (fun h => hc ((hC γ hγ ω).mp h)), if_neg hc]
  · intro ω hω
    have hc : C ω := by
      by_contra hc; apply hω; rw [hMd]; simp [hc]
    have hr : R ω ≠ 0 := by
      intro hr; apply hω; rw [hMd]; simp [hc, hr]
    obtain ⟨Z, ν, τ, hE⟩ := hrep ω hc hr
    rw [CombX.C6Glue.bind_congr_supp _ _ _ (fun γ hγ => hE γ
      ((PMF.mem_support_uniformOfFinset_iff _ _).mp hγ)), PMF.bind_comm]
    have : ∀ z, (PMF.uniformOfFinset (SymU (UX I Q f)) (SymU_ne _)).bind
        (fun γ => rdDec (fun p => encElem (maskX I Q f (γ (τ z p))))) = exI I Q f := by
      intro z
      rw [rd_relab hw hn (maskX I Q f) (UX I Q f) (maskX_off I Q f) (τ z)]
      rfl
    simp only [this, PMF.bind_const]
end CombX.C6X
end
section
set_option autoImplicit false
namespace CombX.C6XW
open OblivRAM OblivHT OblivHT2 CombX.C6E CombX.C6X
open scoped ENNReal
variable {w n : ℕ}
theorem nest_apply {A B C D : Type} (pA : PMF A) (pB : PMF B) (pC : PMF C) (pD : PMF D)
    (r : A × B × C × D) :
    (pA.bind fun a => pB.bind fun b => pC.bind fun c => pD.map fun d => (a, b, c, d)) r =
      pA r.1 * (pB r.2.1 * (pC r.2.2.1 * pD r.2.2.2)) := by
  obtain ⟨a, b, c, d⟩ := r
  simp only [PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single a (fun a' ha => by
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.mpr fun b' => mul_eq_zero_of_right _
      (ENNReal.tsum_eq_zero.mpr fun c' => mul_eq_zero_of_right _
        (ENNReal.tsum_eq_zero.mpr fun d' => ?_)))
    rw [if_neg (fun h => ha (Prod.mk.inj h).1.symm)])]
  rw [tsum_eq_single b (fun b' hb => by
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.mpr fun c' => mul_eq_zero_of_right _
        (ENNReal.tsum_eq_zero.mpr fun d' => ?_))
    rw [if_neg (fun h => hb (Prod.mk.inj (Prod.mk.inj h).2).1.symm)])]
  rw [tsum_eq_single c (fun c' hc => by
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.mpr fun d' => ?_)
    rw [if_neg (fun h => hc (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm)])]
  rw [tsum_eq_single d (fun d' hd => by
    rw [if_neg (fun h => hd (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2.symm)])]
  simp
theorem bind_mk_apply {A B : Type} (pA : PMF A) (pB : PMF B) (r : A × B) :
    (pA.bind fun a => pB.map (Prod.mk a)) r = pA r.1 * pB r.2 := by
  obtain ⟨a, b⟩ := r
  simp only [PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single a (fun a' ha => mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.mpr fun b' => by
    rw [if_neg (fun h => ha (Prod.mk.inj h).1.symm)]))]
  rw [tsum_eq_single b (fun b' hb => by rw [if_neg (fun h => hb (Prod.mk.inj h).2.symm)])]
  simp
def actE {P Lt A B C D Y : Type} (κ : Equiv.Perm (Word w)) (γ : Equiv.Perm (Fin n)) :
    (P × (Lt × ((Word w → A) × (Word w → B) × (Word w → C) × (Word w → D)) ×
      Equiv.Perm (Fin n) × (Word w → Y))) ≃
    (P × (Lt × ((Word w → A) × (Word w → B) × (Word w → C) × (Word w → D)) ×
      Equiv.Perm (Fin n) × (Word w → Y))) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
    (Equiv.prodCongr (Equiv.arrowCongr κ (Equiv.refl _)) (Equiv.prodCongr
      (Equiv.arrowCongr κ (Equiv.refl _)) (Equiv.prodCongr (Equiv.arrowCongr κ (Equiv.refl _))
        (Equiv.arrowCongr κ (Equiv.refl _)))))
    (Equiv.prodCongr (Equiv.mulLeft γ) (Equiv.arrowCongr κ (Equiv.refl _)))))
theorem actE_apply {P Lt A B C D Y : Type} (κ : Equiv.Perm (Word w)) (γ : Equiv.Perm (Fin n))
    (ω : P × (Lt × ((Word w → A) × (Word w → B) × (Word w → C) × (Word w → D)) ×
      Equiv.Perm (Fin n) × (Word w → Y))) :
    actE κ γ ω = (ω.1, ω.2.1, (ω.2.2.1.1 ∘ ⇑κ.symm, ω.2.2.1.2.1 ∘ ⇑κ.symm,
      ω.2.2.1.2.2.1 ∘ ⇑κ.symm, ω.2.2.1.2.2.2 ∘ ⇑κ.symm), γ * ω.2.2.2.1, ω.2.2.2.2 ∘ ⇑κ.symm) := by
  rfl
section mu
variable (o : CombX.OutM.OG w) {m jB jC' : ℕ}
theorem muW_act [iB : NeZero o.e.g.q.B] (jP jC : ℕ) [iBp : NeZero o.p.B]
    (Λ : Type) [iF : Fintype Λ] [iN : Nonempty Λ] (ν : PMF Trace) (κ : Equiv.Perm (Word w))
    (γ : Equiv.Perm (Fin o.e.g.q.n)) (ω : CombX.C6L3.OmW o (jB := jB) (jC' := jC') (m := m) jP jC Λ) :
    (CombX.C6W.muW o (m := m) (jB := jB) (jC' := jC') jP jC Λ ν) (actE κ γ ω) =
      (CombX.C6W.muW o (m := m) (jB := jB) (jC' := jC') jP jC Λ ν) ω := by
  unfold CombX.C6W.muW CombX.C6Lz.nuS
  simp only [bind_mk_apply, nest_apply]
  unfold CombX.C6Orun.law4
  simp only [nest_apply, PMF.uniformOfFintype_apply, actE_apply]
end mu
open Classical in
noncomputable def keyU (I : Fin n → Elem w) (U : Finset (Fin n)) (k : Word w) : Option (Fin n) :=
  if h : ∃ i, i ∈ U ∧ ∃ v, I i = some (k, v) then some (Classical.choose h) else none
theorem keyU_some (I : Fin n → Elem w) (U : Finset (Fin n)) (k : Word w) (i : Fin n)
    (h : keyU I U k = some i) : i ∈ U ∧ ∃ v, I i = some (k, v) := by
  unfold keyU at h
  split_ifs at h with hk
  · cases h
    exact Classical.choose_spec hk
theorem keyU_none (I : Fin n → Elem w) (U : Finset (Fin n)) (k : Word w)
    (h : keyU I U k = none) : ∀ i ∈ U, ∀ v, I i ≠ some (k, v) := by
  unfold keyU at h
  split_ifs at h with hk
  intro i hi v hv
  exact hk ⟨i, hi, v, hv⟩
theorem keyU_of (I : Fin n → Elem w) (hJ : DistinctKeys I) (U : Finset (Fin n)) (i : Fin n)
    (hi : i ∈ U) (k v : Word w) (hv : I i = some (k, v)) : keyU I U k = some i := by
  rcases hk : keyU I U k with _ | j
  · exact absurd hv (keyU_none I U k hk i hi v)
  · obtain ⟨-, v', hv'⟩ := keyU_some I U k j hk
    rw [hJ j i k v' v hv' hv]
noncomputable def kmap (I : Fin n → Elem w) (U : Finset (Fin n)) (γ : Equiv.Perm (Fin n))
    (k : Word w) : Word w :=
  match keyU I U k with
  | none => k
  | some i => ((I (γ i)).map Prod.fst).getD k
theorem kmap_inv (I : Fin n → Elem w) (hJ : DistinctKeys I) (U : Finset (Fin n))
    (hU : ∀ i ∈ U, (I i).isSome) (γ : Equiv.Perm (Fin n)) (hγ : γ ∈ SymU U) (k : Word w) :
    kmap I U γ⁻¹ (kmap I U γ k) = k := by
  rw [mem_SymU] at hγ
  have hγU : ∀ i ∈ U, γ i ∈ U := by
    intro i hi; by_contra h
    have := hγ (γ i) h
    rw [γ.injective this] at h; exact h hi
  rcases hk : keyU I U k with _ | i
  · have e : kmap I U γ k = k := by unfold kmap; rw [hk]
    rw [e]; unfold kmap; rw [hk]
  · obtain ⟨hi, v, hv⟩ := keyU_some I U k i hk
    have hs := hU (γ i) (hγU i hi)
    obtain ⟨⟨k', v'⟩, hkv⟩ := Option.isSome_iff_exists.mp hs
    have e : kmap I U γ k = k' := by
      unfold kmap; simp only [hk, hkv, Option.map_some, Option.getD_some]
    rw [e]
    unfold kmap
    simp only [keyU_of I hJ U (γ i) (hγU i hi) k' v' hkv, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply, hv, Option.map_some, Option.getD_some]
noncomputable def kperm (I : Fin n → Elem w) (hJ : DistinctKeys I) (U : Finset (Fin n))
    (hU : ∀ i ∈ U, (I i).isSome) (γ : Equiv.Perm (Fin n)) (hγ : γ ∈ SymU U) :
    Equiv.Perm (Word w) where
  toFun := kmap I U γ
  invFun := kmap I U γ⁻¹
  left_inv := kmap_inv I hJ U hU γ hγ
  right_inv k := by
    have hγ' : γ⁻¹ ∈ SymU U := by
      rw [mem_SymU] at hγ ⊢
      intro i hi
      have := hγ i hi
      rw [Equiv.Perm.inv_eq_iff_eq]; exact this.symm
    have := kmap_inv I hJ U hU γ⁻¹ hγ' k
    rwa [inv_inv] at this
open Classical in
noncomputable def gW {P Lt A B C D Y : Type} (I : Fin n → Elem w) (hJ : DistinctKeys I)
    (U : Finset (Fin n)) (hU : ∀ i ∈ U, (I i).isSome) (γ : Equiv.Perm (Fin n)) :
    (P × (Lt × ((Word w → A) × (Word w → B) × (Word w → C) × (Word w → D)) ×
      Equiv.Perm (Fin n) × (Word w → Y))) ≃
    (P × (Lt × ((Word w → A) × (Word w → B) × (Word w → C) × (Word w → D)) ×
      Equiv.Perm (Fin n) × (Word w → Y))) :=
  if hγ : γ ∈ SymU U then actE (kperm I hJ U hU γ hγ) γ else Equiv.refl _
theorem gW_eq {P Lt A B C D Y : Type} (I : Fin n → Elem w) (hJ : DistinctKeys I)
    (U : Finset (Fin n)) (hU : ∀ i ∈ U, (I i).isSome) (γ : Equiv.Perm (Fin n))
    (hγ : γ ∈ SymU U) :
    (gW (P := P) (Lt := Lt) (A := A) (B := B) (C := C) (D := D) (Y := Y) I hJ U hU γ) =
      actE (kperm I hJ U hU γ hγ) γ := by
  unfold gW; rw [dif_pos hγ]
theorem SymU_inv (U : Finset (Fin n)) (γ : Equiv.Perm (Fin n)) (hγ : γ ∈ SymU U) :
    γ⁻¹ ∈ SymU U := by
  rw [mem_SymU] at hγ ⊢
  intro i hi
  rw [Equiv.Perm.inv_eq_iff_eq]; exact (hγ i hi).symm
theorem actE_kperm_inv {P Lt A B C D Y : Type} (I : Fin n → Elem w) (hJ : DistinctKeys I)
    (U : Finset (Fin n)) (hU : ∀ i ∈ U, (I i).isSome) (γ : Equiv.Perm (Fin n))
    (hγ : γ ∈ SymU U)
    (ω : P × (Lt × ((Word w → A) × (Word w → B) × (Word w → C) × (Word w → D)) ×
      Equiv.Perm (Fin n) × (Word w → Y))) :
    actE (kperm I hJ U hU γ⁻¹ (SymU_inv U γ hγ)) γ⁻¹ (actE (kperm I hJ U hU γ hγ) γ ω) = ω := by
  have hk : ∀ k, kmap I U γ⁻¹⁻¹ (kmap I U γ⁻¹ k) = k := fun k =>
    kmap_inv I hJ U hU γ⁻¹ (SymU_inv U γ hγ) k
  rw [inv_inv] at hk
  rw [actE_apply, actE_apply]
  obtain ⟨p, L, ⟨t1, t2, t3, t4⟩, π, ψ⟩ := ω
  simp only [inv_mul_cancel_left]
  have e : ∀ {Z : Type} (u : Word w → Z), (u ∘ ⇑(kperm I hJ U hU γ hγ).symm) ∘
      ⇑(kperm I hJ U hU γ⁻¹ (SymU_inv U γ hγ)).symm = u := by
    intro Z u; funext k
    simp only [Function.comp_apply]
    show u (kmap I U γ⁻¹ (kmap I U γ⁻¹⁻¹ k)) = u k
    rw [inv_inv, kmap_inv I hJ U hU γ hγ]
  rw [e, e, e, e, e]
theorem UX_real {m₁ m₂ : ℕ} (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) :
    ∀ i ∈ UX I Q f, (I i).isSome := by
  classical
  intro i hi
  unfold UX at hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold maskX at hi
  split_ifs at hi with hp
  · exact absurd rfl hi
  · unfold unvisited at hi
    rcases hI : I i with _ | ⟨k, v⟩
    · simp [hI] at hi
    · rfl
open Classical in
theorem hX_W {P Lt A B C D Y : Type} {m₁ m₂ : ℕ} (hw : 1 ≤ w) (hn : n < 2 ^ w)
    (I : Fin n → Elem w) (hJ : DistinctKeys I) (Q : List (Option (Word w)))
    (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n)))
    (μ : PMF (P × (Lt × ((Word w → A) × (Word w → B) × (Word w → C) × (Word w → D)) ×
      Equiv.Perm (Fin n) × (Word w → Y))))
    (hμ : ∀ κ γ ω, μ (actE κ γ ω) = μ ω)
    (G1 : P → Lt → Prop) (G2 : P → Prop)
    (F : (P × (Lt × ((Word w → A) × (Word w → B) × (Word w → C) × (Word w → D)) ×
      Equiv.Perm (Fin n) × (Word w → Y))) → (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n)))
    (R : (P × (Lt × ((Word w → A) × (Word w → B) × (Word w → C) × (Word w → D)) ×
      Equiv.Perm (Fin n) × (Word w → Y))) → ℝ≥0∞)
    (Ex : (P × (Lt × ((Word w → A) × (Word w → B) × (Word w → C) × (Word w → D)) ×
      Equiv.Perm (Fin n) × (Word w → Y))) → PMF (Fin n → Elem w))
    (hF : ∀ γ (hγ : γ ∈ SymU (UX I Q f)) ω, G1 ω.1 ω.2.1 → G2 ω.1 → F ω = f →
      F (actE (kperm I hJ (UX I Q f) (UX_real I Q f) γ hγ) γ ω) = f)
    (hR : ∀ γ (hγ : γ ∈ SymU (UX I Q f)) ω, G1 ω.1 ω.2.1 → G2 ω.1 → F ω = f →
      R (actE (kperm I hJ (UX I Q f) (UX_real I Q f) γ hγ) γ ω) = R ω)
    (hrep : ∀ ω, G1 ω.1 ω.2.1 → G2 ω.1 → F ω = f → R ω ≠ 0 →
      ∃ (Z : Type) (ν : PMF Z) (τ : Z → Equiv.Perm (Fin n)),
        ∀ γ (hγ : γ ∈ SymU (UX I Q f)),
          Ex (actE (kperm I hJ (UX I Q f) (UX_real I Q f) γ hγ) γ ω) =
            ν.bind fun z => rdDec (fun p => encElem (maskX I Q f (γ (τ z p)))))
    (e : Fin n → Elem w) :
    ∑' ω, μ ω * (if G1 ω.1 ω.2.1 ∧ G2 ω.1 ∧ F ω = f then R ω * Ex ω e else 0) ≤
      ∑' ω, μ ω * (if G1 ω.1 ω.2.1 ∧ G2 ω.1 ∧ F ω = f then R ω * exI I Q f e else 0) := by
  have key := hX_act hw hn I Q f μ (fun ω => G1 ω.1 ω.2.1 ∧ G2 ω.1 ∧ F ω = f) R Ex
    (gW I hJ (UX I Q f) (UX_real I Q f)) ?_ ?_ ?_ ?_ e
  · convert key
  · intro γ hγ ω
    rw [gW_eq I hJ _ _ γ hγ]; exact hμ _ _ ω
  · intro γ hγ ω
    rw [gW_eq I hJ _ _ γ hγ]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      have := hF γ⁻¹ (SymU_inv _ γ hγ) _ h1 h2 h3
      rwa [actE_kperm_inv] at this
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, hF γ hγ ω h1 h2 h3⟩
  · intro γ hγ ω hc
    rw [gW_eq I hJ _ _ γ hγ]; exact hR γ hγ ω hc.1 hc.2.1 hc.2.2
  · intro ω hc hr
    obtain ⟨Z, ν, τ, hE⟩ := hrep ω hc.1 hc.2.1 hc.2.2 hr
    exact ⟨Z, ν, τ, fun γ hγ => by rw [gW_eq I hJ _ _ γ hγ]; exact hE γ hγ⟩
theorem realP_congrQ {X : Type} [iX1 : Fintype X] [iX2 : Nonempty X] (a : OblivHT.Adversary w n)
    (Af : LHist w → Option (Word w)) (LT : X → Trace) (O O' : Word w → X) (T : ℕ) (h : LHist w)
    (hO : ∀ d, some d ∈ queried a h → O d = O' d) :
    OblivRAMLib.realP a.next (OblivRAMLib2.SecXCond.nxA Af LT) O T [] h =
      OblivRAMLib.realP a.next (OblivRAMLib2.SecXCond.nxA Af LT) O' T [] h := by
  classical
  obtain ⟨c, hc⟩ := OblivRAMLib2.SecXCond.realP_factor a.next Af LT T [] h
  rw [hc O, hc O']
  have hiff : OblivRAMLib2.SecXCond.cond a.next LT O [] h ↔
      OblivRAMLib2.SecXCond.cond a.next LT O' [] h := by
    unfold OblivRAMLib2.SecXCond.cond
    refine forall_congr' fun i => forall_congr' fun d => imp_congr_right fun _ =>
      imp_congr_right fun hq => forall_congr' fun e => imp_congr_right fun he => ?_
    have hi : i < h.length := by
      by_contra hi; rw [List.getElem?_eq_none (by omega)] at he; simp at he
    have hm : some d ∈ queried a h := by
      unfold queried
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, hq⟩
    rw [hO d hm]
  by_cases hC : OblivRAMLib2.SecXCond.cond a.next LT O [] h
  · rw [if_pos hC, if_pos (hiff.mp hC)]
  · rw [if_neg hC, if_neg (fun h' => hC (hiff.mpr h'))]
theorem kmap_fix_of_mem {m₁ m₂ : ℕ} (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) (γ : Equiv.Perm (Fin n))
    (d : Word w) (hd : some d ∈ Q) : kmap I (UX I Q f) γ d = d := by
  classical
  rcases hk : keyU I (UX I Q f) d with _ | i
  · unfold kmap; rw [hk]
  · exfalso
    obtain ⟨hi, v, hv⟩ := keyU_some I _ d i hk
    unfold UX at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold maskX at hi
    split_ifs at hi with hp
    · exact hi rfl
    · unfold unvisited at hi
      simp only [hv, if_pos hd] at hi
      exact hi rfl
theorem idx_notU_of_mem {m₁ m₂ : ℕ} (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) (d : Word w) (hd : some d ∈ Q)
    (i : Fin n) (v : Word w) (hv : I i = some (d, v)) : i ∉ UX I Q f := by
  classical
  intro hi
  unfold UX at hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold maskX at hi
  split_ifs at hi with hp
  · exact hi rfl
  · unfold unvisited at hi
    simp only [hv, if_pos hd] at hi
    exact hi rfl
section hrs
open CombX.BuildG CombX.Look CombX.Roles CombX.PreSub CombX.C6Lz CombX.C6A1 CombX.C6Unif CombX.Outer140
variable (g : BG w) (p : LkP w) (hpB : p.B = g.q.B) (βv : Fin g.q.n → Fin g.q.B)
  {A' Zb Zc Tt1 Tt2 Tt3 Tt4 : Type}
theorem HrS_act
    (φ : ((Word w → Tt1) × (Word w → Tt2) × (Word w → Tt3) × (Word w → Tt4)) →
      (Word w → A') × (Word w → Zb) × (Word w → Zc) × (Word w → Fin p.B))
    (hφ : ∀ (κ : Equiv.Perm (Word w)) t d, κ.symm d = d →
      (φ (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).1 d = (φ t).1 d ∧
      (φ (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).2.1 d = (φ t).2.1 d ∧
      (φ (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).2.2.1 d =
        (φ t).2.2.1 d ∧
      (φ (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).2.2.2 d =
        (φ t).2.2.2 d)
    (J : Fin g.q.n → Elem w) (κ : Equiv.Perm (Word w)) (γ : Equiv.Perm (Fin g.q.n))
    (r : List ℕ × ((Word w → Tt1) × (Word w → Tt2) × (Word w → Tt3) × (Word w → Tt4)) ×
      Equiv.Perm (Fin g.q.n) × (Word w → Fin p.B × Zb × Zc))
    (d : Word w) (hκ : κ.symm d = d) (hγ : ∀ i, idxJ J d = some i → γ.symm i = i) :
    HrS g p hpB βv φ J (r.1, (r.2.1.1 ∘ ⇑κ.symm, r.2.1.2.1 ∘ ⇑κ.symm, r.2.1.2.2.1 ∘ ⇑κ.symm,
        r.2.1.2.2.2 ∘ ⇑κ.symm), γ * r.2.2.1, r.2.2.2 ∘ ⇑κ.symm) d =
      HrS g p hpB βv φ J r d := by
  obtain ⟨h1, h2, h3, h4⟩ := hφ κ r.2.1 d hκ
  unfold HrS HcG
  simp only
  rw [h1, h2, h3, h4]
  have hψ : (r.2.2.2 ∘ ⇑κ.symm) d = r.2.2.2 d := by simp only [Function.comp_apply, hκ]
  rw [hψ]
  rcases hi : idxJ J d with _ | i
  · rfl
  · have hc : crsJ hpB.symm (RoJ g (βfun g βv) (βfun_lt g βv) (γ * r.2.2.1) r.1) i =
        crsJ hpB.symm (RoJ g (βfun g βv) (βfun_lt g βv) r.2.2.1 r.1) i := by
      unfold crsJ
      simp only [Function.comp_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply, hγ i hi]
    simp only [hc]
theorem hR_act {m₁ m₂ : ℕ} [iA1 : Fintype A'] [iA2 : Nonempty A'] [iZ1 : Fintype Zb]
    [iZ2 : Nonempty Zb] [iZ3 : Fintype Zc] [iZ4 : Nonempty Zc] [iB : NeZero p.B]
    (φ : ((Word w → Tt1) × (Word w → Tt2) × (Word w → Tt3) × (Word w → Tt4)) →
      (Word w → A') × (Word w → Zb) × (Word w → Zc) × (Word w → Fin p.B))
    (hφ : ∀ (κ : Equiv.Perm (Word w)) t d, κ.symm d = d →
      (φ (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).1 d = (φ t).1 d ∧
      (φ (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).2.1 d = (φ t).2.1 d ∧
      (φ (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).2.2.1 d =
        (φ t).2.2.1 d ∧
      (φ (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).2.2.2 d =
        (φ t).2.2.2 d)
    (adv : OblivHT.Adversary w g.q.n) (hJ : DistinctKeys adv.input)
    (Af : LHist w → Option (Word w)) (LT : A' × Fin p.B × Zb × Zc → Trace) (T : ℕ) (h : LHist w)
    (f : (Fin m₁ → Option (Fin g.q.n)) × (Fin m₂ → Option (Fin g.q.n)))
    (γ : Equiv.Perm (Fin g.q.n)) (hγ : γ ∈ SymU (UX adv.input (queried adv h) f))
    (r : List ℕ × ((Word w → Tt1) × (Word w → Tt2) × (Word w → Tt3) × (Word w → Tt4)) ×
      Equiv.Perm (Fin g.q.n) × (Word w → Fin p.B × Zb × Zc)) :
    OblivRAMLib.realP adv.next (OblivRAMLib2.SecXCond.nxA Af LT)
        (HrS g p hpB βv φ adv.input (r.1, (r.2.1.1 ∘ ⇑(kperm adv.input hJ _ (UX_real _ _ f) γ hγ).symm,
          r.2.1.2.1 ∘ ⇑(kperm adv.input hJ _ (UX_real _ _ f) γ hγ).symm,
          r.2.1.2.2.1 ∘ ⇑(kperm adv.input hJ _ (UX_real _ _ f) γ hγ).symm,
          r.2.1.2.2.2 ∘ ⇑(kperm adv.input hJ _ (UX_real _ _ f) γ hγ).symm), γ * r.2.2.1,
          r.2.2.2 ∘ ⇑(kperm adv.input hJ _ (UX_real _ _ f) γ hγ).symm)) T [] h =
      OblivRAMLib.realP adv.next (OblivRAMLib2.SecXCond.nxA Af LT)
        (HrS g p hpB βv φ adv.input r) T [] h := by
  refine realP_congrQ adv Af LT _ _ T h fun d hd => ?_
  refine HrS_act g p hpB βv φ hφ adv.input _ γ r d ?_ ?_
  · show kmap adv.input _ γ⁻¹ d = d
    exact kmap_fix_of_mem adv.input (queried adv h) f γ⁻¹ d hd
  · intro i hi
    obtain ⟨v, hv⟩ := idxJ_some adv.input d i hi
    have hnU := idx_notU_of_mem adv.input (queried adv h) f d hd i v hv
    have hγ' := (mem_SymU _ γ⁻¹).mp (SymU_inv _ γ hγ) i hnU
    simpa [Equiv.Perm.inv_def] using hγ'
end hrs
end CombX.C6XW
end
section
set_option autoImplicit false
namespace CombX.C6XE
open OblivRAM OblivHT CombX.BuildG CombX.FictBins CombX.Roles CombX.PreSub CombX.SubIn CombX.PileLat CombX.RoleMem
variable {w n : ℕ}
theorem rinv_comp {R : Type} (Ro : Fin n → R) (hRo : Function.Injective Ro)
    (γ : Equiv.Perm (Fin n)) (r : R) :
    rinv (Ro ∘ ⇑γ.symm) r = (rinv Ro r).map γ := by
  by_cases h : ∃ j, Ro j = r
  · obtain ⟨j, rfl⟩ := h
    rw [rinv_some Ro hRo j]
    have e : Ro j = (Ro ∘ ⇑γ.symm) (γ j) := by simp
    rw [e, rinv_some (Ro ∘ ⇑γ.symm) (hRo.comp γ.symm.injective) (γ j)]
    rfl
  · have h' : ∀ j, Ro j ≠ r := fun j hj => h ⟨j, hj⟩
    rw [rinv_none Ro r h', rinv_none (Ro ∘ ⇑γ.symm) r (fun i => h' (γ.symm i))]
    rfl
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B)
theorem RoJ_mul (π γ : Equiv.Perm (Fin g.q.n)) (t : List ℕ) :
    RoJ g β hβ (γ * π) t = RoJ g β hβ π t ∘ ⇑γ.symm := by
  funext i
  simp only [Function.comp_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
theorem RoJ_inj (π : Equiv.Perm (Fin g.q.n)) (t : List ℕ) :
    Function.Injective (RoJ g β hβ π t) :=
  (rho_inj (Lf t) β (fun p _ => hβ p)).comp π.symm.injective
theorem Xb_comp (J : Fin g.q.n → Elem w) (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ)
    (hRo : Function.Injective Ro) (γ : Equiv.Perm (Fin g.q.n)) (j : Fin g.q.B) :
    Xb g J (Ro ∘ ⇑γ.symm) j = Xb g (J ∘ ⇑γ) Ro j := by
  funext s
  unfold Xb
  rw [rinv_comp Ro hRo γ]
  rcases rinv Ro (Sum.inl (j, s)) with _ | i <;> rfl
theorem Xb_mul (J : Fin g.q.n → Elem w) (π γ : Equiv.Perm (Fin g.q.n)) (t : List ℕ)
    (j : Fin g.q.B) :
    Xb g J (RoJ g β hβ (γ * π) t) j = Xb g (J ∘ ⇑γ) (RoJ g β hβ π t) j := by
  rw [RoJ_mul g β hβ π γ t, Xb_comp g J _ (RoJ_inj g β hβ π t) γ j]
theorem pIn_mul (J : Fin g.q.n → Elem w) (t : List ℕ) (π γ : Equiv.Perm (Fin g.q.n)) :
    pIn g β J t (γ * π) = pIn g β (J ∘ ⇑γ) t π := by
  unfold pIn
  rfl
end CombX.C6XE
end
section
set_option autoImplicit false
namespace CombX.C6XS
open OblivRAM OblivHT OblivHT2 CombX.BuildG CombX.FictBins CombX.Roles CombX.PreSub CombX.SubIn CombX.PileLat CombX.RoleMem CombX.C6E CombX.C6X CombX.C6XW CombX.CombSIn
variable {w n : ℕ}
def SubK (s : Elem w → Elem w) (κ : Word w → Word w) : Prop :=
  ∀ e, (s e).map Prod.fst = (e.map Prod.fst).map κ
section gen
variable {s : Elem w → Elem w} {κ : Word w → Word w}
theorem SubK.none (hs : SubK s κ) : s none = none := by
  have := hs Option.none
  simp only [Option.map_none] at this
  exact Option.map_eq_none_iff.mp this
theorem SubK.isSome (hs : SubK s κ) (e : Elem w) : (s e).isSome = e.isSome := by
  have := congrArg Option.isSome (hs e)
  simpa using this
theorem encElem_zero_of (a b : Elem w) (h : a.isSome = b.isSome) :
    encElem a 0 = encElem b 0 := by
  rcases a with _ | ⟨k, v⟩ <;> rcases b with _ | ⟨k', v'⟩
  · rfl
  · simp at h
  · simp at h
  · rfl
theorem mks_sub (hs : SubK s κ) {N : ℕ} (e : Fin N → Elem w) :
    CombX.Compact.mks (fun p => encElem (s (e p))) = CombX.Compact.mks (fun p => encElem (e p)) := by
  funext p
  unfold CombX.Compact.mks OptCompact.header
  show CombX.Compact.mkC (encElem (s (e p)) 0) = CombX.Compact.mkC (encElem (e p) 0)
  rw [encElem_zero_of _ _ (hs.isSome (e p))]
theorem ovE_sub (hs : SubK s κ) (μ : ℕ) (L β : ℕ → ℕ) {N : ℕ} (I : Fin N → Elem w) :
    ovE μ L β (s ∘ I) = s ∘ ovE μ L β I := by
  funext p
  unfold ovE
  simp only [Function.comp_apply]
  split_ifs
  · exact hs.none.symm
  · rfl
theorem pileI_sub (hs : SubK s κ) {N : ℕ} (M : ℕ) (hM : M ≤ N) (e : Fin N → Elem w) :
    pileI M hM (s ∘ e) = s ∘ pileI M hM e := by
  funext q
  unfold pileI
  simp only [Function.comp_apply]
  rw [mks_sub hs e]
theorem dropS_sub (hs : SubK s κ) {N : ℕ} (St : Finset (Fin N)) (X : Fin N → Elem w) :
    OblivHTSpec.dropS St (s ∘ X) = s ∘ OblivHTSpec.dropS St X := by
  funext i
  unfold OblivHTSpec.dropS
  simp only [Function.comp_apply]
  split_ifs
  · exact hs.none.symm
  · rfl
theorem placeArr_sub (hs : SubK s κ) {N m : ℕ} (X : Fin N → Elem w) (A : Fin m → Option (Fin N)) :
    placeArr (s ∘ X) A = s ∘ placeArr X A := by
  funext p
  unfold placeArr
  simp only [Function.comp_apply]
  rcases A p with _ | i
  · exact hs.none.symm
  · rfl
theorem combI_sub {B mb : ℕ} (S : Fin B → Fin mb → Elem w) :
    combI (fun j => s ∘ S j) = s ∘ combI S := by
  funext p; rfl
theorem hvec_sub (hs : SubK s κ) (κ' : Word w → Word w) (hκ : ∀ k, κ' (κ k) = k) {j N : ℕ}
    (F : Word w → OblivHTSpec.Bins j) (X : Fin N → Elem w) :
    OblivHTSpec.hvec (F ∘ κ') (s ∘ X) = OblivHTSpec.hvec F X := by
  funext i
  unfold OblivHTSpec.hvec
  simp only [Function.comp_apply]
  have h1 : (s (X i)).map (fun kv => F (κ' kv.1)) = ((s (X i)).map Prod.fst).map (F ∘ κ') := by
    rw [Option.map_map]; rfl
  rw [h1, hs (X i), Option.map_map, Option.map_map]
  rcases X i with _ | ⟨k, v⟩
  · rfl
  · simp [hκ]
theorem marks_subS (hs : SubK s κ) {L N : ℕ} (ℓ : Fin L → Option (Fin N)) (X : Fin N → Elem w) :
    SmallX.marks ℓ (s ∘ X) = SmallX.marks ℓ X := by
  funext t
  unfold SmallX.marks
  rcases ℓ t with _ | i
  · rfl
  · exact hs.isSome (X i)
theorem outArr_subS (hs : SubK s κ) {L N : ℕ} (ℓ : Fin L → Option (Fin N)) (X : Fin N → Elem w)
    (θ : Fin N → Option (Fin L)) :
    SmallX.outArr ℓ (s ∘ X) θ = s ∘ SmallX.outArr ℓ X θ := by
  funext p
  unfold SmallX.outArr
  simp only [Function.comp_apply]
  rcases (θ p).bind ℓ with _ | i
  · exact hs.none.symm
  · rfl
theorem Dcat_sub {nP B nB nC N : ℕ} (XP : Fin nP → Elem w) (XB : Fin B → Fin nB → Elem w)
    (XC : Fin nC → Elem w) (ι : Fin N → CombX.ExtSrc.SrcI nP B nB nC) :
    CombX.ExtSrc.Dcat (s ∘ XP) (fun u => s ∘ XB u) (s ∘ XC) ι =
      s ∘ CombX.ExtSrc.Dcat XP XB XC ι := by
  funext j
  unfold CombX.ExtSrc.Dcat
  simp only [Function.comp_apply]
  rcases ι j with i | ui | i <;> rfl
theorem unvisited_sub (hs : SubK s κ) (Q : List (Option (Word w)))
    (hQ : ∀ k, (some (κ k) ∈ Q ↔ some k ∈ Q)) {N : ℕ} (X : Fin N → Elem w) :
    unvisited (s ∘ X) Q = s ∘ unvisited X Q := by
  classical
  funext i
  unfold unvisited
  simp only [Function.comp_apply]
  have hk := hs (X i)
  rcases hX : X i with _ | ⟨k, v⟩
  · rw [hs.none]
  · rw [hX] at hk
    rcases hsx : s (some (k, v)) with _ | ⟨k', v'⟩
    · rw [hsx] at hk; simp at hk
    · rw [hsx] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      subst hk
      show (if some (κ k) ∈ Q then Option.none else some (κ k, v')) =
        s (if some k ∈ Q then Option.none else some (k, v))
      by_cases hq : some k ∈ Q
      · rw [if_pos ((hQ k).mpr hq), if_pos hq, hs.none]
      · rw [if_neg (fun h => hq ((hQ k).mp h)), if_neg hq, hsx]
theorem Xb_sub (hs : SubK s κ) (g : BG w) (J : Fin g.q.n → Elem w)
    (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (j : Fin g.q.B) :
    Xb g (s ∘ J) Ro j = s ∘ Xb g J Ro j := by
  funext q
  unfold Xb
  simp only [Function.comp_apply]
  rcases rinv Ro (Sum.inl (j, q)) with _ | i
  · exact hs.none.symm
  · rfl
end gen
noncomputable def sE (I : Fin n → Elem w) (U : Finset (Fin n)) (γ : Equiv.Perm (Fin n)) :
    Elem w → Elem w
  | none => none
  | some (k, v) =>
    match keyU I U k with
    | none => some (k, v)
    | some i => I (γ i)
theorem SymU_mapsTo (U : Finset (Fin n)) (γ : Equiv.Perm (Fin n)) (hγ : γ ∈ SymU U)
    (i : Fin n) (hi : i ∈ U) : γ i ∈ U := by
  rw [mem_SymU] at hγ
  by_contra h
  have := hγ (γ i) h
  rw [γ.injective this] at h; exact h hi
theorem sE_key (I : Fin n → Elem w) (U : Finset (Fin n)) (hU : ∀ i ∈ U, (I i).isSome)
    (γ : Equiv.Perm (Fin n)) (hγ : γ ∈ SymU U) : SubK (sE I U γ) (kmap I U γ) := by
  intro e
  rcases e with _ | ⟨k, v⟩
  · rfl
  · unfold sE kmap
    rcases hk : keyU I U k with _ | i
    · simp [hk]
    · obtain ⟨hi, -⟩ := keyU_some I U k i hk
      have hs := hU (γ i) (SymU_mapsTo U γ hγ i hi)
      obtain ⟨⟨k', v'⟩, hkv⟩ := Option.isSome_iff_exists.mp hs
      simp only [Option.map_some, hk, hkv, Option.getD_some]
theorem sE_fix (I : Fin n → Elem w) (hJ : DistinctKeys I) (U : Finset (Fin n))
    (γ : Equiv.Perm (Fin n)) (i : Fin n) (hi : i ∉ U) : sE I U γ (I i) = I i := by
  rcases hI : I i with _ | ⟨k, v⟩
  · rfl
  · unfold sE
    rcases hk : keyU I U k with _ | j
    · simp only [hk]
    · obtain ⟨hj, v', hv'⟩ := keyU_some I U k j hk
      exact absurd (hJ j i k v' v hv' hI ▸ hj) hi
theorem sE_in (I : Fin n → Elem w) (hJ : DistinctKeys I) (U : Finset (Fin n))
    (γ : Equiv.Perm (Fin n)) (i : Fin n) (hi : i ∈ U) (hU : (I i).isSome) :
    sE I U γ (I i) = I (γ i) := by
  obtain ⟨⟨k, v⟩, hI⟩ := Option.isSome_iff_exists.mp hU
  rw [hI]
  have e := keyU_of I hJ U i hi k v hI
  simp only [sE, e]
theorem sE_comp (I : Fin n → Elem w) (hJ : DistinctKeys I) (U : Finset (Fin n))
    (hU : ∀ i ∈ U, (I i).isSome) (γ : Equiv.Perm (Fin n)) (hγ : γ ∈ SymU U) :
    I ∘ ⇑γ = sE I U γ ∘ I := by
  funext i
  simp only [Function.comp_apply]
  by_cases hi : i ∈ U
  · rw [sE_in I hJ U γ i hi (hU i hi)]
  · rw [(mem_SymU U γ).mp hγ i hi, sE_fix I hJ U γ i hi]
theorem sE_maskX {m₁ m₂ : ℕ} (I : Fin n → Elem w) (hJ : DistinctKeys I)
    (Q : List (Option (Word w))) (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n)))
    (γ : Equiv.Perm (Fin n)) (hγ : γ ∈ SymU (UX I Q f)) :
    sE I (UX I Q f) γ ∘ maskX I Q f = maskX I Q f ∘ ⇑γ := by
  classical
  have hmem : ∀ i, i ∈ UX I Q f ↔ maskX I Q f i ≠ none := by
    intro i; unfold UX; simp
  have hval : ∀ i ∈ UX I Q f, maskX I Q f i = I i := by
    intro i hi
    have h := (hmem i).mp hi
    unfold maskX at h ⊢
    split_ifs at h ⊢ with hp
    · exact absurd rfl h
    · unfold unvisited at h ⊢
      rcases hI : I i with _ | ⟨k, v⟩
      · rfl
      · simp only [hI] at h ⊢
        split_ifs at h ⊢
        · exact absurd rfl h
        · rfl
  funext i
  simp only [Function.comp_apply]
  by_cases hi : i ∈ UX I Q f
  · rw [hval i hi, hval (γ i) (SymU_mapsTo _ γ hγ i hi),
      sE_in I hJ _ γ i hi (UX_real I Q f i hi)]
  · rw [(mem_SymU _ γ).mp hγ i hi]
    have : maskX I Q f i = none := by
      by_contra h; exact hi ((hmem i).mpr h)
    rw [this]; rfl
theorem kmap_Q {m₁ m₂ : ℕ} (I : Fin n → Elem w) (hJ : DistinctKeys I)
    (Q : List (Option (Word w))) (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n)))
    (γ : Equiv.Perm (Fin n)) (hγ : γ ∈ SymU (UX I Q f)) (k : Word w) :
    some (kmap I (UX I Q f) γ k) ∈ Q ↔ some k ∈ Q := by
  constructor
  · intro h
    have e := kmap_fix_of_mem I Q f γ⁻¹ _ h
    rw [kmap_inv I hJ _ (UX_real I Q f) γ hγ k] at e
    rw [e]; exact h
  · intro h
    rw [kmap_fix_of_mem I Q f γ k h]; exact h
end CombX.C6XS
end
section
set_option autoImplicit false
namespace CombX.C6XR
open OblivRAM OblivHT OblivHT2 CombX.BuildG CombX.FictBins CombX.Roles CombX.PreSub CombX.SubIn CombX.PileLat CombX.RoleMem CombX.C6E CombX.C6X CombX.C6XW CombX.CombSIn CombX.C6XS CombX.SpecPi CombX.BinsLat CombX.HybPost CombX.C6XE
variable {w : ℕ}
def mapSt {p : CombX.Look.LkP w} {nP nB nC : ℕ} (s : Elem w → Elem w)
    (σ : StH (w := w) p nP nB nC) : StH (w := w) p nP nB nC :=
  (s ∘ σ.1, fun u => s ∘ σ.2.1 u, s ∘ σ.2.2)
section data
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
  {jP : ℕ}
  (StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK)))
  {jB m L : ℕ} {Λ : Type} [iN : Nonempty Λ]
  (lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ))
  (stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ))
  {jC : ℕ} (StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m)))
  {s : Elem w → Elem w} {κ κ' : Word w → Word w} (hs : SubK s κ) (hκ : ∀ k, κ' (κ k) = k)
  (γ : Equiv.Perm (Fin g.q.n)) (hγ : J ∘ ⇑γ = s ∘ J) (O O' : Oracle w)
  (π : Equiv.Perm (Fin g.q.n)) (cs : List (BCo Λ m))
include hs hγ in
theorem pIn_act : pIn g β J t (γ * π) = s ∘ pIn g β J t π := by
  rw [pIn_mul, hγ]
  unfold pIn
  rw [show (s ∘ J) ∘ ⇑π = s ∘ (J ∘ ⇑π) from rfl, ovE_sub hs, pileI_sub hs]
include hs hκ hγ in
theorem StPof_act (hP : OblivHTSpec.hsh jP (HP O') = OblivHTSpec.hsh jP (HP O) ∘ κ') :
    StPof g β J t StP (HP := HP) O' (γ * π) = StPof g β J t StP (HP := HP) O π := by
  unfold StPof
  rw [pIn_act g β J t hs γ hγ π, hP, hvec_sub hs κ' hκ]
include hs hκ hγ in
theorem XPof_act (hP : OblivHTSpec.hsh jP (HP O') = OblivHTSpec.hsh jP (HP O) ∘ κ') :
    XPof g β J t StP (HP := HP) O' (γ * π) = s ∘ XPof g β J t StP (HP := HP) O π := by
  have e := StPof_act g β J t StP hs hκ γ hγ O O' π hP
  unfold StPof at e
  unfold XPof
  rw [e, pIn_act g β J t hs γ hγ π, dropS_sub hs]
include hs hγ in
theorem Xb_act (j : Fin g.q.B) :
    Xb g J (RoJ g β hβ (γ * π) t) j = s ∘ Xb g J (RoJ g β hβ π t) j := by
  rw [Xb_mul, hγ, Xb_sub hs]
include hs hκ hγ in
theorem hvB_act (hB : OblivHTSpec.hsh jB (HB O') = OblivHTSpec.hsh jB (HB O) ∘ κ')
    (j : Fin g.q.B) :
    OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O')) (Xb g J (RoJ g β hβ (γ * π) t) j) =
      OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J (RoJ g β hβ π t) j) := by
  rw [Xb_act g β hβ J t hs γ hγ π j, hB, hvec_sub hs κ' hκ]
include hs hκ hγ in
theorem LBof_act (hB : OblivHTSpec.hsh jB (HB O') = OblivHTSpec.hsh jB (HB O) ∘ κ')
    (j : Fin g.q.B) :
    LBof g β hβ J t lay (HB := HB) O' (γ * π) cs j = LBof g β hβ J t lay (HB := HB) O π cs j := by
  unfold LBof
  rw [hvB_act g β hβ J t hs hκ γ hγ O O' π hB j]
include hs hκ hγ in
theorem XBof_act (hB : OblivHTSpec.hsh jB (HB O') = OblivHTSpec.hsh jB (HB O) ∘ κ')
    (j : Fin g.q.B) :
    XBof g β hβ J t stp (HB := HB) O' (γ * π) cs j =
      s ∘ XBof g β hβ J t stp (HB := HB) O π cs j := by
  unfold XBof
  rw [hvB_act g β hβ J t hs hκ γ hγ O O' π hB j, Xb_act g β hβ J t hs γ hγ π j, dropS_sub hs]
omit iN in
include hs hκ hγ in
theorem stS_act (hB : OblivHTSpec.hsh jB (HB O') = OblivHTSpec.hsh jB (HB O) ∘ κ')
    (l : Λ) (σ : Equiv.Perm (Fin m)) (j : Fin g.q.B) :
    stS g J (RoJ g β hβ (γ * π) t) (stp := stp) (HB O') l σ j =
      s ∘ stS g J (RoJ g β hβ π t) (stp := stp) (HB O) l σ j := by
  unfold stS
  rw [hvB_act g β hβ J t hs hκ γ hγ O O' π hB j, Xb_act g β hβ J t hs γ hγ π j, placeArr_sub hs]
include hs hκ hγ in
theorem ICof_act (hB : OblivHTSpec.hsh jB (HB O') = OblivHTSpec.hsh jB (HB O) ∘ κ') :
    ICof g β hβ J t stp (HB := HB) O' (γ * π) cs = s ∘ ICof g β hβ J t stp (HB := HB) O π cs := by
  unfold ICof
  simp only [stS_act g β hβ J t stp hs hκ γ hγ O O' π hB]
  exact combI_sub _
include hs hκ hγ in
theorem StCof_act (hB : OblivHTSpec.hsh jB (HB O') = OblivHTSpec.hsh jB (HB O) ∘ κ')
    (hC : OblivHTSpec.hsh jC (HC O') = OblivHTSpec.hsh jC (HC O) ∘ κ') :
    StCof g β hβ J t stp StC (HB := HB) (HC := HC) O' (γ * π) cs =
      StCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs := by
  unfold StCof
  rw [ICof_act g β hβ J t stp hs hκ γ hγ O O' π cs hB, hC, hvec_sub hs κ' hκ]
include hs hκ hγ in
theorem XCof_act (hB : OblivHTSpec.hsh jB (HB O') = OblivHTSpec.hsh jB (HB O) ∘ κ')
    (hC : OblivHTSpec.hsh jC (HC O') = OblivHTSpec.hsh jC (HC O) ∘ κ') :
    XCof g β hβ J t stp StC (HB := HB) (HC := HC) O' (γ * π) cs =
      s ∘ XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs := by
  unfold XCof
  rw [StCof_act g β hβ J t stp StC hs hκ γ hγ O O' π cs hB hC,
    ICof_act g β hβ J t stp hs hκ γ hγ O O' π cs hB, dropS_sub hs]
include hs hκ hγ in
theorem sig0_act (p : CombX.Look.LkP w) (hpB : p.B = g.q.B)
    (hP : OblivHTSpec.hsh jP (HP O') = OblivHTSpec.hsh jP (HP O) ∘ κ')
    (hB : OblivHTSpec.hsh jB (HB O') = OblivHTSpec.hsh jB (HB O) ∘ κ')
    (hC : OblivHTSpec.hsh jC (HC O') = OblivHTSpec.hsh jC (HC O) ∘ κ') :
    CombX.C6Rw.sig0 g p hpB β hβ J t (HP := HP) (HB := HB) (HC := HC) StP stp StC O' (γ * π) cs =
      mapSt s (CombX.C6Rw.sig0 g p hpB β hβ J t (HP := HP) (HB := HB) (HC := HC) StP stp StC O π cs) := by
  unfold CombX.C6Rw.sig0 mapSt
  rw [XPof_act g β J t StP hs hκ γ hγ O O' π hP,
    XCof_act g β hβ J t stp StC hs hκ γ hγ O O' π cs hB hC]
  simp only [XBof_act g β hβ J t stp hs hκ γ hγ O O' π cs hB]
end data
section post
variable {s : Elem w → Elem w} {κ : Word w → Word w} (hs : SubK s κ)
include hs in
theorem sFH_act (p : CombX.Look.LkP w) {nP nB nC n : ℕ} (a : OblivHT.Adversary w n)
    (σ : StH (w := w) p nP nB nC) (h : LHist w)
    (hQ : ∀ k, (some (κ k) ∈ queried a h ↔ some k ∈ queried a h)) :
    CombX.C6LkInst.sFH p a (mapSt s σ) h = mapSt s (CombX.C6LkInst.sFH p a σ h) := by
  unfold CombX.C6LkInst.sFH mapSt
  simp only
  rw [unvisited_sub hs _ hQ, unvisited_sub hs _ hQ]
  simp only [unvisited_sub hs _ hQ]
include hs in
theorem DX_act (e : CombX.ExtG.EG w) {p : CombX.Look.LkP w} {nP nB nC LB : ℕ} {Z : Type}
    (θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)) (hpB : p.B = e.g.q.B)
    (ℓ : Fin p.B → Fin LB → Option (Fin nB))
    (ι : Fin e.NT → CombX.ExtSrc.SrcI nP e.g.q.B nB nC) (σ : StH (w := w) p nP nB nC)
    (z : Fin e.g.q.B → Z) :
    CombX.ExtSrc.DX (θ' := θ') e hpB ℓ ι (mapSt s σ) z =
      s ∘ CombX.ExtSrc.DX (θ' := θ') e hpB ℓ ι σ z := by
  unfold CombX.ExtSrc.DX mapSt
  simp only [marks_subS hs, outArr_subS hs]
  exact Dcat_sub _ _ _ _
include hs in
theorem yD_act (e : CombX.ExtG.EG w) (hn : e.g.q.n ≤ e.NT) (D : Fin e.NT → Elem w) :
    CombX.ExtRec.yD e hn (s ∘ D) =
      fun i => encElem (s (D (CombX.Compact.σTC w e.NT (fun j => (D j).isSome) ⟨i.val, by omega⟩))) := by
  funext i
  unfold CombX.ExtRec.yD
  simp only [Function.comp_apply, hs.isSome]
end post
end CombX.C6XR
end
section
set_option autoImplicit false
namespace CombX.C6XA
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.FictBins CombX.Roles CombX.PreSub CombX.SubIn CombX.PileLat CombX.RoleMem CombX.C6E CombX.C6X CombX.C6XW CombX.CombSIn CombX.C6XS CombX.SpecPi CombX.BinsLat CombX.HybPost CombX.C6XE CombX.C6XR CombX.C6WE CombX.C6W CombX.C6L3 CombX.C6Orun CombX.OutM CombX.C6Clip CombX.ExtSrc CombX.ExtRec OblivRAMLib2.Retag CombX.C6Rw CombX.C6LkInst CombX.Outer140
variable {w : ℕ}
theorem relF_sub {n N m : ℕ} {s : Elem w → Elem w} (hs0 : s none = none) (J : Fin n → Elem w)
    (S : Fin N → Elem w) (A : Fin m → Option (Fin N))
    (hS : ∀ q kv, S q = some kv → ∃ i, J i = some kv)
    (hfix : ∀ p i, relF J S A p = some i → s (J i) = J i) :
    relF J (s ∘ S) A = relF J S A := by
  classical
  funext p
  unfold relF
  rcases hA : A p with _ | q
  · rfl
  · simp only [Option.bind_some]
    rcases hq : idxE J S q with _ | i
    ·
      have hSq : S q = none := by
        rcases hSq : S q with _ | kv
        · rfl
        · obtain ⟨i, hi⟩ := hS q kv hSq
          exfalso
          unfold idxE at hq
          rw [dif_pos ⟨i, by rw [hSq]; rfl, by rw [hi, hSq]⟩] at hq
          exact absurd hq (by simp)
      unfold idxE
      rw [dif_neg]
      rintro ⟨i, hi, -⟩
      simp [Function.comp_apply, hSq, hs0] at hi
    · have hrel : relF J S A p = some i := by unfold relF; rw [hA]; exact hq
      have hfi := hfix p i hrel
      have hspec : (S q).isSome ∧ J i = S q := by
        unfold idxE at hq
        split_ifs at hq with hex
        · cases hq; exact Classical.choose_spec hex
      have e : (s ∘ S) q = S q := by
        simp only [Function.comp_apply]; rw [← hspec.2, hfi]
      unfold idxE
      simp only [e]
      unfold idxE at hq
      exact hq
section outer
variable (o : OG w) {L m : ℕ} {jB jC' : ℕ}
theorem hshP_Ot (jP τP bP τB bB jC τC bC : ℕ)
    (hOt : ∀ t, h4 o.p jP τP bP jB τB bB jC τC bC (Ot o jP τP bP τB bB jC τC bC t) = t)
    (t : (Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) × (Word w → Fin (2 ^ jB) × Fin (2 ^ jB)) ×
      (Word w → Fin (2 ^ jC) × Fin (2 ^ jC)) × (Word w → Fin o.p.B)) :
    OblivHTSpec.hsh jP (Ot o jP τP bP τB bB jC τC bC t ∘ tagF τP bP) = t.1 := by
  funext k
  exact congrFun (congrArg Prod.fst (hOt t)) k
theorem hshB_Ot (jP τP bP τB bB jC τC bC : ℕ)
    (hOt : ∀ t, h4 o.p jP τP bP jB τB bB jC τC bC (Ot o jP τP bP τB bB jC τC bC t) = t)
    (t : (Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) × (Word w → Fin (2 ^ jB) × Fin (2 ^ jB)) ×
      (Word w → Fin (2 ^ jC) × Fin (2 ^ jC)) × (Word w → Fin o.p.B)) :
    OblivHTSpec.hsh jB (Ot o jP τP bP τB bB jC τC bC t ∘ tagF τB bB) = t.2.1 := by
  funext k
  exact congrFun (congrArg (fun x => x.2.1) (hOt t)) k
theorem hshC_Ot (jP τP bP τB bB jC τC bC : ℕ)
    (hOt : ∀ t, h4 o.p jP τP bP jB τB bB jC τC bC (Ot o jP τP bP τB bB jC τC bC t) = t)
    (t : (Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) × (Word w → Fin (2 ^ jB) × Fin (2 ^ jB)) ×
      (Word w → Fin (2 ^ jC) × Fin (2 ^ jC)) × (Word w → Fin o.p.B)) :
    OblivHTSpec.hsh jC (Ot o jP τP bP τB bB jC τC bC t ∘ tagF τC bC) = t.2.2.1 := by
  funext k
  exact congrFun (congrArg (fun x => x.2.2.1) (hOt t)) k
theorem notUX_of_placed {n m₁ m₂ : ℕ} (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) (i : Fin n)
    (h : Placed f.1 i ∨ Placed f.2 i) : i ∉ UX I Q f := by
  classical
  intro hi
  unfold UX at hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold maskX at hi
  rw [if_pos h] at hi
  exact hi rfl
theorem fW_act (τP bP τB bB τC bC jP jC : ℕ) {Λ : Type} [iN : Nonempty Λ]
    (hOt : ∀ t, h4 o.p jP τP bP jB τB bB jC τC bC (Ot o jP τP bP τB bB jC τC bC t) = t)
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (I : Fin o.e.g.q.n → Elem w) (hJ : DistinctKeys I) (Q : List (Option (Word w)))
    (f : (Fin o.e.g.m → Option (Fin o.e.g.q.n)) × (Fin o.e.g.m → Option (Fin o.e.g.q.n)))
    (γ : Equiv.Perm (Fin o.e.g.q.n)) (hγ : γ ∈ SymU (UX I Q f))
    (ω : OmW o (jB := jB) (jC' := jC') (m := m) jP jC Λ)
    (hf : fW o τP bP τB bB τC bC jP jC StP stp StC I ω = f) :
    fW o τP bP τB bB τC bC jP jC StP stp StC I
      (actE (kperm I hJ (UX I Q f) (UX_real I Q f) γ hγ) γ ω) = f := by
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = kperm I hJ (UX I Q f) (UX_real I Q f) γ hγ := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s, s = sE I (UX I Q f) γ := ⟨_, rfl⟩
  rw [← hκdef]
  have hs : SubK s κ := by rw [hsdef, hκdef]; exact sE_key I _ (UX_real I Q f) γ hγ
  have hκ : ∀ k, (⇑κ.symm) (κ k) = k := fun k => κ.symm_apply_apply k
  have hγc : I ∘ ⇑γ = s ∘ I := by rw [hsdef]; exact sE_comp I hJ _ (UX_real I Q f) γ hγ
  obtain ⟨⟨βv, cs⟩, L0, ⟨t1, t2, t3, t4⟩, π, ψ⟩ := ω
  have hP : OblivHTSpec.hsh jP ((fun O => O ∘ tagF τP bP)
        (Ot o jP τP bP τB bB jC τC bC (t1 ∘ ⇑κ.symm, t2 ∘ ⇑κ.symm, t3 ∘ ⇑κ.symm, t4 ∘ ⇑κ.symm))) =
      OblivHTSpec.hsh jP ((fun O => O ∘ tagF τP bP) (Ot o jP τP bP τB bB jC τC bC (t1, t2, t3, t4)))
        ∘ ⇑κ.symm := by
    simp only [hshP_Ot o jP τP bP τB bB jC τC bC hOt]
  have hB : OblivHTSpec.hsh jB ((fun O => O ∘ tagF τB bB)
        (Ot o jP τP bP τB bB jC τC bC (t1 ∘ ⇑κ.symm, t2 ∘ ⇑κ.symm, t3 ∘ ⇑κ.symm, t4 ∘ ⇑κ.symm))) =
      OblivHTSpec.hsh jB ((fun O => O ∘ tagF τB bB) (Ot o jP τP bP τB bB jC τC bC (t1, t2, t3, t4)))
        ∘ ⇑κ.symm := by
    simp only [hshB_Ot o jP τP bP τB bB jC τC bC hOt]
  have hC : OblivHTSpec.hsh jC ((fun O => O ∘ tagF τC bC)
        (Ot o jP τP bP τB bB jC τC bC (t1 ∘ ⇑κ.symm, t2 ∘ ⇑κ.symm, t3 ∘ ⇑κ.symm, t4 ∘ ⇑κ.symm))) =
      OblivHTSpec.hsh jC ((fun O => O ∘ tagF τC bC) (Ot o jP τP bP τB bB jC τC bC (t1, t2, t3, t4)))
        ∘ ⇑κ.symm := by
    simp only [hshC_Ot o jP τP bP τB bB jC τC bC hOt]
  have hfix : ∀ p i, (f.1 p = some i ∨ f.2 p = some i) → s (I i) = I i := by
    intro p i hp
    rw [hsdef]
    refine sE_fix I hJ _ γ i (notUX_of_placed I Q f i ?_)
    rcases hp with hp | hp
    · exact Or.inl ⟨p, hp⟩
    · exact Or.inr ⟨p, hp⟩
  show fW o τP bP τB bB τC bC jP jC StP stp StC I
    ((βv, cs), L0, (t1 ∘ ⇑κ.symm, t2 ∘ ⇑κ.symm, t3 ∘ ⇑κ.symm, t4 ∘ ⇑κ.symm), γ * π, ψ ∘ ⇑κ.symm) = f
  rw [← hf]
  refine Prod.ext ?_ ?_
  · show relF I _ _ = relF I _ _
    rw [StPof_act (HP := fun O => O ∘ tagF τP bP) o.e.g (βfun o.e.g βv) I L0 (clipF o.e.g.m StP) hs hκ γ hγc
      (Ot o jP τP bP τB bB jC τC bC (t1, t2, t3, t4))
      (Ot o jP τP bP τB bB jC τC bC (t1 ∘ ⇑κ.symm, t2 ∘ ⇑κ.symm, t3 ∘ ⇑κ.symm, t4 ∘ ⇑κ.symm)) π hP, pIn_act o.e.g _ I L0 hs γ hγc π]
    refine relF_sub hs.none I _ _ ?_ (fun p i hp => hfix p i (Or.inl ?_))
    · intro q kv hq
      exact ⟨_, (CombX.C6Data.pIn_some o.e.g _ (βfun_lt o.e.g βv) I L0 π q kv hq).1⟩
    · rw [← hf]; exact hp
  · show relF I _ _ = relF I _ _
    rw [StCof_act (HB := fun O => O ∘ tagF τB bB) (HC := fun O => O ∘ tagF τC bC) o.e.g (βfun o.e.g βv)
      (βfun_lt o.e.g βv) I L0 stp (clipF o.e.g.m StC) hs hκ γ hγc
      (Ot o jP τP bP τB bB jC τC bC (t1, t2, t3, t4))
      (Ot o jP τP bP τB bB jC τC bC (t1 ∘ ⇑κ.symm, t2 ∘ ⇑κ.symm, t3 ∘ ⇑κ.symm, t4 ∘ ⇑κ.symm)) π cs hB hC,
      ICof_act (HB := fun O => O ∘ tagF τB bB) o.e.g (βfun o.e.g βv) (βfun_lt o.e.g βv) I L0 stp hs hκ γ hγc
      (Ot o jP τP bP τB bB jC τC bC (t1, t2, t3, t4))
      (Ot o jP τP bP τB bB jC τC bC (t1 ∘ ⇑κ.symm, t2 ∘ ⇑κ.symm, t3 ∘ ⇑κ.symm, t4 ∘ ⇑κ.symm)) π cs hB]
    refine relF_sub hs.none I _ _ ?_ (fun p i hp => hfix p i (Or.inr ?_))
    · intro q kv hq
      obtain ⟨i, -, -, hi⟩ := CombX.C6Data.ICof_some o.e.g _ (βfun_lt o.e.g βv) I L0 stp _ π _ q kv hq
      exact ⟨i, hi⟩
    · rw [← hf]; exact hp
end outer
end CombX.C6XA
end
section
set_option autoImplicit false
namespace CombX.C6XB
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.FictBins CombX.Roles CombX.PreSub CombX.SubIn CombX.PileLat CombX.RoleMem CombX.C6E CombX.C6X CombX.C6XW CombX.CombSIn CombX.C6XS CombX.SpecPi CombX.BinsLat CombX.HybPost CombX.C6XE CombX.C6XR CombX.C6WE CombX.C6W CombX.C6L3 CombX.C6Orun CombX.OutM CombX.C6Clip CombX.ExtSrc CombX.ExtRec OblivRAMLib2.Retag CombX.C6Rw CombX.C6LkInst CombX.Outer140 CombX.C6XA
variable {w : ℕ}
section outer
variable (o : OG w) {L m : ℕ} {jB jC' : ℕ} {Z₁ : Type}
  {κE₁ : (Fin L → Bool) → PMF Z₁} {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
noncomputable def nuR (hpB : o.p.B = o.e.g.q.B)
    (ℓ' : Fin o.e.g.q.B → Fin L → Option (Fin o.e.g.q.μ))
    (σ : StH (w := w) o.p (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.μ (o.e.g.q.B * m)) :
    PMF (Fin o.e.g.q.B → Z₁) :=
  CombX.PiF.piF o.e.g.q.B fun u =>
    κE₁ (SmallX.marks ((fun u => ℓ' (Fin.cast hpB u)) (Fin.cast hpB.symm u))
      (σ.2.1 (Fin.cast hpB.symm u)))
noncomputable def RDin (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (ℓ' : Fin o.e.g.q.B → Fin L → Option (Fin o.e.g.q.μ))
    (σ : StH (w := w) o.p (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.μ (o.e.g.q.B * m))
    (z : Fin o.e.g.q.B → Z₁) : Fin o.e.g.q.n → Elem w :=
  fun i => DX (θ' := θ₁) o.e hpB (fun u => ℓ' (Fin.cast hpB u)) ι σ z
    (CombX.Compact.σTC w o.e.NT
      (fun j => (DX (θ' := θ₁) o.e hpB (fun u => ℓ' (Fin.cast hpB u)) ι σ z j).isSome)
      ⟨i.val, by omega⟩)
theorem ExR_act {s : Elem w → Elem w} {κ : Word w → Word w} (hs : SubK s κ)
    (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (ℓ' : Fin o.e.g.q.B → Fin L → Option (Fin o.e.g.q.μ))
    (σ : StH (w := w) o.p (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.μ (o.e.g.q.B * m)) (h : LHist w) :
    ExR o (κE₁ := κE₁) (θ₁ := θ₁) hpB hn ι ℓ' (mapSt s σ, h) =
      (nuR o (κE₁ := κE₁) hpB ℓ' σ).bind fun z =>
        rdDec (fun i => encElem (s (RDin o (θ₁ := θ₁) hpB hn ι ℓ' σ z i))) := by
  unfold ExR nuR
  have hm : ∀ u, SmallX.marks ((fun u => ℓ' (Fin.cast hpB u)) (Fin.cast hpB.symm u))
      ((mapSt s σ).2.1 (Fin.cast hpB.symm u)) =
      SmallX.marks ((fun u => ℓ' (Fin.cast hpB u)) (Fin.cast hpB.symm u))
      (σ.2.1 (Fin.cast hpB.symm u)) := fun u => marks_subS hs _ _
  simp only [hm]
  refine congrArg (PMF.bind _) (funext fun z => ?_)
  rw [DX_act hs, yD_act hs]
  rfl
noncomputable def LBW (τP bP τB bB τC bC jP jC : ℕ) {Λ : Type} [iN : Nonempty Λ]
    (I : Fin o.e.g.q.n → Elem w)
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (ω : OmW o (jB := jB) (jC' := jC') (m := m) jP jC Λ) :
    Fin o.e.g.q.B → Fin L → Option (Fin o.e.g.q.μ) :=
  LBof o.e.g (βfun o.e.g ω.1.1) (βfun_lt o.e.g ω.1.1) I ω.2.1 lay
    (HB := fun O => O ∘ tagF τB bB) (Ot o jP τP bP τB bB jC τC bC ω.2.2.1) ω.2.2.2.1 ω.1.2
noncomputable def stW (adv : OblivHT.Adversary w o.e.g.q.n) (hpB : o.p.B = o.e.g.q.B)
    (τP bP τB bB τC bC jP jC : ℕ) {Λ : Type} [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (ω : OmW o (jB := jB) (jC' := jC') (m := m) jP jC Λ) (h : LHist w) :
    StH (w := w) o.p (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.μ (o.e.g.q.B * m) :=
  sFH o.p adv (sig0 o.e.g o.p hpB (βfun o.e.g ω.1.1) (βfun_lt o.e.g ω.1.1) adv.input ω.2.1
    (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
    (HC := fun O => O ∘ tagF τC bC) (clipF o.e.g.m StP) stp (clipF o.e.g.m StC)
    (Ot o jP τP bP τB bB jC τC bC ω.2.2.1) ω.2.2.2.1 ω.1.2) h
theorem ExW_act (adv : OblivHT.Adversary w o.e.g.q.n) (hJ : DistinctKeys adv.input)
    (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (τP bP τB bB τC bC jP jC : ℕ) {Λ : Type} [iN : Nonempty Λ]
    (hOt : ∀ t, h4 o.p jP τP bP jB τB bB jC τC bC (Ot o jP τP bP τB bB jC τC bC t) = t)
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (h : LHist w)
    (f : (Fin o.e.g.m → Option (Fin o.e.g.q.n)) × (Fin o.e.g.m → Option (Fin o.e.g.q.n)))
    (γ : Equiv.Perm (Fin o.e.g.q.n)) (hγ : γ ∈ SymU (UX adv.input (queried adv h) f))
    (ω : OmW o (jB := jB) (jC' := jC') (m := m) jP jC Λ) :
    ExW o (κE₁ := κE₁) (θ₁ := θ₁) adv hpB hn ι τP bP τB bB τC bC jP jC StP lay stp StC
        (actE (kperm adv.input hJ _ (UX_real _ _ f) γ hγ) γ ω) h =
      (nuR o (κE₁ := κE₁) hpB (LBW o τP bP τB bB τC bC jP jC adv.input lay ω)
          (stW o adv hpB τP bP τB bB τC bC jP jC StP stp StC ω h)).bind fun z =>
        rdDec (fun i => encElem (sE adv.input (UX adv.input (queried adv h) f) γ
          (RDin o (θ₁ := θ₁) hpB hn ι (LBW o τP bP τB bB τC bC jP jC adv.input lay ω)
            (stW o adv hpB τP bP τB bB τC bC jP jC StP stp StC ω h) z i))) := by
  set I := adv.input with hI
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = kperm I hJ (UX I (queried adv h) f) (UX_real I _ f) γ hγ :=
    ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s, s = sE I (UX I (queried adv h) f) γ := ⟨_, rfl⟩
  rw [← hκdef, ← hsdef]
  have hs : SubK s κ := by rw [hsdef, hκdef]; exact sE_key I _ (UX_real I _ f) γ hγ
  have hκ : ∀ k, (⇑κ.symm) (κ k) = k := fun k => κ.symm_apply_apply k
  have hγc : I ∘ ⇑γ = s ∘ I := by rw [hsdef]; exact sE_comp I hJ _ (UX_real I _ f) γ hγ
  have hQ : ∀ k, (some (κ k) ∈ queried adv h ↔ some k ∈ queried adv h) := by
    intro k; rw [hκdef]; exact kmap_Q I hJ _ f γ hγ k
  obtain ⟨⟨βv, cs⟩, L0, ⟨t1, t2, t3, t4⟩, π, ψ⟩ := ω
  have hP : OblivHTSpec.hsh jP ((fun O => O ∘ tagF τP bP) (Ot o jP τP bP τB bB jC τC bC (t1 ∘ ⇑κ.symm, t2 ∘ ⇑κ.symm, t3 ∘ ⇑κ.symm, t4 ∘ ⇑κ.symm))) =
      OblivHTSpec.hsh jP ((fun O => O ∘ tagF τP bP) (Ot o jP τP bP τB bB jC τC bC (t1, t2, t3, t4))) ∘ ⇑κ.symm := by
    simp only [hshP_Ot o jP τP bP τB bB jC τC bC hOt]
  have hB : OblivHTSpec.hsh jB ((fun O => O ∘ tagF τB bB) (Ot o jP τP bP τB bB jC τC bC (t1 ∘ ⇑κ.symm, t2 ∘ ⇑κ.symm, t3 ∘ ⇑κ.symm, t4 ∘ ⇑κ.symm))) =
      OblivHTSpec.hsh jB ((fun O => O ∘ tagF τB bB) (Ot o jP τP bP τB bB jC τC bC (t1, t2, t3, t4))) ∘ ⇑κ.symm := by
    simp only [hshB_Ot o jP τP bP τB bB jC τC bC hOt]
  have hC : OblivHTSpec.hsh jC ((fun O => O ∘ tagF τC bC) (Ot o jP τP bP τB bB jC τC bC (t1 ∘ ⇑κ.symm, t2 ∘ ⇑κ.symm, t3 ∘ ⇑κ.symm, t4 ∘ ⇑κ.symm))) =
      OblivHTSpec.hsh jC ((fun O => O ∘ tagF τC bC) (Ot o jP τP bP τB bB jC τC bC (t1, t2, t3, t4))) ∘ ⇑κ.symm := by
    simp only [hshC_Ot o jP τP bP τB bB jC τC bC hOt]
  have hLB : LBW o τP bP τB bB τC bC jP jC I lay
      ((βv, cs), L0, (t1 ∘ ⇑κ.symm, t2 ∘ ⇑κ.symm, t3 ∘ ⇑κ.symm, t4 ∘ ⇑κ.symm), γ * π, ψ ∘ ⇑κ.symm) =
      LBW o τP bP τB bB τC bC jP jC I lay ((βv, cs), L0, (t1, t2, t3, t4), π, ψ) := by
    funext j
    exact LBof_act (HB := fun O => O ∘ tagF τB bB) o.e.g (βfun o.e.g βv) (βfun_lt o.e.g βv) I L0 lay
      hs hκ γ hγc (Ot o jP τP bP τB bB jC τC bC (t1, t2, t3, t4))
      (Ot o jP τP bP τB bB jC τC bC (t1 ∘ ⇑κ.symm, t2 ∘ ⇑κ.symm, t3 ∘ ⇑κ.symm, t4 ∘ ⇑κ.symm)) π cs hB j
  have hst : stW o adv hpB τP bP τB bB τC bC jP jC StP stp StC
      ((βv, cs), L0, (t1 ∘ ⇑κ.symm, t2 ∘ ⇑κ.symm, t3 ∘ ⇑κ.symm, t4 ∘ ⇑κ.symm), γ * π, ψ ∘ ⇑κ.symm) h =
      mapSt s (stW o adv hpB τP bP τB bB τC bC jP jC StP stp StC ((βv, cs), L0, (t1, t2, t3, t4), π, ψ) h) := by
    unfold stW
    simp only
    rw [sig0_act (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
      (HC := fun O => O ∘ tagF τC bC) o.e.g (βfun o.e.g βv) (βfun_lt o.e.g βv) I L0
      (clipF o.e.g.m StP) stp (clipF o.e.g.m StC) hs hκ γ hγc (Ot o jP τP bP τB bB jC τC bC (t1, t2, t3, t4))
      (Ot o jP τP bP τB bB jC τC bC (t1 ∘ ⇑κ.symm, t2 ∘ ⇑κ.symm, t3 ∘ ⇑κ.symm, t4 ∘ ⇑κ.symm)) π cs o.p hpB hP hB hC]
    exact sFH_act hs o.p adv _ h hQ
  show ExR o (κE₁ := κE₁) (θ₁ := θ₁) hpB hn ι
      (LBW o τP bP τB bB τC bC jP jC I lay
        ((βv, cs), L0, (t1 ∘ ⇑κ.symm, t2 ∘ ⇑κ.symm, t3 ∘ ⇑κ.symm, t4 ∘ ⇑κ.symm), γ * π, ψ ∘ ⇑κ.symm))
      (stW o adv hpB τP bP τB bB τC bC jP jC StP stp StC
        ((βv, cs), L0, (t1 ∘ ⇑κ.symm, t2 ∘ ⇑κ.symm, t3 ∘ ⇑κ.symm, t4 ∘ ⇑κ.symm), γ * π, ψ ∘ ⇑κ.symm) h,
        h) = _
  rw [hLB, hst, ExR_act o hs]
theorem hrep_of (adv : OblivHT.Adversary w o.e.g.q.n) (hJ : DistinctKeys adv.input)
    (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (τP bP τB bB τC bC jP jC : ℕ) {Λ : Type} [iN : Nonempty Λ]
    (hOt : ∀ t, h4 o.p jP τP bP jB τB bB jC τC bC (Ot o jP τP bP τB bB jC τC bC t) = t)
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (h : LHist w)
    (f : (Fin o.e.g.m → Option (Fin o.e.g.q.n)) × (Fin o.e.g.m → Option (Fin o.e.g.q.n)))
    (ω : OmW o (jB := jB) (jC' := jC') (m := m) jP jC Λ)
    (hE3 : ∃ τ : (Fin o.e.g.q.B → Z₁) → Equiv.Perm (Fin o.e.g.q.n),
      ∀ z ∈ (nuR o (κE₁ := κE₁) hpB (LBW o τP bP τB bB τC bC jP jC adv.input lay ω)
          (stW o adv hpB τP bP τB bB τC bC jP jC StP stp StC ω h)).support,
        RDin o (θ₁ := θ₁) hpB hn ι (LBW o τP bP τB bB τC bC jP jC adv.input lay ω)
            (stW o adv hpB τP bP τB bB τC bC jP jC StP stp StC ω h) z =
          maskX adv.input (queried adv h) f ∘ ⇑(τ z)) :
    ∃ (Z : Type) (ν : PMF Z) (τ : Z → Equiv.Perm (Fin o.e.g.q.n)),
      ∀ γ (hγ : γ ∈ SymU (UX adv.input (queried adv h) f)),
        ExW o (κE₁ := κE₁) (θ₁ := θ₁) adv hpB hn ι τP bP τB bB τC bC jP jC StP lay stp StC
            (actE (kperm adv.input hJ _ (UX_real _ _ f) γ hγ) γ ω) h =
          ν.bind fun z => rdDec (fun p => encElem (maskX adv.input (queried adv h) f (γ (τ z p)))) := by
  obtain ⟨τ, hτ⟩ := hE3
  refine ⟨_, nuR o (κE₁ := κE₁) hpB (LBW o τP bP τB bB τC bC jP jC adv.input lay ω)
    (stW o adv hpB τP bP τB bB τC bC jP jC StP stp StC ω h), τ, fun γ hγ => ?_⟩
  rw [ExW_act o adv hJ hpB hn ι τP bP τB bB τC bC jP jC hOt StP lay stp StC h f γ hγ ω]
  refine bind_congr_on _ _ _ fun z hz => ?_
  rw [hτ z hz]
  congr 1
  funext p
  have e := congrFun (sE_maskX adv.input hJ (queried adv h) f γ hγ) (τ z p)
  simp only [Function.comp_apply] at e ⊢
  rw [e]
end outer
end CombX.C6XB
end
section
set_option autoImplicit false
namespace CombX.C6XH
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.JunkB CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost CombX.C6Mass CombX.C6Orun CombX.C6LkInst CombX.C6Lazy OblivRAMLib2.SecXCond CombX.SpecS CombX.C6Clip CombX.C6Data CombX.C6Ans CombX.C6Count
open OblivCircuit (Rec readRecs Circuit)
open OblivCircuit (uprob)
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6Lz
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6Lz CombX.C6W CombX.C6E
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6GlueA CombX.C6Lz CombX.C6W CombX.C6E CombX.C6WE
open scoped ENNReal
open CombX.C6XW CombX.C6XA CombX.C6XB CombX.C6X CombX.C6L3
variable {w : ℕ}
section outer
variable (o : OG w)
  {L m : ℕ} {jP' jB jC' : ℕ} {Z₁ : Type}
  {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teP' teB teC' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {LTB : SmallX.Bins jB → Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  {κE₁ : (Fin L → Bool) → PMF Z₁} {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
open Classical in
theorem hX_of (adv : OblivHT.Adversary w o.e.g.q.n) (hJ : DistinctKeys adv.input) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iBp : NeZero o.p.B]
    (hpB : o.p.B = o.e.g.q.B) (hw1 : 1 ≤ w) (hnw : o.e.g.q.n < 2 ^ w) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (τP bP τB bB τC bC jP jC : ℕ) {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (ν : PMF Trace) (u0 : Fin o.e.g.q.n → Fin K)
    (hOt : ∀ t, h4 o.p jP τP bP jB τB bB jC τC bC (Ot o jP τP bP τB bB jC τC bC t) = t)
    (hloc : ∀ (κ : Equiv.Perm (Word w)) t d, κ.symm d = d →
      (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).1 d =
          (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC t).1 d ∧
      (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).2.1 d =
          (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC t).2.1 d ∧
      (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).2.2.1 d =
          (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC t).2.2.1 d ∧
      (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).2.2.2 d =
          (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC t).2.2.2 d)
    (hE3 : ∀ (h : LHist w)
        (f : (Fin o.e.g.m → Option (Fin o.e.g.q.n)) × (Fin o.e.g.m → Option (Fin o.e.g.q.n)))
        (ω : OmW o (jB := jB) (jC' := jC') (m := m) jP jC Λ),
      GdL o.e.g (ω.1.1, ω.2.1, u0) →
      fW o τP bP τB bB τC bC jP jC StP stp StC adv.input ω = f →
      realP adv.next (nxA (ansI adv) (LTH o.p LTP' LTB LTC'))
          (HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC) adv.input ω.2) T [] h ≠ 0 →
      ∃ τ : (Fin o.e.g.q.B → Z₁) → Equiv.Perm (Fin o.e.g.q.n),
        ∀ z ∈ (nuR o (κE₁ := κE₁) hpB (LBW o τP bP τB bB τC bC jP jC adv.input lay ω)
            (stW o adv hpB τP bP τB bB τC bC jP jC StP stp StC ω h)).support,
          RDin o (θ₁ := θ₁) hpB hn ι (LBW o τP bP τB bB τC bC jP jC adv.input lay ω)
              (stW o adv hpB τP bP τB bB τC bC jP jC StP stp StC ω h) z =
            maskX adv.input (queried adv h) f ∘ ⇑(τ z)) :
    ∀ (tb₀ : Trace) (h : LHist w)
        (f : (Fin o.e.g.m → Option (Fin o.e.g.q.n)) × (Fin o.e.g.m → Option (Fin o.e.g.q.n)))
        (e : Fin o.e.g.q.n → Elem w),
      ∑' ω, (muW o (m := m) (jB := jB) (jC' := jC') jP jC Λ ν) ω *
          (if GdL o.e.g (ω.1.1, ω.2.1, u0) ∧ tbW o tbP tb ω.1 = tb₀ ∧
              fW o τP bP τB bB τC bC jP jC StP stp StC adv.input ω = f then
            realP adv.next (nxA (ansI adv) (LTH o.p LTP' LTB LTC'))
              (HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf)
                jP τP bP τB bB jC τC bC) adv.input ω.2) T [] h *
            ExW o (κE₁ := κE₁) (θ₁ := θ₁) adv hpB hn ι τP bP τB bB τC bC jP jC StP lay stp StC ω h e
          else 0) ≤
        ∑' ω, (muW o (m := m) (jB := jB) (jC' := jC') jP jC Λ ν) ω *
          (if GdL o.e.g (ω.1.1, ω.2.1, u0) ∧ tbW o tbP tb ω.1 = tb₀ ∧
              fW o τP bP τB bB τC bC jP jC StP stp StC adv.input ω = f then
            realP adv.next (nxA (ansI adv) (LTH o.p LTP' LTB LTC'))
              (HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf)
                jP τP bP τB bB jC τC bC) adv.input ω.2) T [] h *
            exI adv.input (queried adv h) f e
          else 0) := by
  intro tb₀ h f e
  have key := hX_W hw1 hnw adv.input hJ (queried adv h) f
    (muW o (m := m) (jB := jB) (jC' := jC') jP jC Λ ν)
    (fun κ γ ω => muW_act o jP jC Λ ν κ γ ω)
    (fun p L0 => GdL o.e.g (p.1, L0, u0)) (fun p => tbW o tbP tb p = tb₀)
    (fW o τP bP τB bB τC bC jP jC StP stp StC adv.input)
    (fun ω => realP adv.next (nxA (ansI adv) (LTH o.p LTP' LTB LTC'))
      (HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC) adv.input ω.2) T [] h)
    (fun ω => ExW o (κE₁ := κE₁) (θ₁ := θ₁) adv hpB hn ι τP bP τB bB τC bC jP jC StP lay stp StC ω h)
    (fun γ hγ ω _ _ hf => fW_act o τP bP τB bB τC bC jP jC hOt StP stp StC adv.input hJ
      (queried adv h) f γ hγ ω hf)
    (fun γ hγ ω _ _ _ => hR_act o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC) hloc adv hJ (ansI adv)
      (LTH o.p LTP' LTB LTC') T h f γ hγ ω.2)
    (fun ω h1 _ hf hr => hrep_of o adv hJ hpB hn ι τP bP τB bB τC bC jP jC hOt StP lay stp StC h f ω
      (hE3 h f ω h1 hf hr)) e
  convert key
end outer
end CombX.C6XH
end
section
set_option autoImplicit false
namespace CombX.C6XK
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.JunkB CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost CombX.C6Mass CombX.C6Orun CombX.C6LkInst CombX.C6Lazy OblivRAMLib2.SecXCond CombX.SpecS CombX.C6Clip CombX.C6Data CombX.C6Ans CombX.C6Count
open OblivCircuit (Rec readRecs Circuit)
open OblivCircuit (uprob)
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6Lz
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6Lz CombX.C6W CombX.C6E
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6GlueA CombX.C6Lz CombX.C6W CombX.C6E CombX.C6WE
open scoped ENNReal
open CombX.C6XW CombX.C6XA CombX.C6XB CombX.C6X CombX.C6L3 CombX.C6XH
variable {w : ℕ}
theorem relF_spec {n N m : ℕ} (J : Fin n → Elem w) (S : Fin N → Elem w)
    (A : Fin m → Option (Fin N)) (p : Fin m) (i : Fin n) (h : relF J S A p = some i) :
    ∃ x, A p = some x ∧ (S x).isSome ∧ J i = S x := by
  classical
  unfold relF at h
  rcases hA : A p with _ | x
  · rw [hA] at h; exact absurd h (by simp)
  · rw [hA] at h
    simp only [Option.bind_some] at h
    unfold idxE at h
    split_ifs at h with hex
    · cases h
      exact ⟨x, rfl, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2⟩
theorem relF_isSome {n N m : ℕ} (J : Fin n → Elem w) (S : Fin N → Elem w)
    (A : Fin m → Option (Fin N)) (p : Fin m) (i : Fin n) (h : relF J S A p = some i) :
    (J i).isSome := by
  obtain ⟨x, -, hs, he⟩ := relF_spec J S A p i h
  rw [he]; exact hs
theorem relF_inj {n N m : ℕ} (J : Fin n → Elem w) (S : Fin N → Elem w) (hS : DistinctKeys S)
    (A : Fin m → Option (Fin N)) (hA : ∀ p q x, A p = some x → A q = some x → p = q)
    (p q : Fin m) (i : Fin n) (hp : relF J S A p = some i) (hq : relF J S A q = some i) :
    p = q := by
  obtain ⟨x, hx, hs, he⟩ := relF_spec J S A p i hp
  obtain ⟨y, hy, -, he'⟩ := relF_spec J S A q i hq
  obtain ⟨⟨k, v⟩, hkv⟩ := Option.isSome_iff_exists.mp hs
  have h1 : S y = some (k, v) := by rw [← he', he, hkv]
  have hxy := hS x y k v v hkv h1
  subst hxy
  exact hA p q x hx hy
theorem canon_inj {n m : ℕ} (St : Finset (Fin n)) (p q : Fin m) (x : Fin n)
    (hp : OblivRAMLib2.SecXComb.canon m St p = some x)
    (hq : OblivRAMLib2.SecXComb.canon m St q = some x) : p = q := by
  unfold OblivRAMLib2.SecXComb.canon at hp hq
  split_ifs at hp hq with h1 h2
  · cases hp
    have := OblivRAMLib2.SecXComb.e0_inj St (Option.some.inj hq)
    exact Fin.ext (by simpa using (congrArg Fin.val this).symm)
section outer
variable (o : OG w)
  {L m : ℕ} {jP' jB jC' : ℕ} {Z₁ : Type}
  {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teP' teB teC' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {LTB : SmallX.Bins jB → Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  {κE₁ : (Fin L → Bool) → PMF Z₁} {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
theorem fW_PlOK (τP bP τB bB τC bC jP jC : ℕ) {Λ : Type} [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (I : Fin o.e.g.q.n → Elem w) (hJ : DistinctKeys I)
    (ω : OmW o (jB := jB) (jC' := jC') (m := m) jP jC Λ) :
    CombX.C6Glue.PlOK I (fW o τP bP τB bB τC bC jP jC StP stp StC I ω) := by
  obtain ⟨⟨βv, cs⟩, L0, t, π, ψ⟩ := ω
  have hD1 := CombX.PileLat.pIn_distinct o.e.g (βfun o.e.g βv) I L0 π hJ
  have hD2 : DistinctKeys (ICof o.e.g (βfun o.e.g βv) (βfun_lt o.e.g βv) I L0 stp
      (HB := fun O => O ∘ tagF τB bB) (Ot o jP τP bP τB bB jC τC bC t) π cs) :=
    combI_distinct o.e.g I hJ _ _ (fun j p p' i h1 h2 =>
      ((cLof cs j).2).injective (hstp _ _ _ _ i h1 h2))
  refine ⟨fun p q i hp hq => relF_inj I _ hD1 _ (fun p q x => canon_inj _ p q x) p q i hp hq,
    fun p q i hp hq => relF_inj I _ hD2 _ (fun p q x => canon_inj _ p q x) p q i hp hq,
    fun p q i hp hq => ?_, fun p i hp => relF_isSome I _ _ p i hp,
    fun p i hp => relF_isSome I _ _ p i hp⟩
  obtain ⟨x, -, hs, he⟩ := relF_spec I _ _ p i hp
  obtain ⟨y, -, hs', he'⟩ := relF_spec I _ _ q i hq
  obtain ⟨kv, hkv⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨kv', hkv'⟩ := Option.isSome_iff_exists.mp hs'
  obtain ⟨h1, r, hr⟩ := CombX.C6Data.pIn_some o.e.g _ (βfun_lt o.e.g βv) I L0 π x kv hkv
  obtain ⟨i', s, hi's, hi'⟩ := CombX.C6Data.ICof_some o.e.g _ (βfun_lt o.e.g βv) I L0 stp _ π cs y kv' hkv'
  have e1 : I i = some kv := by rw [he, hkv]
  have e2 : I i = some kv' := by rw [he', hkv']
  obtain ⟨k, v⟩ := kv
  obtain ⟨k', v'⟩ := kv'
  have hkk : k = k' := by rw [e1] at e2; exact (Prod.mk.inj (Option.some.inj e2)).1
  subst hkk
  have a1 := hJ _ _ k v v h1 e1
  have a2 := hJ _ _ k v' v' hi' e2
  rw [a1] at hr
  rw [a2] at hi's
  rw [hr] at hi's
  exact absurd hi's (by simp)
theorem kapW_ok [iB : NeZero o.e.g.q.B] [iBp : NeZero o.p.B] {K : ℕ} (hpB : o.p.B = o.e.g.q.B)
    (τP bP τB bB τC bC jP jC : ℕ) {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (ν : PMF Trace) (u0 : Fin o.e.g.q.n → Fin K) :
    KernelOK (kapG (fun _ => muW o (m := m) (jB := jB) (jC' := jC') jP jC Λ ν)
          (fun I ω => GdL o.e.g (ω.1.1, ω.2.1, u0) ∧ DistinctKeys I)
          (fun I ω => HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf)
            jP τP bP τB bB jC τC bC) I ω.2)
          (fun _ ω => tbW o tbP tb ω.1)
          (fun I ω => PMF.pure (fW o τP bP τB bB τC bC jP jC StP stp StC I ω))
          (LTH o.p LTP' LTB LTC')) :=
  CombX.C6Glue.kapG_ok _ _ _ _ _ _ fun I ω hG f hf => by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hf
    subst hf
    exact fW_PlOK o τP bP τB bB τC bC jP jC StP stp hstp StC I hG.2 ω
end outer
end CombX.C6XK
end
section
set_option autoImplicit false
namespace CombX.C6XE3
open OblivHT
variable {w n : ℕ}
open Classical in
theorem perm_of_vals (x y : Fin n → Elem w)
    (hx : ∀ p q kv, x p = some kv → x q = some kv → p = q)
    (hy : ∀ p q kv, y p = some kv → y q = some kv → p = q)
    (hxy : ∀ kv, (∃ p, x p = some kv) ↔ (∃ i, y i = some kv)) :
    ∃ τ : Equiv.Perm (Fin n), x = y ∘ ⇑τ := by
  have hex : ∀ p : {p // (x p).isSome}, ∃ i, y i = x p.1 := by
    intro p
    obtain ⟨kv, hkv⟩ := Option.isSome_iff_exists.mp p.2
    obtain ⟨i, hi⟩ := (hxy kv).mp ⟨p.1, hkv⟩
    exact ⟨i, by rw [hi, hkv]⟩
  let F : {p // (x p).isSome} → {i // (y i).isSome} := fun p =>
    ⟨Classical.choose (hex p), by rw [Classical.choose_spec (hex p)]; exact p.2⟩
  have hF : ∀ p, y (F p).1 = x p.1 := fun p => Classical.choose_spec (hex p)
  have hbij : Function.Bijective F := by
    constructor
    · intro p q hpq
      have e : x p.1 = x q.1 := by rw [← hF p, ← hF q, hpq]
      obtain ⟨kv, hkv⟩ := Option.isSome_iff_exists.mp p.2
      exact Subtype.ext (hx p.1 q.1 kv hkv (by rw [← e, hkv]))
    · intro i
      obtain ⟨kv, hkv⟩ := Option.isSome_iff_exists.mp i.2
      obtain ⟨p, hp⟩ := (hxy kv).mpr ⟨i.1, hkv⟩
      have hps : (x p).isSome := by rw [hp]; rfl
      refine ⟨⟨p, hps⟩, Subtype.ext ?_⟩
      exact hy _ _ kv (by rw [hF ⟨p, hps⟩, hp]) hkv
  let e := Equiv.ofBijective F hbij
  have hc : Fintype.card {p // ¬ (x p).isSome} = Fintype.card {i // ¬ (y i).isSome} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr e]
  let e' := Fintype.equivOfCardEq hc
  refine ⟨Equiv.subtypeCongr e e', funext fun p => ?_⟩
  simp only [Function.comp_apply]
  by_cases hp : (x p).isSome
  · simp only [Equiv.subtypeCongr, Equiv.trans_apply]
    rw [Equiv.sumCompl_symm_apply_of_pos (p := fun q => (x q).isSome = true) (a := p) hp]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (hF ⟨p, hp⟩).symm
  · simp only [Equiv.subtypeCongr, Equiv.trans_apply]
    rw [Equiv.sumCompl_symm_apply_of_neg (p := fun q => (x q).isSome = true) (a := p) hp]
    simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    have h1 : x p = none := by simpa using hp
    have h2 := (e' ⟨p, hp⟩).2
    have h3 : y (e' ⟨p, hp⟩).1 = none := by simpa using h2
    rw [h1, h3]
end CombX.C6XE3
end
section
set_option autoImplicit false
namespace CombX.C6XE4
open OblivRAM OblivHT CombX.ExtSrc
variable {w : ℕ}
def DistR {n : ℕ} (x : Fin n → Elem w) : Prop :=
  ∀ p q kv, x p = some kv → x q = some kv → p = q
def HasV {n : ℕ} (x : Fin n → Elem w) (kv : Word w × Word w) : Prop := ∃ p, x p = some kv
theorem dist_of_keys {n : ℕ} (x : Fin n → Elem w) (h : DistinctKeys x) : DistR x :=
  fun p q kv hp hq => h p q kv.1 kv.2 kv.2 hp hq
theorem unv_some {n : ℕ} (X : Fin n → Elem w) (Q : List (Option (Word w))) (s : Fin n)
    (kv : Word w × Word w) : unvisited X Q s = some kv ↔ X s = some kv ∧ some kv.1 ∉ Q := by
  classical
  obtain ⟨k, v⟩ := kv
  unfold unvisited
  rcases h : X s with _ | ⟨k', v'⟩
  · simp
  · simp only
    split_ifs with hq
    · simp only [false_iff, not_and, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩ hq'; exact hq' hq
    · simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, hq⟩
      · rintro ⟨⟨rfl, rfl⟩, -⟩; exact ⟨rfl, rfl⟩
theorem dist_unv {n : ℕ} (X : Fin n → Elem w) (Q : List (Option (Word w))) (h : DistR X) :
    DistR (unvisited X Q) := fun p q kv hp hq =>
  h p q kv ((unv_some X Q p kv).mp hp).1 ((unv_some X Q q kv).mp hq).1
section outA
variable {μ L : ℕ} (ℓ : Fin L → Option (Fin μ)) (X : Fin μ → Elem w) (θ : Fin μ → Option (Fin L))
theorem outArr_has (hθs : ∀ t, SmallX.marks ℓ X t = true → ∃ p, θ p = some t)
    (kv : Word w × Word w) :
    HasV (SmallX.outArr ℓ X θ) kv ↔ ∃ s, X s = some kv ∧ ∃ t, ℓ t = some s := by
  constructor
  · rintro ⟨p, hp⟩
    unfold SmallX.outArr at hp
    rcases h1 : θ p with _ | t
    · rw [h1] at hp; exact absurd hp (by simp)
    rw [h1] at hp
    simp only [Option.bind_some] at hp
    rcases h2 : ℓ t with _ | s
    · rw [h2] at hp; exact absurd hp (by simp)
    rw [h2] at hp
    exact ⟨s, hp, t, h2⟩
  · rintro ⟨s, hs, t, ht⟩
    have hm : SmallX.marks ℓ X t = true := by
      unfold SmallX.marks; rw [ht]; simp [hs]
    obtain ⟨p, hp⟩ := hθs t hm
    refine ⟨p, ?_⟩
    unfold SmallX.outArr; rw [hp]; simp [ht, hs]
theorem outArr_dist (hℓ : ∀ t t' s, ℓ t = some s → ℓ t' = some s → t = t')
    (hθi : ∀ p q t, θ p = some t → θ q = some t → p = q) (hX : DistR X) :
    DistR (SmallX.outArr ℓ X θ) := by
  intro p q kv hp hq
  unfold SmallX.outArr at hp hq
  rcases h1 : θ p with _ | t
  · rw [h1] at hp; exact absurd hp (by simp)
  rcases h1' : θ q with _ | t'
  · rw [h1'] at hq; exact absurd hq (by simp)
  rw [h1] at hp; rw [h1'] at hq
  simp only [Option.bind_some] at hp hq
  rcases h2 : ℓ t with _ | s
  · rw [h2] at hp; exact absurd hp (by simp)
  rcases h2' : ℓ t' with _ | s'
  · rw [h2'] at hq; exact absurd hq (by simp)
  rw [h2] at hp; rw [h2'] at hq
  simp only [Option.bind_some] at hp hq
  have e1 : s = s' := hX s s' kv hp hq
  subst e1
  have e2 : t = t' := hℓ t t' s h2 h2'
  subst e2
  exact hθi p q t h1 h1'
theorem cntM_marks_le (hℓ : ∀ t t' s, ℓ t = some s → ℓ t' = some s → t = t') :
    SmallX.cntM (SmallX.marks ℓ X) ≤ μ := by
  classical
  unfold SmallX.cntM
  have hs : ∀ t ∈ Finset.univ.filter (fun t => SmallX.marks ℓ X t = true), (ℓ t).isSome := by
    intro t ht
    have ht' : SmallX.marks ℓ X t = true := (Finset.mem_filter.mp ht).2
    unfold SmallX.marks at ht'
    rcases h : ℓ t with _ | s
    · rw [h] at ht'; simp at ht'
    · rfl
  calc _ ≤ ((Finset.univ : Finset (Fin μ)).map Function.Embedding.some).card := by
        refine Finset.card_le_card_of_injOn (fun t => ℓ t) (fun t ht => ?_) ?_
        · obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp (hs t ht)
          simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
            Function.Embedding.some_apply]
          exact ⟨s, hs'.symm⟩
        · intro t ht t' ht' e
          obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp (hs t ht)
          exact hℓ t t' s hs' (by simp only at e; rw [← e, hs'])
    _ = μ := by simp
end outA
section dcat
variable {nP B nB nC N : ℕ} (XP : Fin nP → Elem w) (XB : Fin B → Fin nB → Elem w)
  (XC : Fin nC → Elem w) (ι : Fin N → SrcI nP B nB nC)
theorem dcat_has (hι : Function.Surjective ι) (kv : Word w × Word w) :
    HasV (Dcat XP XB XC ι) kv ↔ HasV XP kv ∨ (∃ u, HasV (XB u) kv) ∨ HasV XC kv := by
  constructor
  · rintro ⟨j, hj⟩
    unfold Dcat at hj
    rcases h : ι j with i | ⟨u, s⟩ | i
    · rw [h] at hj; exact Or.inl ⟨i, hj⟩
    · rw [h] at hj; exact Or.inr (Or.inl ⟨u, s, hj⟩)
    · rw [h] at hj; exact Or.inr (Or.inr ⟨i, hj⟩)
  · rintro (⟨i, hi⟩ | ⟨u, s, hs⟩ | ⟨i, hi⟩)
    · obtain ⟨j, hj⟩ := hι (Sum.inl i)
      exact ⟨j, by unfold Dcat; rw [hj]; exact hi⟩
    · obtain ⟨j, hj⟩ := hι (Sum.inr (Sum.inl (u, s)))
      exact ⟨j, by unfold Dcat; rw [hj]; exact hs⟩
    · obtain ⟨j, hj⟩ := hι (Sum.inr (Sum.inr i))
      exact ⟨j, by unfold Dcat; rw [hj]; exact hi⟩
theorem dcat_dist (hι : Function.Injective ι) (hP : DistR XP)
    (hB : ∀ u u' s s' kv, XB u s = some kv → XB u' s' = some kv → u = u' ∧ s = s')
    (hC : DistR XC)
    (hPB : ∀ i u s kv, XP i = some kv → XB u s = some kv → False)
    (hPC : ∀ i i' kv, XP i = some kv → XC i' = some kv → False)
    (hBC : ∀ u s i kv, XB u s = some kv → XC i = some kv → False) :
    DistR (Dcat XP XB XC ι) := by
  intro p q kv hp hq
  apply hι
  unfold Dcat at hp hq
  rcases h1 : ι p with i | ⟨u, s⟩ | i <;> rw [h1] at hp <;>
    rcases h2 : ι q with i' | ⟨u', s'⟩ | i' <;> rw [h2] at hq
  · rw [hP i i' kv hp hq]
  · exact (hPB i u' s' kv hp hq).elim
  · exact (hPC i i' kv hp hq).elim
  · exact (hPB i' u s kv hq hp).elim
  · obtain ⟨e1, e2⟩ := hB u u' s s' kv hp hq
    rw [e1, e2]
  · exact (hBC u s i' kv hp hq).elim
  · exact (hPC i' i kv hq hp).elim
  · exact (hBC u' s' i kv hq hp).elim
  · rw [hC i i' kv hp hq]
end dcat
open Classical in
theorem tc_vals (hw : 1 ≤ w) {N n : ℕ} (hN : N < 2 ^ w) (hn : n ≤ N) (D : Fin N → Elem w)
    (hc : (Finset.univ.filter fun j => (D j).isSome = true).card ≤ n) :
    (DistR D → DistR (fun i : Fin n =>
        D (CombX.Compact.σTC w N (fun j => (D j).isSome) ⟨i.val, by omega⟩))) ∧
      ∀ kv, HasV (fun i : Fin n =>
        D (CombX.Compact.σTC w N (fun j => (D j).isSome) ⟨i.val, by omega⟩)) kv ↔ HasV D kv := by
  set σ := CombX.Compact.σTC w N (fun j => (D j).isSome) with hσ
  set x : Fin N → OblivCircuit.Rec w 3 := fun j => encElem (D j) with hx
  have htc := (CombX.Compact.tc_out N hN x (Classical.arbitrary _)).2
  have hmks : CombX.Compact.mks x = fun j => (D j).isSome := CombX.ExtRec.mks_enc hw D
  rw [hmks, ← hσ] at htc
  have hmk : ∀ j, CombX.Compact.mkC (OptCompact.header (by norm_num) (x j)) = (D j).isSome :=
    fun j => CombX.PileIn.mkC_enc hw (D j)
  have htail : ∀ i : Fin N, n ≤ i.val → D (σ i) = none := by
    intro i hi
    have hc' : (Finset.univ.filter fun j =>
        CombX.Compact.mkC (OptCompact.header (by norm_num) (x j)) = true).card ≤ n := by
      simp only [hmk]; exact hc
    have := CombX.PileIn.tc_tail _ x (x ∘ ⇑σ) htc n hc' i hi
    simp only [Function.comp_apply, hmk] at this
    simpa using this
  refine ⟨fun hD p q kv hp hq => ?_, fun kv => ⟨fun ⟨p, hp⟩ => ⟨_, hp⟩, fun ⟨j, hj⟩ => ?_⟩⟩
  · have := σ.injective (hD _ _ kv hp hq)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · by_cases hlt : (σ.symm j).val < n
    · refine ⟨⟨(σ.symm j).val, hlt⟩, ?_⟩
      show D (σ ⟨(σ.symm j).val, _⟩) = some kv
      simp [hj]
    · have := htail (σ.symm j) (by omega)
      simp only [Equiv.apply_symm_apply] at this
      rw [this] at hj; exact absurd hj (by simp)
theorem perm_of_has {n : ℕ} (x y : Fin n → Elem w) (hx : DistR x) (hy : DistR y)
    (hxy : ∀ kv, HasV x kv ↔ HasV y kv) : ∃ τ : Equiv.Perm (Fin n), x = y ∘ ⇑τ :=
  CombX.C6XE3.perm_of_vals x y hx hy hxy
theorem card_real_le {N n : ℕ} (D : Fin N → Elem w) (hD : DistR D) (I : Fin n → Elem w)
    (hI : ∀ kv, HasV D kv → HasV I kv) :
    (Finset.univ.filter fun j => (D j).isSome = true).card ≤ n := by
  classical
  have hex : ∀ j ∈ Finset.univ.filter (fun j => (D j).isSome = true), ∃ i, I i = D j := by
    intro j hj
    obtain ⟨kv, hkv⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj).2
    obtain ⟨i, hi⟩ := hI kv ⟨j, hkv⟩
    exact ⟨i, by rw [hi, hkv]⟩
  rcases Nat.eq_zero_or_pos n with hn0 | hpos
  · subst hn0
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    obtain ⟨i, -⟩ := hex j hj
    exact i.elim0
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_le_card_of_injOn
          (fun j => if h : (D j).isSome = true then Classical.choose (hex j (by simpa using h))
            else ⟨0, hpos⟩) (fun _ _ => Finset.mem_univ _) ?_
        intro j hj j' hj' e
        have hj1 : (D j).isSome = true := (Finset.mem_filter.mp hj).2
        have hj1' : (D j').isSome = true := (Finset.mem_filter.mp hj').2
        simp only [hj1, hj1', dite_true] at e
        have c1 := Classical.choose_spec (hex j (by simpa using hj1))
        have c2 := Classical.choose_spec (hex j' (by simpa using hj1'))
        rw [e] at c1
        obtain ⟨kv, hkv⟩ := Option.isSome_iff_exists.mp hj1
        exact hD j j' kv hkv (by rw [← c2, c1, hkv])
    _ = n := by simp
end CombX.C6XE4
end
section
set_option autoImplicit false
namespace CombX.C6XE5
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.FictBins CombX.Roles CombX.PreSub CombX.PileIn CombX.SubIn CombX.PileLat CombX.CombSIn CombX.HybPost CombX.Look CombX.SpecPi CombX.Compact CombX.RoleMem CombX.BinsLat CombX.C6Count CombX.C6Ans CombX.C6Data CombX.C6WE CombX.C6E CombX.C6XE4
variable {w : ℕ}
theorem canon_mem {n m : ℕ} (St : Finset (Fin n)) (p : Fin m) (x : Fin n)
    (h : OblivRAMLib2.SecXComb.canon m St p = some x) : x ∈ St := by
  unfold OblivRAMLib2.SecXComb.canon at h
  split_ifs at h with h1
  cases h
  exact OblivRAMLib2.SecXComb.e0_mem St _
theorem canon_cover {n m : ℕ} (St : Finset (Fin n)) (hc : St.card ≤ m) (x : Fin n) (hx : x ∈ St) :
    ∃ p, OblivRAMLib2.SecXComb.canon m St p = some x := by
  obtain ⟨j, hj⟩ := OblivRAMLib2.SecXComb.e0_surj St x hx
  refine ⟨⟨j.val, lt_of_lt_of_le j.2 hc⟩, ?_⟩
  unfold OblivRAMLib2.SecXComb.canon
  rw [dif_pos j.2]
  exact congrArg some hj
theorem placed_relF_iff {n N m : ℕ} (J : Fin n → Elem w) (hJ : DistinctKeys J) (S : Fin N → Elem w)
    (St : Finset (Fin N)) (hc : St.card ≤ m) (i : Fin n) (kv : Word w × Word w)
    (hi : J i = some kv) :
    Placed (relF J S (OblivRAMLib2.SecXComb.canon m St)) i ↔ ∃ q ∈ St, S q = some kv := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨x, hx, -, he⟩ := CombX.C6XK.relF_spec J S _ p i hp
    exact ⟨x, canon_mem St p x hx, by rw [← he, hi]⟩
  · rintro ⟨q, hq, hS⟩
    obtain ⟨p, hp⟩ := canon_cover St hc q hq
    refine ⟨p, ?_⟩
    unfold relF
    rw [hp]
    simp only [Option.bind_some]
    have hex : ∃ i, (S q).isSome ∧ J i = S q := ⟨i, by rw [hS]; rfl, by rw [hi, hS]⟩
    unfold idxE
    rw [dif_pos hex]
    have h2 : J (Classical.choose hex) = some kv := (Classical.choose_spec hex).2.trans hS
    exact congrArg some (hJ _ _ kv.1 kv.2 kv.2 h2 hi)
section spec
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
  {jP : ℕ} (StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK)))
  {jB m L : ℕ} {Λ : Type} [iN : Nonempty Λ]
  (lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ))
  (stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ))
  {jC : ℕ} (StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m)))
  (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (cs : List (BCo Λ m))
noncomputable abbrev plB (u : Fin g.q.B) : Finset (Fin g.q.μ) :=
  OblivHTSpec.placedSet (stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O))
    (Xb g J (RoJ g β hβ π t) u)) (cLof cs u).1)
theorem ICof_placed (P : Fin (g.q.B * m)) (kv : Word w × Word w)
    (h : ICof g β hβ J t stp (HB := HB) O π cs P = some kv) :
    ∃ i s, RoJ g β hβ π t i = Sum.inl (jOf g P, s) ∧ J i = some kv ∧
      s ∈ plB g β hβ J t stp (HB := HB) O π cs (jOf g P) := by
  classical
  have e : ICof g β hβ J t stp (HB := HB) O π cs P =
      stS g J (RoJ g β hβ π t) (stp := stp) (HB O) (cLof cs (jOf g P)).1 (cLof cs (jOf g P)).2
        (jOf g P) (pOf g P) := rfl
  rw [e] at h
  unfold stS at h
  obtain ⟨s, hs1, hs⟩ := placeArr_some _ _ _ kv h
  obtain ⟨i, hi, hJ⟩ := Xb_some g J _ _ s kv hs
  refine ⟨i, s, hi, hJ, ?_⟩
  show s ∈ OblivHTSpec.placedSet _
  unfold OblivHTSpec.placedSet
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hs1⟩
theorem XBof_of (u : Fin g.q.B) (s : Fin g.q.μ) (kv : Word w × Word w)
    (h : XBof g β hβ J t stp (HB := HB) O π cs u s = some kv) :
    Xb g J (RoJ g β hβ π t) u s = some kv ∧ s ∉ plB g β hβ J t stp (HB := HB) O π cs u := by
  have hne : XBof g β hβ J t stp (HB := HB) O π cs u s ≠ none := by
    rw [h]; exact Option.some_ne_none _
  have hd := dropS_ne hne
  unfold XBof at h
  rw [dropS_eq hd.1] at h
  exact ⟨h, hd.1⟩
theorem XPof_of (q : Fin (g.q.n - g.q.nK)) (kv : Word w × Word w)
    (h : XPof g β J t StP (HP := HP) O π q = some kv) :
    pIn g β J t π q = some kv ∧ q ∉ StPof g β J t StP (HP := HP) O π := by
  have hne : XPof g β J t StP (HP := HP) O π q ≠ none := by rw [h]; exact Option.some_ne_none _
  have hd := dropS_ne hne
  unfold XPof at h
  rw [dropS_eq hd.1] at h
  exact ⟨h, hd.1⟩
theorem XCof_of (P : Fin (g.q.B * m)) (kv : Word w × Word w)
    (h : XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs P = some kv) :
    ICof g β hβ J t stp (HB := HB) O π cs P = some kv ∧
      P ∉ StCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs := by
  have hne : XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs P ≠ none := by
    rw [h]; exact Option.some_ne_none _
  have hd := dropS_ne hne
  unfold XCof at h
  rw [dropS_eq hd.1] at h
  exact ⟨h, hd.1⟩
theorem pX_false (hJ : DistinctKeys J) (q : Fin (g.q.n - g.q.nK)) (u : Fin g.q.B) (s : Fin g.q.μ)
    (kv : Word w × Word w) (h1 : pIn g β J t π q = some kv)
    (h2 : Xb g J (RoJ g β hβ π t) u s = some kv) : False :=
  pIn_notXb g β hβ J t π hJ q kv.1 kv.2 h1 u s kv.2 h2
theorem pI_false (hJ : DistinctKeys J) (q : Fin (g.q.n - g.q.nK)) (P : Fin (g.q.B * m))
    (kv : Word w × Word w) (h1 : pIn g β J t π q = some kv)
    (h2 : ICof g β hβ J t stp (HB := HB) O π cs P = some kv) : False := by
  obtain ⟨i, s, hi, hJi, -⟩ := ICof_placed g β hβ J t stp O π cs P kv h2
  obtain ⟨hq1, r, hr⟩ := pIn_some g β hβ J t π q kv h1
  have := hJ _ _ kv.1 kv.2 kv.2 hq1 hJi
  rw [this, hi] at hr
  exact absurd hr (by simp)
theorem xb_eq (hJ : DistinctKeys J) (u u' : Fin g.q.B) (s s' : Fin g.q.μ) (kv : Word w × Word w)
    (h1 : Xb g J (RoJ g β hβ π t) u s = some kv) (h2 : Xb g J (RoJ g β hβ π t) u' s' = some kv) :
    u = u' ∧ s = s' := by
  obtain ⟨i, hi, hJi⟩ := Xb_some g J _ u s kv h1
  obtain ⟨i', hi', hJi'⟩ := Xb_some g J _ u' s' kv h2
  have := hJ _ _ kv.1 kv.2 kv.2 hJi hJi'
  subst this
  rw [hi] at hi'
  have e := Sum.inl.inj hi'
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
theorem xI_false (hJ : DistinctKeys J) (u : Fin g.q.B) (s : Fin g.q.μ) (P : Fin (g.q.B * m))
    (kv : Word w × Word w) (h1 : XBof g β hβ J t stp (HB := HB) O π cs u s = some kv)
    (h2 : ICof g β hβ J t stp (HB := HB) O π cs P = some kv) : False := by
  obtain ⟨hx, hpl⟩ := XBof_of g β hβ J t stp O π cs u s kv h1
  obtain ⟨i, s', hi, hJi, hpl'⟩ := ICof_placed g β hβ J t stp O π cs P kv h2
  obtain ⟨i0, hi0, hJi0⟩ := Xb_some g J _ u s kv hx
  have := hJ _ _ kv.1 kv.2 kv.2 hJi0 hJi
  subst this
  rw [hi0] at hi
  have e := Sum.inl.inj hi
  have eu : u = jOf g P := congrArg Prod.fst e
  have es : s = s' := congrArg Prod.snd e
  subst eu; subst es
  exact hpl hpl'
end spec
end CombX.C6XE5
end
section
set_option autoImplicit false
namespace CombX.C6XE6
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.FictBins CombX.Roles CombX.PreSub CombX.PileIn CombX.SubIn CombX.PileLat CombX.CombSIn CombX.HybPost CombX.Look CombX.SpecPi CombX.Compact CombX.RoleMem CombX.BinsLat CombX.C6Count CombX.C6Ans CombX.C6Data CombX.C6WE CombX.C6E CombX.C6XE4 CombX.C6XE5 CombX.ExtSrc
variable {w : ℕ}
theorem hasK_el {n N : ℕ} (J : Fin n → Elem w) (hJ : DistinctKeys J) (X : Fin N → Elem w)
    (hX : Src J X) (i : Fin n) (k v : Word w) (hi : J i = some (k, v)) (h : HasK X k) :
    ∃ j, X j = some (k, v) := by
  obtain ⟨j, v', hj⟩ := h
  obtain ⟨i', hi'⟩ := hX j k v' hj
  have := hJ _ _ k v v' hi hi'
  subst this
  rw [hi] at hi'
  cases hi'
  exact ⟨j, hj⟩
section spec
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
  {jP : ℕ} (StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK)))
  {jB m L : ℕ} {Λ : Type} [iN : Nonempty Λ]
  (lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ))
  (stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ))
  {jC : ℕ} (StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m)))
  (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (cs : List (BCo Λ m))
noncomputable def fS (mS : ℕ) : (Fin mS → Option (Fin g.q.n)) × (Fin mS → Option (Fin g.q.n)) :=
  (relF J (pIn g β J t π) (OblivRAMLib2.SecXComb.canon mS (StPof g β J t StP (HP := HP) O π)),
    relF J (ICof g β hβ J t stp (HB := HB) O π cs)
      (OblivRAMLib2.SecXComb.canon mS (StCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs)))
theorem has_mask (hJ : DistinctKeys J) (Q : List (Option (Word w))) {mS : ℕ}
    (hcP : (StPof g β J t StP (HP := HP) O π).card ≤ mS)
    (hcC : (StCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs).card ≤ mS)
    (kv : Word w × Word w) :
    HasV (maskX J Q (fS g β hβ J t StP stp StC (HP := HP) (HB := HB) (HC := HC) O π cs mS)) kv ↔
      ∃ i, J i = some kv ∧ some kv.1 ∉ Q ∧
        ¬ (∃ q ∈ StPof g β J t StP (HP := HP) O π, pIn g β J t π q = some kv) ∧
        ¬ (∃ P ∈ StCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs,
          ICof g β hβ J t stp (HB := HB) O π cs P = some kv) := by
  classical
  constructor
  · rintro ⟨i, hi⟩
    unfold maskX at hi
    by_cases hpl : Placed (fS g β hβ J t StP stp StC (HP := HP) (HB := HB) (HC := HC) O π cs mS).1 i ∨
        Placed (fS g β hβ J t StP stp StC (HP := HP) (HB := HB) (HC := HC) O π cs mS).2 i
    · rw [if_pos hpl] at hi; exact absurd hi (by simp)
    · rw [if_neg hpl] at hi
      obtain ⟨hJi, hQ⟩ := (unv_some J Q i kv).mp hi
      refine ⟨i, hJi, hQ, fun h => hpl (Or.inl ?_), fun h => hpl (Or.inr ?_)⟩
      · exact (placed_relF_iff J hJ _ _ hcP i kv hJi).mpr h
      · exact (placed_relF_iff J hJ _ _ hcC i kv hJi).mpr h
  · rintro ⟨i, hJi, hQ, h1, h2⟩
    refine ⟨i, ?_⟩
    unfold maskX
    rw [if_neg]
    · exact (unv_some J Q i kv).mpr ⟨hJi, hQ⟩
    · rintro (h | h)
      · exact h1 ((placed_relF_iff J hJ _ _ hcP i kv hJi).mp h)
      · exact h2 ((placed_relF_iff J hJ _ _ hcC i kv hJi).mp h)
noncomputable def XBo {Z : Type} (θ : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L))
    (Q : List (Option (Word w))) (z : Fin g.q.B → Z) (u : Fin g.q.B) : Fin g.q.μ → Elem w :=
  SmallX.outArr (LBof g β hβ J t lay (HB := HB) O π cs u)
    (unvisited (XBof g β hβ J t stp (HB := HB) O π cs u) Q)
    (θ (SmallX.marks (LBof g β hβ J t lay (HB := HB) O π cs u)
      (unvisited (XBof g β hβ J t stp (HB := HB) O π cs u) Q)) (z u))
theorem dist_ICof (hJ : DistinctKeys J)
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p') :
    DistinctKeys (ICof g β hβ J t stp (HB := HB) O π cs) :=
  combI_distinct g J hJ (RoJ g β hβ π t)
    (fun j => stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J (RoJ g β hβ π t) j))
      (cLof cs j).1 ∘ ⇑(cLof cs j).2)
    (fun j _ _ i h1 h2 => (cLof cs j).2.injective (hstp _ _ _ _ i h1 h2))
open Classical in
noncomputable def ukR [iB : NeZero g.q.B] (k : Word w) : Fin g.q.B :=
  if h : ∃ x : Fin g.q.n × Fin g.q.B × Fin g.q.μ, (∃ v, J x.1 = some (k, v)) ∧
      RoJ g β hβ π t x.1 = Sum.inl (x.2.1, x.2.2) then (Classical.choose h).2.1 else 0
theorem ukR_spec [iB : NeZero g.q.B] (hJ : DistinctKeys J) :
    ∀ i k v, J i = some (k, v) → ∀ u s, RoJ g β hβ π t i = Sum.inl (u, s) →
      (ukR g β hβ J t π k).val = u.val := by
  classical
  intro i k v hi u s hr
  have h : ∃ x : Fin g.q.n × Fin g.q.B × Fin g.q.μ, (∃ v, J x.1 = some (k, v)) ∧
      RoJ g β hβ π t x.1 = Sum.inl (x.2.1, x.2.2) := ⟨(i, u, s), ⟨v, hi⟩, hr⟩
  unfold ukR
  rw [dif_pos h]
  obtain ⟨⟨v', hv'⟩, hr'⟩ := Classical.choose_spec h
  have e := hJ _ _ k v' v hv' hi
  rw [e, hr] at hr'
  have e2 := Sum.inl.inj hr'
  rw [← congrArg Prod.fst e2]
section bin
variable (hlay : ∀ hv l, SmallX.LayOK hv (lay hv l) (stp hv l)) {Z : Type}
  (κE : (Fin L → Bool) → PMF Z) (θ : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L))
  (hθ : CombX.ThetaOK2 κE θ) (Q : List (Option (Word w))) (z : Fin g.q.B → Z)
  (hz : ∀ u, z u ∈ (κE (SmallX.marks (LBof g β hβ J t lay (HB := HB) O π cs u)
      (unvisited (XBof g β hβ J t stp (HB := HB) O π cs u) Q))).support)
include hlay hθ hz in
theorem XBo_theta (u : Fin g.q.B) :
    (∀ t' t'' s, LBof g β hβ J t lay (HB := HB) O π cs u t' = some s →
        LBof g β hβ J t lay (HB := HB) O π cs u t'' = some s → t' = t'') ∧
      (∀ p q t', θ (SmallX.marks (LBof g β hβ J t lay (HB := HB) O π cs u)
          (unvisited (XBof g β hβ J t stp (HB := HB) O π cs u) Q)) (z u) p = some t' →
        θ (SmallX.marks (LBof g β hβ J t lay (HB := HB) O π cs u)
          (unvisited (XBof g β hβ J t stp (HB := HB) O π cs u) Q)) (z u) q = some t' → p = q) ∧
      (∀ t', SmallX.marks (LBof g β hβ J t lay (HB := HB) O π cs u)
          (unvisited (XBof g β hβ J t stp (HB := HB) O π cs u) Q) t' = true →
        ∃ p, θ (SmallX.marks (LBof g β hβ J t lay (HB := HB) O π cs u)
          (unvisited (XBof g β hβ J t stp (HB := HB) O π cs u) Q)) (z u) p = some t') := by
  have hL := hlay (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J (RoJ g β hβ π t) u))
    (cLof cs u).1
  have hθ' := hθ _ (cntM_marks_le _ _ hL.1) (z u) (hz u)
  exact ⟨hL.1, hθ'.1, hθ'.2.2⟩
include hlay hθ hz in
theorem XBo_has (u : Fin g.q.B) (kv : Word w × Word w) :
    HasV (XBo g β hβ J t lay stp (HB := HB) O π cs θ Q z u) kv ↔
      ∃ s, XBof g β hβ J t stp (HB := HB) O π cs u s = some kv ∧ some kv.1 ∉ Q := by
  have hT := XBo_theta g β hβ J t lay stp O π cs hlay κE θ hθ Q z hz u
  unfold XBo
  rw [outArr_has _ _ _ hT.2.2]
  constructor
  · rintro ⟨s, hs, -⟩
    exact ⟨s, (unv_some _ Q s kv).mp hs⟩
  · rintro ⟨s, hs, hQ⟩
    refine ⟨s, (unv_some _ Q s kv).mpr ⟨hs, hQ⟩, ?_⟩
    obtain ⟨hx, hpl⟩ := XBof_of g β hβ J t stp O π cs u s kv hs
    have hL := hlay (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J (RoJ g β hβ π t) u))
      (cLof cs u).1
    have hv : (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J (RoJ g β hβ π t) u) s).isSome :=
      by simp [OblivHTSpec.hvec, hx]
    rcases (hL.2.2.2 s).mp hv with ⟨t', ht'⟩ | ⟨p, hp⟩
    · exact ⟨t', ht'⟩
    · exfalso; apply hpl
      classical
      show s ∈ OblivHTSpec.placedSet _
      unfold OblivHTSpec.placedSet
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp⟩
include hlay hθ hz in
theorem tab_src (kv : Word w × Word w)
    (h : HasV (unvisited (XPof g β J t StP (HP := HP) O π) Q) kv ∨
      (∃ u, HasV (XBo g β hβ J t lay stp (HB := HB) O π cs θ Q z u) kv) ∨
      HasV (unvisited (XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs) Q) kv) :
    ∃ i, J i = some kv ∧ some kv.1 ∉ Q := by
  obtain ⟨k, v⟩ := kv
  rcases h with ⟨q, hq⟩ | ⟨u, hu⟩ | ⟨P, hP⟩
  · obtain ⟨hx, hQ⟩ := (unv_some _ Q q _).mp hq
    obtain ⟨i, hi⟩ := src_XPof g β J t StP O π q k v hx
    exact ⟨i, hi, hQ⟩
  · obtain ⟨s, hs, hQ⟩ := (XBo_has g β hβ J t lay stp O π cs hlay κE θ hθ Q z hz u _).mp hu
    obtain ⟨i, hi⟩ := src_XBof g β hβ J t stp O π cs u s k v hs
    exact ⟨i, hi, hQ⟩
  · obtain ⟨hx, hQ⟩ := (unv_some _ Q P _).mp hP
    obtain ⟨i, hi⟩ := src_XCof g β hβ J t stp StC O π cs P k v hx
    exact ⟨i, hi, hQ⟩
include hlay hθ hz in
theorem tab_iff [iB : NeZero g.q.B] (hJ : DistinctKeys J) (hw : 1 ≤ w) (hnw : g.q.n < 2 ^ w)
    (ht : t.length = g.q.B) (hs : t.sum = g.q.nK)
    (hG : ∀ j < g.q.B, Lf t j ≤ CombX.RouteA.cntL β g.q.n j ∧ Lf t j ≤ g.q.μ)
    {mS : ℕ} (hcP : (StPof g β J t StP (HP := HP) O π).card ≤ mS)
    (hcC : (StCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs).card ≤ mS)
    (i : Fin g.q.n) (kv : Word w × Word w) (hi : J i = some kv) (hQ : some kv.1 ∉ Q) :
    (HasV (unvisited (XPof g β J t StP (HP := HP) O π) Q) kv ∨
      (∃ u, HasV (XBo g β hβ J t lay stp (HB := HB) O π cs θ Q z u) kv) ∨
      HasV (unvisited (XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs) Q) kv) ↔
    (¬ (∃ q ∈ StPof g β J t StP (HP := HP) O π, pIn g β J t π q = some kv) ∧
      ¬ (∃ P ∈ StCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs,
        ICof g β hβ J t stp (HB := HB) O π cs P = some kv)) := by
  have hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p' :=
    fun hv l p p' i h1 h2 => (hlay hv l).2.1 p p' i h1 h2
  constructor
  · rintro (⟨q, hq⟩ | ⟨u, hu⟩ | ⟨P, hP⟩)
    · obtain ⟨hx, -⟩ := (unv_some _ Q q kv).mp hq
      obtain ⟨hpq, hqS⟩ := XPof_of g β J t StP O π q kv hx
      refine ⟨?_, ?_⟩
      · rintro ⟨q', hq', hp'⟩
        have := pIn_distinct g β J t π hJ q q' kv.1 kv.2 kv.2 hpq hp'
        subst this; exact hqS hq'
      · rintro ⟨P, -, hP⟩
        exact pI_false g β hβ J t stp O π cs hJ q P kv hpq hP
    · obtain ⟨s, hs', -⟩ := (XBo_has g β hβ J t lay stp O π cs hlay κE θ hθ Q z hz u kv).mp hu
      obtain ⟨hx, -⟩ := XBof_of g β hβ J t stp O π cs u s kv hs'
      refine ⟨?_, ?_⟩
      · rintro ⟨q', -, hp'⟩; exact pX_false g β hβ J t π hJ q' u s kv hp' hx
      · rintro ⟨P, -, hP⟩; exact xI_false g β hβ J t stp O π cs hJ u s P kv hs' hP
    · obtain ⟨hx, -⟩ := (unv_some _ Q P kv).mp hP
      obtain ⟨hIC, hPS⟩ := XCof_of g β hβ J t stp StC O π cs P kv hx
      refine ⟨?_, ?_⟩
      · rintro ⟨q', -, hp'⟩; exact pI_false g β hβ J t stp O π cs hJ q' P kv hp' hIC
      · rintro ⟨P', hP', hIC'⟩
        have := dist_ICof g β hβ J t stp O π cs hJ hstp P P' kv.1 kv.2 kv.2 hIC hIC'
        subst this; exact hPS hP'
  · rintro ⟨h1, h2⟩
    obtain ⟨k, v⟩ := kv
    have hc := cov_spec g β hβ J t StP stp StC O π cs hw hnw ht hs hG
      (OblivRAMLib2.SecXComb.canon mS (StPof g β J t StP (HP := HP) O π))
      (OblivRAMLib2.SecXComb.canon mS (StCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs))
      (fun q hq => canon_cover _ hcP q hq) (fun P hP => canon_cover _ hcC P hP)
      (ukR g β hβ J t π) (ukR_spec g β hβ J t π hJ) i k v hi
    rcases hc with h | h | h | h | h
    · obtain ⟨j, hj⟩ := hasK_el J hJ _ (src_XPof g β J t StP O π) i k v hi h
      exact Or.inl ⟨j, (unv_some _ Q j _).mpr ⟨hj, hQ⟩⟩
    · obtain ⟨j, hj⟩ := hasK_el J hJ _ (src_S1 g β J t π _) i k v hi h
      obtain ⟨q, hq, hpq⟩ := placeArr_some _ _ _ _ hj
      exact (h1 ⟨q, canon_mem _ _ _ hq, hpq⟩).elim
    · obtain ⟨j, hj⟩ := hasK_el J hJ _ (src_XBof g β hβ J t stp O π cs _) i k v hi h
      exact Or.inr (Or.inl ⟨_, (XBo_has g β hβ J t lay stp O π cs hlay κE θ hθ Q z hz _ (k, v)).mpr
        ⟨j, hj, hQ⟩⟩)
    · obtain ⟨j, hj⟩ := hasK_el J hJ _ (src_XCof g β hβ J t stp StC O π cs) i k v hi h
      exact Or.inr (Or.inr ⟨j, (unv_some _ Q j _).mpr ⟨hj, hQ⟩⟩)
    · obtain ⟨j, hj⟩ := hasK_el J hJ _ (src_S2 g β hβ J t stp O π cs _) i k v hi h
      obtain ⟨P, hP, hIP⟩ := placeArr_some _ _ _ _ hj
      exact (h2 ⟨P, canon_mem _ _ _ hP, hIP⟩).elim
include hlay hθ hz in
theorem spec_E3 [iB : NeZero g.q.B] (hJ : DistinctKeys J) (hw : 1 ≤ w) (hnw : g.q.n < 2 ^ w)
    (ht : t.length = g.q.B) (hs : t.sum = g.q.nK)
    (hG : ∀ j < g.q.B, Lf t j ≤ CombX.RouteA.cntL β g.q.n j ∧ Lf t j ≤ g.q.μ)
    {mS : ℕ} (hcP : (StPof g β J t StP (HP := HP) O π).card ≤ mS)
    (hcC : (StCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs).card ≤ mS)
    {N : ℕ} (ι : Fin N → SrcI (g.q.n - g.q.nK) g.q.B g.q.μ (g.q.B * m)) (hι : Function.Bijective ι) :
    DistR (Dcat (unvisited (XPof g β J t StP (HP := HP) O π) Q)
        (XBo g β hβ J t lay stp (HB := HB) O π cs θ Q z)
        (unvisited (XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs) Q) ι) ∧
      ∀ kv, HasV (Dcat (unvisited (XPof g β J t StP (HP := HP) O π) Q)
        (XBo g β hβ J t lay stp (HB := HB) O π cs θ Q z)
        (unvisited (XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs) Q) ι) kv ↔
        HasV (maskX J Q (fS g β hβ J t StP stp StC (HP := HP) (HB := HB) (HC := HC) O π cs mS)) kv := by
  have hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p' :=
    fun hv l p p' i h1 h2 => (hlay hv l).2.1 p p' i h1 h2
  have hXB := fun u kv => XBo_has g β hβ J t lay stp O π cs hlay κE θ hθ Q z hz u kv
  refine ⟨dcat_dist _ _ _ ι hι.1 ?_ ?_ ?_ ?_ ?_ ?_, fun kv => ?_⟩
  · exact dist_unv _ Q (dist_of_keys _ (dist_XPof g β J t StP O π hJ))
  · intro u u' p p' kv h1 h2
    obtain ⟨s, hs, -⟩ := (hXB u kv).mp ⟨p, h1⟩
    obtain ⟨s', hs', -⟩ := (hXB u' kv).mp ⟨p', h2⟩
    obtain ⟨hx, -⟩ := XBof_of g β hβ J t stp O π cs u s kv hs
    obtain ⟨hx', -⟩ := XBof_of g β hβ J t stp O π cs u' s' kv hs'
    obtain ⟨rfl, -⟩ := xb_eq g β hβ J t π hJ u u' s s' kv hx hx'
    refine ⟨rfl, ?_⟩
    have hT := XBo_theta g β hβ J t lay stp O π cs hlay κE θ hθ Q z hz u
    exact outArr_dist _ _ _ hT.1 hT.2.1
      (dist_unv _ Q (dist_of_keys _ (dist_XBof g β hβ J t stp O π cs hJ u))) p p' kv h1 h2
  · exact dist_unv _ Q (dist_of_keys _ (dist_XCof g β hβ J t stp StC O π cs hJ hstp))
  · intro q u p kv h1 h2
    obtain ⟨hx, -⟩ := (unv_some _ Q q kv).mp h1
    obtain ⟨hpq, -⟩ := XPof_of g β J t StP O π q kv hx
    obtain ⟨s, hs, -⟩ := (hXB u kv).mp ⟨p, h2⟩
    obtain ⟨hxb, -⟩ := XBof_of g β hβ J t stp O π cs u s kv hs
    exact pX_false g β hβ J t π hJ q u s kv hpq hxb
  · intro q P kv h1 h2
    obtain ⟨hx, -⟩ := (unv_some _ Q q kv).mp h1
    obtain ⟨hpq, -⟩ := XPof_of g β J t StP O π q kv hx
    obtain ⟨hy, -⟩ := (unv_some _ Q P kv).mp h2
    obtain ⟨hIC, -⟩ := XCof_of g β hβ J t stp StC O π cs P kv hy
    exact pI_false g β hβ J t stp O π cs hJ q P kv hpq hIC
  · intro u p P kv h1 h2
    obtain ⟨s, hs, -⟩ := (hXB u kv).mp ⟨p, h1⟩
    obtain ⟨hy, -⟩ := (unv_some _ Q P kv).mp h2
    obtain ⟨hIC, -⟩ := XCof_of g β hβ J t stp StC O π cs P kv hy
    exact xI_false g β hβ J t stp O π cs hJ u s P kv hs hIC
  · rw [dcat_has _ _ _ ι hι.2, has_mask g β hβ J t StP stp StC O π cs hJ Q hcP hcC]
    constructor
    · intro h
      obtain ⟨i, hi, hQ⟩ := tab_src g β hβ J t StP lay stp StC O π cs hlay κE θ hθ Q z hz kv h
      exact ⟨i, hi, hQ, (tab_iff g β hβ J t StP lay stp StC O π cs hlay κE θ hθ Q z hz hJ hw hnw
        ht hs hG hcP hcC i kv hi hQ).mp h⟩
    · rintro ⟨i, hi, hQ, h12⟩
      exact (tab_iff g β hβ J t StP lay stp StC O π cs hlay κE θ hθ Q z hz hJ hw hnw
        ht hs hG hcP hcC i kv hi hQ).mpr h12
end bin
end spec
end CombX.C6XE6
end
section
set_option autoImplicit false
namespace CombX.C6XE7
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.FictBins CombX.Roles CombX.PreSub CombX.PileIn CombX.SubIn CombX.PileLat CombX.CombSIn CombX.HybPost CombX.Look CombX.SpecPi CombX.Compact CombX.RoleMem CombX.BinsLat CombX.C6Count CombX.C6Ans CombX.C6Data CombX.C6WE CombX.C6E CombX.C6XE4 CombX.C6XE5 CombX.C6XE6 CombX.ExtSrc CombX.C6XB CombX.C6L3 CombX.C6W CombX.C6Clip CombX.OutM CombX.Outer140 CombX.C6Rw CombX.C6LkInst CombX.RealCloseQ OblivRAMLib2.Retag
variable {w : ℕ}
theorem dist_maskX {n m₁ m₂ : ℕ} (I : Fin n → Elem w) (hJ : DistinctKeys I)
    (Q : List (Option (Word w))) (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) :
    DistR (maskX I Q f) := by
  classical
  have h : ∀ i kv, maskX I Q f i = some kv → I i = some kv := by
    intro i kv hi
    unfold maskX at hi
    by_cases hp : Placed f.1 i ∨ Placed f.2 i
    · rw [if_pos hp] at hi; exact absurd hi (by simp)
    · rw [if_neg hp] at hi; exact ((unv_some I Q i kv).mp hi).1
  intro p q kv hp hq
  exact hJ p q kv.1 kv.2 kv.2 (h p kv hp) (h q kv hq)
section outer
variable (o : OG w) {L m : ℕ} {jB jC' : ℕ} {Z₁ : Type}
  {κE₁ : (Fin L → Bool) → PMF Z₁} {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
theorem DX_spec (adv : OblivHT.Adversary w o.e.g.q.n) (hpB : o.p.B = o.e.g.q.B)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (τP bP τB bB τC bC jP jC : ℕ) {Λ : Type} [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (ω : OmW o (jB := jB) (jC' := jC') (m := m) jP jC Λ) (h : LHist w) (z : Fin o.e.g.q.B → Z₁) :
    DX (θ' := θ₁) o.e hpB (fun u => LBW o τP bP τB bB τC bC jP jC adv.input lay ω (Fin.cast hpB u)) ι
        (stW o adv hpB τP bP τB bB τC bC jP jC StP stp StC ω h) z =
      Dcat (unvisited (XPof o.e.g (βfun o.e.g ω.1.1) adv.input ω.2.1 (clipF o.e.g.m StP)
          (HP := fun O => O ∘ tagF τP bP) (Ot o jP τP bP τB bB jC τC bC ω.2.2.1) ω.2.2.2.1)
          (queried adv h))
        (XBo o.e.g (βfun o.e.g ω.1.1) (βfun_lt o.e.g ω.1.1) adv.input ω.2.1 lay stp
          (HB := fun O => O ∘ tagF τB bB) (Ot o jP τP bP τB bB jC τC bC ω.2.2.1) ω.2.2.2.1 ω.1.2
          θ₁ (queried adv h) z)
        (unvisited (XCof o.e.g (βfun o.e.g ω.1.1) (βfun_lt o.e.g ω.1.1) adv.input ω.2.1 stp
          (clipF o.e.g.m StC) (HB := fun O => O ∘ tagF τB bB) (HC := fun O => O ∘ tagF τC bC)
          (Ot o jP τP bP τB bB jC τC bC ω.2.2.1) ω.2.2.2.1 ω.1.2) (queried adv h)) ι := rfl
open Classical in
theorem hE3_of [iB : NeZero o.e.g.q.B] (adv : OblivHT.Adversary w o.e.g.q.n)
    (hJ : DistinctKeys adv.input) (hpB : o.p.B = o.e.g.q.B) (hw1 : 1 ≤ w)
    (hnw : o.e.g.q.n < 2 ^ w) (hNT : o.e.NT < 2 ^ w) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (hι : Function.Bijective ι)
    (τP bP τB bB τC bC jP jC : ℕ) {Λ : Type} [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (hlay : ∀ hv l, SmallX.LayOK hv (lay hv l) (stp hv l)) (hθ : CombX.ThetaOK2 κE₁ θ₁)
    {K : ℕ} (u0 : Fin o.e.g.q.n → Fin K) (h : LHist w)
    (f : (Fin o.e.g.m → Option (Fin o.e.g.q.n)) × (Fin o.e.g.m → Option (Fin o.e.g.q.n)))
    (ω : OmW o (jB := jB) (jC' := jC') (m := m) jP jC Λ)
    (hG : GdL o.e.g (ω.1.1, ω.2.1, u0))
    (hf : fW o τP bP τB bB τC bC jP jC StP stp StC adv.input ω = f) :
    ∃ τ : (Fin o.e.g.q.B → Z₁) → Equiv.Perm (Fin o.e.g.q.n),
      ∀ z ∈ (nuR o (κE₁ := κE₁) hpB (LBW o τP bP τB bB τC bC jP jC adv.input lay ω)
          (stW o adv hpB τP bP τB bB τC bC jP jC StP stp StC ω h)).support,
        RDin o (θ₁ := θ₁) hpB hn ι (LBW o τP bP τB bB τC bC jP jC adv.input lay ω)
            (stW o adv hpB τP bP τB bB τC bC jP jC StP stp StC ω h) z =
          maskX adv.input (queried adv h) f ∘ ⇑(τ z) := by
  have key : ∀ z ∈ (nuR o (κE₁ := κE₁) hpB (LBW o τP bP τB bB τC bC jP jC adv.input lay ω)
      (stW o adv hpB τP bP τB bB τC bC jP jC StP stp StC ω h)).support,
      ∃ τ : Equiv.Perm (Fin o.e.g.q.n),
        RDin o (θ₁ := θ₁) hpB hn ι (LBW o τP bP τB bB τC bC jP jC adv.input lay ω)
            (stW o adv hpB τP bP τB bB τC bC jP jC StP stp StC ω h) z =
          maskX adv.input (queried adv h) f ∘ ⇑τ := by
    intro z hz
    have hz' := CombX.PiF.mem_support_piF _ _ z hz
    have hS := spec_E3 o.e.g (βfun o.e.g ω.1.1) (βfun_lt o.e.g ω.1.1) adv.input ω.2.1
      (clipF o.e.g.m StP) lay stp (clipF o.e.g.m StC) (HP := fun O => O ∘ tagF τP bP)
      (HB := fun O => O ∘ tagF τB bB) (HC := fun O => O ∘ tagF τC bC)
      (Ot o jP τP bP τB bB jC τC bC ω.2.2.1) ω.2.2.2.1 ω.1.2 hlay κE₁ θ₁ hθ (queried adv h) z hz'
      hJ hw1 hnw (gdL_len _ _ hG) (gdL_sum _ _ hG) hG.2 (mS := o.e.g.m)
      (clipF_ok _ _ _).1 (clipF_ok _ _ _).1 ι hι
    rw [← DX_spec o (θ₁ := θ₁) adv hpB ι τP bP τB bB τC bC jP jC StP lay stp StC ω h z] at hS
    have hfS : fS o.e.g (βfun o.e.g ω.1.1) (βfun_lt o.e.g ω.1.1) adv.input ω.2.1
        (clipF o.e.g.m StP) stp (clipF o.e.g.m StC) (HP := fun O => O ∘ tagF τP bP)
        (HB := fun O => O ∘ tagF τB bB) (HC := fun O => O ∘ tagF τC bC)
        (Ot o jP τP bP τB bB jC τC bC ω.2.2.1) ω.2.2.2.1 ω.1.2 o.e.g.m = f := hf
    rw [hfS] at hS
    obtain ⟨hD, hH⟩ := hS
    have hc := card_real_le _ hD (maskX adv.input (queried adv h) f) fun kv hk => (hH kv).mp hk
    have hT := tc_vals hw1 hNT hn _ hc
    exact perm_of_has _ _ (hT.1 hD) (dist_maskX _ hJ _ _) fun kv => (hT.2 kv).trans (hH kv)
  refine ⟨fun z => if hz : z ∈ (nuR o (κE₁ := κE₁) hpB
      (LBW o τP bP τB bB τC bC jP jC adv.input lay ω)
      (stW o adv hpB τP bP τB bB τC bC jP jC StP stp StC ω h)).support then
      Classical.choose (key z hz) else 1, fun z hz => ?_⟩
  simp only [dif_pos hz]
  exact Classical.choose_spec (key z hz)
end outer
end CombX.C6XE7
end
section
set_option autoImplicit false
namespace CombX.C7H
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.C6W CombX.C6Rw CombX.C6Orun CombX.OutM OblivRAMLib2.Retag
variable {w : ℕ}
theorem law4_unif (jP jB jC B : ℕ) [NeZero B] :
    law4 (w := w) jP jB jC B = PMF.uniformOfFintype _ := by
  unfold law4
  symm
  rw [OblivRAMLib.uniform_prod]
  refine congrArg _ (funext fun x => ?_)
  rw [OblivRAMLib.uniform_prod, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [OblivRAMLib.uniform_prod, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun z => ?_)
  rw [PMF.map_comp, PMF.map_comp]
  rfl
section outer
variable (o : OG w) {jB : ℕ}
theorem hOt_of (jP τP bP τB bB jC τC bC : ℕ)
    (hsurj : ∀ x, ∃ O, h4 o.p jP τP bP jB τB bB jC τC bC O = x) :
    ∀ t, h4 o.p jP τP bP jB τB bB jC τC bC (Ot o jP τP bP τB bB jC τC bC t) = t := fun t =>
  h4_lift4 _ t (hsurj t)
theorem phiW_eq (jP τP bP τB bB jC τC bC : ℕ)
    (hOt : ∀ t, h4 o.p jP τP bP jB τB bB jC τC bC (Ot o jP τP bP τB bB jC τC bC t) = t)
    (t : (Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) × (Word w → Fin (2 ^ jB) × Fin (2 ^ jB)) ×
      (Word w → Fin (2 ^ jC) × Fin (2 ^ jC)) × (Word w → Fin o.p.B)) :
    phiW o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB) (HCf := hshT jC τC bC)
      jP τP bP τB bB jC τC bC t = t := by
  have e := hOt t
  unfold h4 at e
  unfold phiW
  obtain ⟨t1, t2, t3, t4⟩ := t
  simp only [Prod.mk.injEq] at e ⊢
  exact ⟨e.1, e.2.1, e.2.2.1, trivial⟩
theorem hloc_hsh (jP τP bP τB bB jC τC bC : ℕ)
    (hOt : ∀ t, h4 o.p jP τP bP jB τB bB jC τC bC (Ot o jP τP bP τB bB jC τC bC t) = t) :
    ∀ (κ : Equiv.Perm (Word w)) t d, κ.symm d = d →
      (phiW o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB) (HCf := hshT jC τC bC) jP τP bP τB bB jC τC bC (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).1 d =
          (phiW o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB) (HCf := hshT jC τC bC) jP τP bP τB bB jC τC bC t).1 d ∧
      (phiW o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB) (HCf := hshT jC τC bC) jP τP bP τB bB jC τC bC (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).2.1 d =
          (phiW o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB) (HCf := hshT jC τC bC) jP τP bP τB bB jC τC bC t).2.1 d ∧
      (phiW o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB) (HCf := hshT jC τC bC) jP τP bP τB bB jC τC bC (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).2.2.1 d =
          (phiW o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB) (HCf := hshT jC τC bC) jP τP bP τB bB jC τC bC t).2.2.1 d ∧
      (phiW o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB) (HCf := hshT jC τC bC) jP τP bP τB bB jC τC bC (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).2.2.2 d =
          (phiW o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB) (HCf := hshT jC τC bC) jP τP bP τB bB jC τC bC t).2.2.2 d := by
  intro κ t d hd
  rw [phiW_eq o jP τP bP τB bB jC τC bC hOt, phiW_eq o jP τP bP τB bB jC τC bC hOt]
  simp [Function.comp_apply, hd]
theorem hφ_hsh [iBp : NeZero o.p.B] (jP τP bP τB bB jC τC bC : ℕ)
    (hOt : ∀ t, h4 o.p jP τP bP jB τB bB jC τC bC (Ot o jP τP bP τB bB jC τC bC t) = t) :
    (law4 (w := w) jP jB jC o.p.B).map
        (phiW o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB) (HCf := hshT jC τC bC)
          jP τP bP τB bB jC τC bC) =
      PMF.uniformOfFintype _ := by
  have e : phiW o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB) (HCf := hshT jC τC bC)
      jP τP bP τB bB jC τC bC = id := funext (phiW_eq o jP τP bP τB bB jC τC bC hOt)
  rw [e, PMF.map_id, law4_unif]
theorem hPf_H3 (jP τP bP τB bB jC τC bC : ℕ) :
    ∀ O O', H3 o.p jP τP bP jB τB bB jC τC bC O = H3 o.p jP τP bP jB τB bB jC τC bC O' →
      hshT (w := w) jP τP bP O = hshT jP τP bP O' := fun _ _ e => congrArg Prod.fst e
theorem hBf_H3 (jP τP bP τB bB jC τC bC : ℕ) :
    ∀ O O', H3 o.p jP τP bP jB τB bB jC τC bC O = H3 o.p jP τP bP jB τB bB jC τC bC O' →
      hshT (w := w) jB τB bB O = hshT jB τB bB O' := fun _ _ e => congrArg (fun x => x.2.1) e
theorem hCf_H3 (jP τP bP τB bB jC τC bC : ℕ) :
    ∀ O O', H3 o.p jP τP bP jB τB bB jC τC bC O = H3 o.p jP τP bP jB τB bB jC τC bC O' →
      hshT (w := w) jC τC bC O = hshT jC τC bC O' := fun _ _ e => congrArg (fun x => x.2.2) e
end outer
end CombX.C7H
end
section
set_option autoImplicit false
namespace CombX.C7L
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.C6W CombX.C6Rw CombX.C6Orun CombX.OutM OblivRAMLib2.Retag CombX.C6L3 CombX.C6XB CombX.C6XK CombX.C6XE7 CombX.C7H CombX.ExtSrc CombX.C6Glue CombX.C6Lz CombX.C6E CombX.C6LkInst CombX.RealCloseQ CombX.Outer140 CombX.C6WE CombX.C6Clip CombX.C6Unif CombX.ExtTail CombX.BadG CombX.SpecS CombX.RouteAll
variable {w : ℕ}
theorem hstp_of {μ L m : ℕ} {Λ β : Type}
    (lay : (Fin μ → Option β) → Λ → Fin L → Option (Fin μ))
    (stp : (Fin μ → Option β) → Λ → Fin m → Option (Fin μ))
    (hlay : ∀ hv l, SmallX.LayOK hv (lay hv l) (stp hv l)) :
    ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p' :=
  fun hv l p p' i h1 h2 => (hlay hv l).2.1 p p' i h1 h2
end CombX.C7L
end
section
set_option autoImplicit false
namespace CombX.R2Iota
open CombX.ExtSrc CombX.ExtRec CombX.ExtG CombX.BuildG
variable {w : ℕ}
def ιF (nP B nB nC N : ℕ) (hN : N = nP + (B * nB + nC)) (k : Fin N) : SrcI nP B nB nC :=
  if h : k.val < nP then .inl ⟨k.val, h⟩
  else if h' : k.val - nP < B * nB then
    .inr (.inl (⟨(k.val - nP) / nB, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h')⟩,
      ⟨(k.val - nP) % nB, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by
        rw [h0, Nat.mul_zero] at h'; omega)⟩))
  else .inr (.inr ⟨k.val - nP - B * nB, by have := k.2; omega⟩)
theorem ιF_inj (nP B nB nC N : ℕ) (hN : N = nP + (B * nB + nC)) :
    Function.Injective (ιF nP B nB nC N hN) := by
  intro a b hab
  apply Fin.ext
  unfold ιF at hab
  by_cases ha : a.val < nP <;> by_cases hb : b.val < nP
  · rw [dif_pos ha, dif_pos hb] at hab
    simpa using hab
  · rw [dif_pos ha, dif_neg hb] at hab; split_ifs at hab <;> cases hab
  · rw [dif_neg ha, dif_pos hb] at hab; split_ifs at hab <;> cases hab
  · rw [dif_neg ha, dif_neg hb] at hab
    by_cases ha' : a.val - nP < B * nB <;> by_cases hb' : b.val - nP < B * nB
    · rw [dif_pos ha', dif_pos hb'] at hab
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at hab
      have e1 := Nat.div_add_mod (a.val - nP) nB
      have e2 := Nat.div_add_mod (b.val - nP) nB
      rw [hab.1, hab.2] at e1
      omega
    · rw [dif_pos ha', dif_neg hb'] at hab; cases hab
    · rw [dif_neg ha', dif_pos hb'] at hab; cases hab
    · rw [dif_neg ha', dif_neg hb'] at hab
      simp only [Sum.inr.injEq, Fin.mk.injEq] at hab
      omega
theorem ιF_surj (nP B nB nC N : ℕ) (hN : N = nP + (B * nB + nC)) :
    Function.Surjective (ιF nP B nB nC N hN) := by
  rintro (i | ⟨u, i⟩ | i)
  · refine ⟨⟨i.val, by have := i.2; omega⟩, ?_⟩
    unfold ιF; rw [dif_pos i.2]
  · have hu := u.2; have hi := i.2
    have h1 : u.val * nB + i.val < B * nB := by
      have : (u.val + 1) * nB ≤ B * nB := Nat.mul_le_mul_right _ hu
      rw [Nat.add_mul, one_mul] at this; omega
    refine ⟨⟨nP + (u.val * nB + i.val), by omega⟩, ?_⟩
    unfold ιF
    rw [dif_neg (by simp), dif_pos (by simp only; omega)]
    have e : nP + (u.val * nB + i.val) - nP = i.val + nB * u.val := by rw [Nat.mul_comm]; omega
    simp only [e, Nat.add_mul_div_left _ _ (show 0 < nB by omega), Nat.div_eq_of_lt hi,
      Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  · have hi := i.2
    refine ⟨⟨nP + B * nB + i.val, by omega⟩, ?_⟩
    unfold ιF
    rw [dif_neg (by simp only; omega), dif_neg (by simp only; omega)]
    refine congrArg Sum.inr (congrArg Sum.inr (Fin.ext ?_))
    dsimp only; omega
theorem ιF_bij (nP B nB nC N : ℕ) (hN : N = nP + (B * nB + nC)) :
    Function.Bijective (ιF nP B nB nC N hN) :=
  ⟨ιF_inj nP B nB nC N hN, ιF_surj nP B nB nC N hN⟩
def sAbs (e : EG w) (nP nB : ℕ) (j : ℕ) : ℕ :=
  if j < nP then e.g.q.ovA + 3 * j
  else if j - nP < e.g.q.B * nB then
    e.g.q.binA + e.g.q.st * ((j - nP) / nB) + 3 * ((j - nP) % nB)
  else e.g.bC + 3 * (j - nP - e.g.q.B * nB)
theorem sRof_ιF (e : EG w) (nP nB nC : ℕ) (hN : e.NT = nP + (e.g.q.B * nB + nC)) (j : Fin e.NT) :
    sRof e (ιF nP e.g.q.B nB nC e.NT hN) j = sAbs e nP nB j.val := by
  unfold sRof sAbs ιF
  by_cases h1 : j.val < nP
  · simp only [dif_pos h1, if_pos h1]
  · by_cases h2 : j.val - nP < e.g.q.B * nB
    · simp only [dif_neg h1, dif_pos h2, if_neg h1, if_pos h2]
    · simp only [dif_neg h1, dif_neg h2, if_neg h1, if_neg h2]
theorem eaGeo_of (e : EG w) (nP nB nC : ℕ) (hN : e.NT = nP + (e.g.q.B * nB + nC))
    (hNA : e.NA = 3 * e.NT) (hdst : ∀ i < 3 * e.NT, e.dstA i = e.XA - e.g.q.binA + i)
    (hsrc : ∀ i < 3 * e.NT, e.srcA i = sAbs e nP nB (i / 3) + i % 3 - e.g.q.binA)
    (hge : ∀ j < e.NT, e.g.q.binA ≤ sAbs e nP nB j) :
    EAGeo e (sRof e (ιF nP e.g.q.B nB nC e.NT hN)) := by
  refine ⟨hNA, hdst, fun j c => ?_⟩
  have hj := j.2; have hc := c.2
  rw [hsrc _ (by omega), sRof_ιF]
  have e1 : (3 * j.val + c.val) / 3 = j.val := by omega
  have e2 : (3 * j.val + c.val) % 3 = c.val := by omega
  rw [e1, e2]
  have := hge j.val hj
  omega
end CombX.R2Iota
end
section
set_option autoImplicit false
namespace CombX.R2Inst
open OblivRAM CombX.BuildG CombX.ExtG CombX.OutM CombX.Look CombX.RouteAll CombX.CombSIn CombX.CopyORP CombX.R2Iota
variable {w : ℕ}
namespace Inp
variable (d : Inp w)
theorem bC_eq : d.bC = d.q.binA + d.cOff := by
  unfold bC cOff; rw [ovA_eq]; omega
theorem F330_eq (a b : ℕ) : F330 (d.eF a) = F330 (d.eF b) := rfl
end Inp
end CombX.R2Inst
end
section
set_option autoImplicit false
namespace CombX.R2Inst
open OblivRAM CombX.BuildG CombX.ExtG CombX.OutM CombX.Look CombX.RouteAll CombX.CombSIn CombX.CopyORP CombX.R2Iota CombX.CombBuild CombX.ExpORP CombX.ExtTail CombX.ExtSrc CombX.ExtRec CombX.ExtJunk
variable {w : ℕ}
namespace Inp
variable (d : Inp w)
theorem nK_eq : d.n - d.nK = d.nP := by
  unfold nK Params.nK; have := d.nP_le; unfold nP at this ⊢; omega
theorem st_ge : 3 * d.μ + 3 * d.mb ≤ d.st := by unfold st; omega
theorem binA_lt_ovA : d.q.binA + d.B * d.st ≤ d.q.ovA := by
  rw [d.ovA_eq, Nat.mul_comm]; omega
theorem ovA_ge : 3 * d.n + 6 * d.m ≤ d.q.ovA := by
  have := d.W0_ge; rw [d.ovA_eq, d.binA_eq]; omega
theorem cgeo : CGeo d.g d.mb d.cOff where
  hsrc := rfl
  hdst := rfl
  hNI := rfl
  hbC := d.bC_eq
  hst := d.st_ge
  hcO := by show d.st * d.B ≤ d.cOff; unfold cOff; omega
  hSpI := by show d.cOff + 3 * (d.B * d.mb) ≤ d.cOff + 3 * d.NC + 1; unfold NC; omega
  hSpC := by show 3 * (d.B * d.mb) ≤ d.SpC; unfold SpC NC; omega
theorem egeo : EGeo d.g (d.q.ovA + 3 * (d.n - d.nK)) (d.bC + 3 * (d.B * d.mb)) where
  hNE := rfl
  hdst := fun _ _ => rfl
  hsP := by
    intro i hi
    have := d.ovA_ge
    have hi' : i < 3 * d.m := hi
    show 3 * d.n + d.srcE i = d.q.ovA + 3 * (d.n - d.nK) + i
    rw [d.nK_eq]; unfold srcE; rw [if_pos hi']; omega
  hsC := by
    intro i hi
    have := d.ovA_ge
    have h3 : d.q.ovA ≤ d.bC := by unfold bC; omega
    have hi' : i < 3 * d.m := hi
    show 3 * d.n + d.srcE (3 * d.m + i) = d.bC + 3 * (d.B * d.mb) + i
    unfold srcE; rw [if_neg (by omega), if_pos (by omega)]; unfold NC; omega
variable (hnT : d.n ≤ d.NT)
include hnT
theorem eogeo : EOGeo d.e where
  hNO := rfl
  hdst := fun _ _ => rfl
  hsrc := by
    intro i hi
    have hi' : i < 3 * d.n := hi
    show d.XA ≤ d.XA + i ∧ d.XA + i < d.XA + d.SpX
    unfold SpX; omega
omit hnT in
theorem srcgeo : SrcGeo d.e (d.n - d.nK) d.μ (d.B * d.mb) where
  hP := by
    show 3 * (d.n - d.nK) ≤ d.SpP
    rw [d.nK_eq]; have := d.nP_le; unfold SpP; omega
  hB := by show 3 * d.μ ≤ d.st; unfold st; omega
  hC := by show 3 * (d.B * d.mb) ≤ d.SpC; unfold SpC NC; omega
  hPB := d.binA_lt_ovA
  hBC := by
    have := d.binA_lt_ovA
    show d.q.binA + d.B * d.st ≤ d.bC; unfold bC; omega
omit hnT in
theorem lay : Lay d.e (3 * d.n) where
  hov := by have := d.ovA_ge; exact le_trans (by omega) this
  hbin := by show 3 * d.n ≤ d.q.binA; have := d.W0_ge; rw [d.binA_eq]; omega
  hbC := by show 3 * d.n ≤ d.bC; have := d.ovA_ge; unfold bC; omega
  hXA := by show 3 * d.n ≤ d.XA; have := d.ovA_ge; unfold XA bC; omega
  hsrc := fun i _ => by show 3 * d.n ≤ d.XA + i; have := d.ovA_ge; unfold XA bC; omega
  hdst := fun i hi => by
    have hi' : i < 3 * d.n := hi
    show i < d.XA + 3 * d.n; omega
  hcov := fun a ha => ⟨a, ha, rfl⟩
omit hnT in
theorem hlay : d.p.bB + d.p.B * d.p.SpB ≤ d.p.bP ∧ d.p.bP + d.p.SpP ≤ d.p.bC :=
  ⟨d.binA_lt_ovA, le_of_eq rfl⟩
omit hnT in
theorem NT_eq : d.e.NT = (d.n - d.nK) + (d.e.g.q.B * d.μ + d.B * d.mb) := by
  show d.NT = _; rw [d.nK_eq]; rfl
noncomputable def ι : Fin d.e.NT → ExtSrc.SrcI (d.n - d.nK) d.e.g.q.B d.μ (d.e.g.q.B * d.mb) :=
  ιF (d.n - d.nK) d.e.g.q.B d.μ (d.e.g.q.B * d.mb) d.e.NT d.NT_eq
omit hnT in
theorem ι_bij : Function.Bijective d.ι := ιF_bij _ _ _ _ _ _
omit hnT in
theorem sAbs_eq (j : ℕ) : sAbs d.e (d.n - d.nK) d.μ j = d.sAbsD j := by
  rw [d.nK_eq]; rfl
omit hnT in
theorem eageo : EAGeo d.e (sRof d.e d.ι) :=
  eaGeo_of d.e (d.n - d.nK) d.μ (d.e.g.q.B * d.mb) d.NT_eq rfl (fun _ _ => rfl)
    (fun i hi => by
      rw [d.sAbs_eq]
      have hi' : i < 3 * d.NT := hi
      show d.srcA i = d.sAbsD (i / 3) + i % 3 - d.q.binA
      unfold srcA; rw [if_pos hi'])
    (fun j _ => by rw [d.sAbs_eq]; exact d.sAbsD_ge j)
end Inp
section sizes
variable (d : Inp w) (hl : 64 ≤ d.l) (hln : d.l ^ 11 ≤ d.n)
  (hmb : d.mb = 2 * (d.l + 1) ∨ d.mb = 0)
include hl hln
theorem n_le_Bμ : d.n ≤ d.B * d.μ := by
  have := Params.lt_bmu (n := d.n) (l := d.l) (by omega) hln
  show d.n ≤ Params.BB d.n d.l * (4 * Params.mu d.l)
  nlinarith
theorem n_le_NT : d.n ≤ d.NT := by
  have := n_le_Bμ d hl hln; unfold Inp.NT; omega
theorem Bμ_le : d.B * d.μ ≤ 4 * d.n := by
  have := Params.bmu_le (n := d.n) (l := d.l) (by omega) hln
  show Params.BB d.n d.l * (4 * Params.mu d.l) ≤ 4 * d.n
  nlinarith
omit hln in
include hmb in
theorem mb_le : d.mb ≤ Params.mu d.l := by
  have h9 := Params.l9_le (l := d.l) (by omega)
  have h2 : 2 * (d.l + 1) * 512 ≤ d.l ^ 9 := by
    have h3 : d.l ^ 3 ≤ d.l ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    have e3 : d.l ^ 3 = d.l * d.l * d.l := by ring
    have h4 : 64 * 64 ≤ d.l * d.l := Nat.mul_le_mul hl hl
    nlinarith
  rcases hmb with h | h <;> rw [h] <;> omega
include hmb in
theorem NC_le : d.NC ≤ d.n := by
  have := Params.bmu_le (n := d.n) (l := d.l) (by omega) hln
  have h := mb_le d hl hmb
  show Params.BB d.n d.l * d.mb ≤ d.n
  exact le_trans (Nat.mul_le_mul_left _ h) this
include hmb in
theorem NT_le : d.NT ≤ 6 * d.n := by
  have := Bμ_le d hl hln; have := NC_le d hl hln hmb; have := d.nP_le
  unfold Inp.NT; omega
end sizes
end CombX.R2Inst
end
section
set_option autoImplicit false
set_option exponentiation.threshold 2000
namespace CombX.R2Inst
open OblivRAM CombX.BuildG CombX.ExtG CombX.OutM CombX.Look CombX.RouteAll CombX.CombSIn CombX.CopyORP CombX.R2Iota CombX.Compact CombX.RDLoop CombX.Place
variable {w : ℕ}
theorem big_lt (K x N : ℕ) (hK : K ≤ N) (hx : x < N) : K * x < N * N :=
  lt_of_le_of_lt (Nat.mul_le_mul_right x hK) (Nat.mul_lt_mul_of_pos_left hx (by omega))
theorem ccTC_len (n : ℕ) : (ccTC w n).length ≤ 2 ^ 1001 * 3 * n := by
  have h1 := cTC_len w n; have h2 := cTC_cost w n
  unfold ccTC; rw [placeC_length]
  have : 2 ^ 1001 * 3 * n = 2 * (2 ^ 1000 * 3 * n) := by ring
  omega
theorem ccRD_len (n : ℕ) : (ccRD w n).length ≤ 2 ^ 1003 * 3 * n := by
  have h1 := cRD_len w n; have h2 := cRD_cost w n
  unfold ccRD; rw [placeC_length]
  have : 2 ^ 1003 * 3 * n = 2 * (2 ^ 1002 * 3 * n) := by ring
  omega
theorem Inp.srcC_lt (d : Inp w) (i : ℕ) (h : i < 3 * (d.B * d.mb)) :
    srcC d.μ d.mb d.st d.cOff d.B i < d.cOff := by
  unfold srcC
  rw [if_pos h]
  have hmb : 0 < d.mb := by
    rcases Nat.eq_zero_or_pos d.mb with h0 | h0
    · rw [h0] at h; simp at h
    · exact h0
  have hu : i / (3 * d.mb) < d.B :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, Nat.mul_left_comm]; exact h)
  have hr : i % (3 * d.mb) < 3 * d.mb := Nat.mod_lt _ (by omega)
  have e1 : d.st * (i / (3 * d.mb)) + d.st ≤ d.st * d.B := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hu
  have : 3 * d.μ + 3 * d.mb ≤ d.st := by unfold Inp.st; omega
  unfold Inp.cOff; omega
section num
variable (d : Inp w) (hl : 64 ≤ d.l) (hln : d.l ^ 11 ≤ d.n)
include hl hln
theorem m_sq_le : d.m * d.m ≤ d.n := by
  have h1 : d.m * d.m ≤ 64 * (d.l * d.l) := by unfold Inp.m; nlinarith
  have h3 : d.l ^ 4 ≤ d.l ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
  have e4 : d.l ^ 4 = (d.l * d.l) * (d.l * d.l) := by ring
  have h4 : 64 ≤ d.l * d.l := by nlinarith
  have : 64 * (d.l * d.l) ≤ (d.l * d.l) * (d.l * d.l) := Nat.mul_le_mul_right _ h4
  omega
theorem m_le_n : d.m ≤ d.n := by
  have := m_sq_le d hl hln
  have hm : 1 ≤ d.m := by unfold Inp.m; omega
  nlinarith
theorem bsz_le : bsz d.m ≤ 2 ^ 1006 * d.n := by
  have hc : Nat.clog 2 d.m ≤ d.m := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hm : 1 ≤ d.m := by unfold Inp.m; omega
  have h1 : d.m * (Nat.clog 2 d.m + 1) ≤ 2 * (d.m * d.m) := by nlinarith
  have := m_sq_le d hl hln
  unfold bsz
  calc 2 ^ 1003 * 3 * d.m * (Nat.clog 2 d.m + 1) = 2 ^ 1003 * 3 * (d.m * (Nat.clog 2 d.m + 1)) := by
        ring
    _ ≤ 2 ^ 1003 * 3 * (2 * (d.m * d.m)) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ 1003 * 3 * (2 * d.n) := by gcongr
    _ ≤ 2 ^ 1006 * d.n := by
        have : 2 ^ 1003 * 3 * (2 * d.n) = (2 ^ 1003 * 6) * d.n := by ring
        rw [this]; exact Nat.mul_le_mul_right _ (by norm_num)
theorem B_le_n : d.B ≤ d.n := by
  have h := Params.bmu_le (n := d.n) (l := d.l) (by omega) hln
  have h2 : Params.BB d.n d.l ≤ Params.BB d.n d.l * Params.mu d.l :=
    Nat.le_mul_of_pos_right _ Params.mu_pos
  exact le_trans h2 h
theorem μ_le : d.μ ≤ 4 * d.n := by
  have := Bμ_le d hl hln; have := d.B_pos; nlinarith
theorem n_pos : 0 < d.n := Params.n_pos (by omega) hln
variable (hmb : d.mb = 2 * (d.l + 1) ∨ d.mb = 0)
include hmb
theorem XA_le : d.XA + d.SpX ≤ 2 ^ 1104 * d.n := by
  have hb := bsz_le d hl hln; have hB := B_le_n d hl hln; have hBμ := Bμ_le d hl hln
  have hNC := NC_le d hl hln hmb; have hNT := NT_le d hl hln hmb; have hm := m_le_n d hl hln
  have hn1 := n_pos d hl hln
  have hst : d.st * d.B ≤ 2 ^ 1093 * d.n + 3 * d.n := by
    unfold Inp.st
    have e : (2 ^ 1091 * d.μ + 3 * d.mb) * d.B = 2 ^ 1091 * (d.B * d.μ) + 3 * d.NC := by
      unfold Inp.NC; ring
    rw [e]; omega
  unfold Inp.XA Inp.SpX Inp.bC Inp.SpC Inp.SpP
  rw [d.ovA_eq, d.binA_eq]; unfold Inp.W0
  omega
variable (hw : 16 ≤ w) (hnw : 32 * d.n ≤ 2 ^ w) (hW : 2 ^ 1200 ≤ 2 ^ w)
include hw hnw hW
omit hmb hw hW in
theorem n_lt : d.n < 2 ^ w := by have := n_pos d hl hln; omega
omit hw in
theorem bgok (hC : d.C < 2 ^ w * 2 ^ w) : BGOK d.g where
  hC := hC
  hmw := lt_of_le_of_lt (m_le_n d hl hln) (n_lt d hl hln hnw)
  hl1 := by
    have h1 := orpG_len d.hORP d.m (3 * d.m) (w := w)
    have h2 := orpG_cost d.hORP d.m (3 * d.m) (w := w)
    have h3 := bsz_le d hl hln
    show (orpG d.hORP w d.m (3 * d.m)).length < _
    have : (orpG d.hORP w d.m (3 * d.m)).length ≤ 2 ^ 1007 * d.n := by omega
    exact lt_of_le_of_lt this (big_lt _ _ _ (le_trans (by norm_num) hW) (n_lt d hl hln hnw))
  hl2 := by
    have h1 := orpG_len d.hORP d.m 0 (w := w)
    have h2 := orpG_cost d.hORP d.m 0 (w := w)
    have h3 := bsz_le d hl hln
    show (orpG d.hORP w d.m 0).length < _
    have : (orpG d.hORP w d.m 0).length ≤ 2 ^ 1007 * d.n := by omega
    exact lt_of_le_of_lt this (big_lt _ _ _ (le_trans (by norm_num) hW) (n_lt d hl hln hnw))
  hW0 := rfl
  hnw := n_lt d hl hln hnw
  hBw := lt_of_le_of_lt (B_le_n d hl hln) (n_lt d hl hln hnw)
  hnK := by
    show d.nK < 2 ^ w
    have := n_lt d hl hln hnw; unfold Inp.nK Params.nK; omega
  hst := by show 3 * d.μ ≤ d.st; unfold Inp.st; omega
  hlT := lt_of_le_of_lt (ccTC_len d.n)
    (big_lt _ _ _ (le_trans (by norm_num) hW) (n_lt d hl hln hnw))
  hSpT := by
    have := cTC_cost w d.n
    show 3 * d.n + (cTC w d.n).cost ≤ d.SpP
    unfold Inp.SpP; omega
  hlRD := by
    have h := ccRD_len (w := w) d.μ
    have hμ := μ_le d hl hln
    have : (ccRD w d.μ).length ≤ 2 ^ 1007 * d.n := by omega
    exact lt_of_le_of_lt this (big_lt _ _ _ (le_trans (by norm_num) hW) (n_lt d hl hln hnw))
  hSpRD := by
    have := cRD_cost w d.μ
    show 3 * d.μ + (cRD w d.μ).cost ≤ d.st
    unfold Inp.st; omega
  hdsI := by
    intro i _ j hj
    show dstC d.cOff i ≠ srcC d.μ d.mb d.st d.cOff d.B j
    have := d.hI j
    unfold srcC dstC at this ⊢
    have hj' : j < 3 * (d.B * d.mb) := hj
    have := d.srcC_lt j hj'
    unfold srcC at this
    rw [if_pos hj'] at this ⊢
    omega
  hinjI := by
    intro i _ j _ h
    simp only [Inp.g, Inp.gF, dstC] at h; omega
  hNI := by
    show 3 * d.NC < _
    have := NC_le d hl hln hmb
    exact lt_of_le_of_lt (show 3 * d.NC ≤ 3 * d.n by omega)
      (big_lt 3 d.n _ (le_trans (by norm_num) hW) (n_lt d hl hln hnw))
  hsdI := by
    intro i hi
    have hi' : i < 3 * (d.B * d.mb) := hi
    have := d.hI i
    show srcC d.μ d.mb d.st d.cOff d.B i < d.cOff + 3 * d.NC + 1 ∧ dstC d.cOff i < d.cOff + 3 * d.NC + 1
    have h2 := d.srcC_lt i hi'
    unfold srcC at h2; unfold srcC dstC at this ⊢; unfold Inp.NC
    rw [if_pos hi'] at this h2 ⊢
    omega
  hdsE := by
    intro i hi j hj
    have hi' : i < 6 * d.m := hi
    have hj' : j < 6 * d.m := hj
    have h1 := d.ovA_ge
    have h3 : d.q.ovA ≤ d.bC := by unfold Inp.bC; omega
    show i ≠ d.srcE j
    unfold Inp.srcE; split_ifs <;> omega
  hinjE := fun i _ j _ h => h
  hNE := by
    show 6 * d.m < _
    exact lt_of_le_of_lt (show 6 * d.m ≤ 6 * d.n by have := m_le_n d hl hln; omega)
      (big_lt 6 d.n _ (le_trans (by norm_num) hW) (n_lt d hl hln hnw))
  hsdE := by
    intro i hi
    have hi' : i < 6 * d.m := hi
    have h1 := d.ovA_ge
    have h3 : d.q.ovA ≤ d.bC := by unfold Inp.bC; omega
    show d.srcE i < d.XA ∧ i < d.XA
    have hX : d.bC + 3 * d.NC + 3 * d.m < d.XA := by unfold Inp.XA Inp.SpC; omega
    have hP : d.q.ovA + 3 * d.nP + 3 * d.m < d.XA := by
      have := d.nP_le; unfold Inp.XA Inp.bC Inp.SpP Inp.SpC; omega
    unfold Inp.srcE; split_ifs <;> omega
  hEz := fun i hi => hi
  hrw := by
    show 18 * d.n + d.B + 1 < _
    have := B_le_n d hl hln
    have hn1 := n_pos d hl hln
    exact lt_of_le_of_lt (show 18 * d.n + d.B + 1 ≤ 20 * d.n by omega)
      (big_lt 20 d.n _ (le_trans (by norm_num) hW) (n_lt d hl hln hnw))
omit hw in
theorem egok (hC : d.C < 2 ^ w * 2 ^ w) : EGOK d.e where
  hC := hC
  hBw := lt_of_le_of_lt (B_le_n d hl hln) (n_lt d hl hln hnw)
  hNT := by
    show d.NT < 2 ^ w
    have := NT_le d hl hln hmb; have := n_pos d hl hln; omega
  hlT := by
    have h := ccTC_len (w := w) d.NT
    have := NT_le d hl hln hmb
    have : (ccTC w d.NT).length ≤ 2 ^ 1006 * d.n := by omega
    exact lt_of_le_of_lt this (big_lt _ _ _ (le_trans (by norm_num) hW) (n_lt d hl hln hnw))
  hSpT := by
    have := cTC_cost w d.NT
    show 3 * d.NT + (cTC w d.NT).cost ≤ d.SpX
    unfold Inp.SpX; omega
  hlR := by
    have h := ccRD_len (w := w) d.n
    have : (ccRD w d.n).length ≤ 2 ^ 1006 * d.n := by omega
    exact lt_of_le_of_lt this (big_lt _ _ _ (le_trans (by norm_num) hW) (n_lt d hl hln hnw))
  hSpR := by
    have := cRD_cost w d.n
    have := n_le_NT d hl hln
    show 3 * d.n + (cRD w d.n).cost ≤ d.SpX
    unfold Inp.SpX; omega
  hdsA := by
    intro i hi j hj
    have hj' : j < 3 * d.NT := hj
    have hX := d.XA_gt
    show d.dstA i ≠ d.srcA j
    unfold Inp.dstA Inp.srcA; rw [if_pos hj']
    have := d.sAbsD_lt (j / 3) (by omega)
    have := d.sAbsD_ge (j / 3)
    omega
  hinjA := by
    intro i _ j _ h
    have h' : d.XA - d.q.binA + i = d.XA - d.q.binA + j := h
    omega
  hNA := by
    show 3 * d.NT < _
    have := NT_le d hl hln hmb
    exact lt_of_le_of_lt (show 3 * d.NT ≤ 18 * d.n by omega)
      (big_lt 18 d.n _ (le_trans (by norm_num) hW) (n_lt d hl hln hnw))
  hsdA := by
    intro i hi
    have hi' : i < 3 * d.NT := hi
    have hX := d.XA_gt
    show d.srcA i < d.XA - d.q.binA + 3 * d.NT ∧ d.dstA i < d.XA - d.q.binA + 3 * d.NT
    unfold Inp.dstA Inp.srcA; rw [if_pos hi']
    have := d.sAbsD_lt (i / 3) (by omega)
    have := d.sAbsD_ge (i / 3)
    omega
  hdA := by
    intro i hi
    have hi' : i < 3 * d.NT := hi
    have hX := d.XA_gt
    show d.q.binA + d.dstA i < d.XA + 3 * d.NT
    unfold Inp.dstA; omega
  hdsO := by
    intro i hi j _
    have hi' : i < 3 * d.n := hi
    have h1 := d.ovA_ge
    have : 3 * d.n ≤ d.XA := by unfold Inp.XA Inp.bC; omega
    show i ≠ d.XA + j
    omega
  hinjO := fun i _ j _ h => h
  hNO := by
    show 3 * d.n < _
    exact big_lt 3 d.n _ (le_trans (by norm_num) hW) (n_lt d hl hln hnw)
  hsdO := by
    intro i hi
    have hi' : i < 3 * d.n := hi
    show d.XA + i < d.XA + 3 * d.n ∧ i < d.XA + 3 * d.n
    omega
  hXA := le_of_eq rfl
  hbX := d.XA_gt.le
  hXS := le_of_eq rfl
  hNAT := by
    show 3 * d.NT + d.NT < _
    have := NT_le d hl hln hmb
    exact lt_of_le_of_lt (show 3 * d.NT + d.NT ≤ 24 * d.n by omega)
      (big_lt 24 d.n _ (le_trans (by norm_num) hW) (n_lt d hl hln hnw))
omit hW in
theorem ogok (hC : d.C < 2 ^ w * 2 ^ w) (hCl : d.Cl < 2 ^ w * 2 ^ w)
    (hR : 18 * d.n + d.B ≤ d.C) : OGOK d.o where
  hw := hw
  hBw := lt_of_le_of_lt (B_le_n d hl hln) (n_lt d hl hln hnw)
  hClw := hCl
  hCb := hC
  hCl := hCl
  hCe := hC
  hpC := le_rfl
  hgC := le_rfl
  heC := le_rfl
  hR := hR
  hTop := by
    have := XA_le d hl hln hmb
    show d.q.ovA + 3 * d.n ≤ d.Sm
    have : d.q.ovA + 3 * d.n ≤ d.XA := by unfold Inp.XA Inp.bC Inp.SpP; omega
    unfold Inp.Sm; omega
  sP := by
    have := XA_le d hl hln hmb
    show d.q.ovA + d.SpP ≤ d.Sm
    have : d.q.ovA + d.SpP ≤ d.XA := by unfold Inp.XA Inp.bC; omega
    unfold Inp.Sm; omega
  sB := by
    have := XA_le d hl hln hmb; have := d.binA_lt_ovA
    show d.q.binA + d.B * d.st ≤ d.Sm
    have : d.q.ovA ≤ d.XA := by unfold Inp.XA Inp.bC; omega
    unfold Inp.Sm; omega
  sC := by
    have := XA_le d hl hln hmb
    show d.bC + d.SpC ≤ d.Sm
    unfold Inp.Sm; unfold Inp.XA at this; omega
  sT := by
    have := XA_le d hl hln hmb
    show d.q.ovA + d.SpP ≤ d.Sm
    have : d.q.ovA + d.SpP ≤ d.XA := by unfold Inp.XA Inp.bC; omega
    unfold Inp.Sm; omega
  sBins := by
    have := XA_le d hl hln hmb; have := d.binA_lt_ovA
    show d.q.binA + d.st * d.B ≤ d.Sm
    have : d.q.ovA ≤ d.XA := by unfold Inp.XA Inp.bC; omega
    have : d.st * d.B = d.B * d.st := Nat.mul_comm _ _
    unfold Inp.Sm; omega
  sI := by
    have := XA_le d hl hln hmb
    show d.q.binA + (d.cOff + 3 * d.NC + 1) ≤ d.Sm
    have e := d.bC_eq
    have : d.bC + 3 * d.NC + 1 ≤ d.XA := by unfold Inp.XA Inp.SpC; omega
    unfold Inp.Sm; omega
  sCC := by
    have := XA_le d hl hln hmb
    show d.bC + d.SpC ≤ d.Sm
    unfold Inp.Sm; unfold Inp.XA at this; omega
  sE := by
    have := XA_le d hl hln hmb
    show 3 * d.n + d.XA ≤ d.Sm
    have : 3 * d.n ≤ d.SpX := by have := n_le_NT d hl hln; unfold Inp.SpX; omega
    unfold Inp.Sm; omega
  sO := by
    have := XA_le d hl hln hmb
    show 3 * d.n + (6 * d.m + bsz d.m) ≤ d.Sm
    have h1 := d.ovA_ge
    have : d.W0 ≤ d.q.ovA := by rw [d.ovA_eq, d.binA_eq]; omega
    have : d.q.ovA ≤ d.XA := by unfold Inp.XA Inp.bC; omega
    unfold Inp.W0 at *
    unfold Inp.Sm; omega
  sX := by
    have := XA_le d hl hln hmb
    show d.XA + d.SpX ≤ d.Sm
    unfold Inp.Sm; omega
  sA := by
    have := XA_le d hl hln hmb; have hX := d.XA_gt
    show d.q.binA + (d.XA - d.q.binA + 3 * d.NT) ≤ d.Sm
    have : 3 * d.NT ≤ d.SpX := by unfold Inp.SpX; omega
    unfold Inp.Sm; omega
  sOut := by
    have := XA_le d hl hln hmb
    show d.XA + 3 * d.n ≤ d.Sm
    have : 3 * d.n ≤ d.SpX := by have := n_le_NT d hl hln; unfold Inp.SpX; omega
    unfold Inp.Sm; omega
end num
end CombX.R2Inst
end
section
set_option autoImplicit false
namespace CombX.R2Q
open OblivRAM OblivHT2 CombX.Call CombX.BuildG CombX.ExtG CombX.OutM CombX.Look CombX.RDLoop CombX.BuildPh SmallX.EmbedR960
variable {w : ℕ}
theorem embedR_noq (c : Circ w) (r : Regs w 960) (x : Fin 3 → Word w) (nx : Word w → Regs w 960) :
    (embedR c).step r ≠ .query x nx := by
  show embedStep c r ≠ _
  unfold embedStep
  rcases gateAt c (idx r) with _ | g
  · intro h; cases h
  · simp only
    split_ifs <;> intro h <;> cases h
def SubM (o : OG w) (M : Machine w 960) : Prop :=
  M = o.p.MP ∨ M = o.p.MB ∨ M = o.p.MC ∨ M = o.e.g.MP ∨ M = o.e.g.MB ∨ M = o.e.g.MC ∨
    ∃ c : Circ w, M = embedR c
theorem PO_M (o : OG w) (r : Regs w 990) (c : CallS w) (h : PO o r = some c) : SubM o c.M := by
  unfold PO at h
  split_ifs at h with h1 h2 h3
  · unfold lookP at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · unfold selG at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;>
      first
        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))))
  · unfold selE at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;>
      first
        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))))
theorem noQ1_embed (c : Circ w) : NoQ1 (embedR c) :=
  fun ri x nx h => absurd h (embedR_noq c ri x nx)
theorem hsub0_of (o : OG w) (hD : o.e.g.q.domD = 1)
    (h1 : NoQ1 o.p.MP) (h2 : NoQ1 o.p.MB) (h3 : NoQ1 o.p.MC) (h4 : NoQ1 o.e.g.MP)
    (h5 : NoQ1 o.e.g.MB) (h6 : NoQ1 o.e.g.MC) :
    ∀ r c, PO o r = some c → ∀ ri x nx, c.M.step ri = .query x nx →
      x 1 ≠ wd w o.e.g.q.domD := by
  intro r c hc ri x nx hq
  rw [hD]
  rcases PO_M o r c hc with e | e | e | e | e | e | ⟨cc, e⟩ <;> rw [e] at hq
  · exact h1 ri x nx hq
  · exact h2 ri x nx hq
  · exact h3 ri x nx hq
  · exact h4 ri x nx hq
  · exact h5 ri x nx hq
  · exact h6 ri x nx hq
  · exact noQ1_embed cc ri x nx hq
end CombX.R2Q
end
section
set_option autoImplicit false
namespace CombX.R2Tag
open OblivRAM OblivHT OblivHT2 CombX.BadG CombX.C6Hash CombX.Outer140 CombX.Fact0I
variable {w : ℕ}
theorem ofNat_ne (hw : 16 ≤ w) {a b : ℕ} (ha : a < 65536) (hb : b < 65536) (h : a ≠ b) :
    Word.ofNat w a ≠ Word.ofNat w b :=
  CombX.Look.wd_ne hw ha hb h
theorem tagS_mid {τ b : ℕ} {x : Fin 3 → Word w} (hx : x ∈ tagS (w := w) τ b) :
    x 1 = Word.ofNat w b ∨ x 1 = Word.ofNat w (b + 1) := hx.2
theorem tag_disj (hw : 16 ≤ w) (τ τ' b b' : ℕ) (hb : b + 2 ≤ b' ∨ b' + 2 ≤ b) (h1 : b' + 1 < 65536)
    (h2 : b + 1 < 65536) :
    ∀ x, x ∈ tagS (w := w) τ b → x ∉ tagS (w := w) τ' b' := by
  intro x hx hx'
  rcases tagS_mid hx with e | e <;> rcases tagS_mid hx' with e' | e' <;> rw [e] at e' <;>
    exact ofNat_ne hw (by omega) (by omega) (by omega) e'
theorem tag_udS (hw : 16 ≤ w) (τ b d τ' : ℕ) (hb : d < b ∨ b + 1 < d) (h1 : b + 1 < 65536)
    (h2 : d < 65536) :
    ∀ x, x ∈ tagS (w := w) τ b → x ∉ udS (w := w) d τ' := by
  intro x hx hx'
  have h3 : x 1 = Word.ofNat w d := hx'.1
  rcases tagS_mid hx with e | e <;> rw [e] at h3 <;>
    exact ofNat_ne hw (by omega) (by omega) (by omega) h3
theorem qR_tag (hw : 16 ≤ w) (q : CombX.RouteA.RA) (J : Fin q.n → Elem w) (p : Fin q.n) (τ b : ℕ)
    (h1 : q.dom < b ∨ b + 1 < q.dom) (h2 : q.domD < b ∨ b + 1 < q.domD) (h3 : b + 1 < 65536)
    (h4 : q.dom < 65536) (h5 : q.domD < 65536) :
    qR q J p ∉ tagS (w := w) τ b := by
  intro hx
  have hm := tagS_mid hx
  unfold qR rptI at hm
  rcases hJ : J p with _ | ⟨k, v⟩ <;> rw [hJ] at hm <;>
    simp only [Matrix.cons_val_one, Matrix.head_cons] at hm <;>
    rcases hm with e | e <;>
    exact ofNat_ne hw (by omega) (by omega) (by omega) e
end CombX.R2Tag
end
section
set_option autoImplicit false
namespace CombX.R2Fuel
open OblivRAM OblivHT OblivHT2 OblivHTSpec
variable {w n K : ℕ}
theorem none_nmem_map {α : Type*} (μ : PMF α) (g : α → Regs w K × Mem w × Trace) :
    none ∉ (μ.map fun x => some (g x)).support := by
  rw [PMF.support_map]; rintro ⟨x, -, hx⟩; cases hx
theorem none_nmem_pure (y : Regs w K × Mem w × Trace) :
    none ∉ (PMF.pure (some y)).support := by
  rw [PMF.support_pure]; intro h; cases h
theorem run_up (M : Machine w K) (O : Oracle w) {f f' : ℕ} (hf : f ≤ f') (r : Regs w K) (m : Mem w)
    (h : none ∉ (M.run O f r m).support) : M.run O f' r m = M.run O f r m :=
  OblivRAMLib.Machine.run_mono M O f r m h f' hf
theorem cuckoo_fuel {M : Machine w K} {Hk : Oracle w → Oracle w} {f f' j m s : ℕ}
    {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
    {St : (Fin n → Option (Bins j)) → Finset (Fin n)} {tb te : Trace} {LT : Bins j → Trace}
    (S : CuckooSpec M Hk f j m s Rep St tb te LT) (hf : f ≤ f') :
    CuckooSpec M Hk f' j m s Rep St tb te LT where
  equiv := S.equiv
  stash := S.stash
  build O I π hI hG := by
    obtain ⟨μ, h1, h2⟩ := S.build O I π hI hG
    refine ⟨μ, ?_, h2⟩
    rw [run_up M O hf _ _ (by rw [h1]; exact none_nmem_map _ _), h1]
  lookup O X r m k c hc hR := by
    obtain ⟨r', m', h1, h2⟩ := S.lookup O X r m k c hc hR
    exact ⟨r', m', by rw [run_up M O hf _ _ (by rw [h1]; exact none_nmem_pure _), h1], h2⟩
  lookupNone O X r m hR := by
    obtain ⟨g, h1, h2⟩ := S.lookupNone O X r m hR
    exact ⟨g, by rw [run_up M O hf _ _ (by rw [h1]; exact none_nmem_map _ _), h1], h2⟩
  extract O X r m hR := by
    obtain ⟨r', m', h1, h2⟩ := S.extract O X r m hR
    exact ⟨r', m', by rw [run_up M O hf _ _ (by rw [h1]; exact none_nmem_pure _), h1], h2⟩
  regs := S.regs
end CombX.R2Fuel
end
section
set_option autoImplicit false
namespace CombX.R2Inst
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.ExtG CombX.OutM CombX.Look CombX.RouteAll CombX.CombSIn CombX.CopyORP CombX.R2Iota CombX.Compact CombX.RDLoop CombX.Place CombX.LkJunk CombX.Ctl CombX.BadG OblivRAMLib2.Retag CombX.R2Tag CombX.R2Q CombX.Close140A CombX.Params CombX.Load
open OblivCircuit (uprob)
variable {w : ℕ}
theorem F330_fuC (d : Inp w) : F330 d.e = F330 (d.eF d.fuC0) := d.F330_eq _ _
theorem hfL_inst (d : Inp w) : fL d.fuP d.fuB d.fuC0 ≤ 1 + F100 d.g := by
  have hB : CombX.BuildPh.fuB d.g.qBL ≤ d.g.qBL.B * CombX.BuildPh.fuB d.g.qBL :=
    Nat.le_mul_of_pos_left _ d.B_pos
  have e1 : CombX.BuildPh.fuB d.g.qBL = 1 + (d.fuB + 1 + 1) := rfl
  have e2 : d.g.fuC = d.fuC0 + F330 (d.eF d.fuC0) := rfl
  have e3 : d.g.fuP = d.fuP := rfl
  unfold fL F100 F140 F150 F160 F170 F180 F190
  omega
theorem hfE_inst (d : Inp w) : 1 + F300 d.e ≤ 1 + F100 d.g := by
  have e0 := F330_fuC d
  have e1 : d.e.qBE.B * CombX.BuildPh.fuB d.e.qBE = d.g.qBL.B * CombX.BuildPh.fuB d.g.qBL := rfl
  have e2 : d.g.fuC = d.fuC0 + F330 (d.eF d.fuC0) := rfl
  have e3 : d.g.fuP = d.fuP := rfl
  have e4 : d.e.fuPe = d.fuP := rfl
  have e5 : d.e.fuCe = d.fuC0 := rfl
  unfold F300 F310 F320 F100 F140 F150 F160 F170 F180 F190
  omega
theorem hBK_inst (d : Inp w) (hl : 1 ≤ d.l) (hln : d.l ^ 11 ≤ d.n) (hnw : d.n < 2 ^ w) :
    2 ^ (w - (Nat.log 2 d.n - 9 * xx d.l)) * d.e.g.q.B = 2 ^ w := by
  show 2 ^ (w - (Nat.log 2 d.n - 9 * xx d.l)) * 2 ^ (Nat.log 2 d.n - 9 * xx d.l) = 2 ^ w
  rw [← pow_add]
  have : Nat.log 2 d.n < w := Nat.log_lt_of_lt_pow (Params.n_pos hl hln).ne' hnw
  congr 1; omega
end CombX.R2Inst
end
section
set_option autoImplicit false
namespace CombX.Wrap
open OblivRAM OblivHT OblivHT2
variable {w n K K' : ℕ}
def ushH (A D : ℕ) (h : LHist w) : LHist w := h.map fun p => (p.1, ushT A D p.2)
variable (hK : K ≤ K')
end CombX.Wrap
end
section
set_option autoImplicit false
namespace CombX.Wrap
open OblivRAM OblivHT OblivHT2
variable {w n K K' : ℕ}
noncomputable def kapW {m₁ m₂ : ℕ} (κ : StashKernel w n m₁ 0) (A D : ℕ) : StashKernel w n m₁ m₂ :=
  fun I Q tb h => (κ I Q (ushT A D tb) (ushH A D h)).map fun f => (f.1, fun _ => none)
theorem kapW_ok {m₁ m₂ : ℕ} (κ : StashKernel w n m₁ 0) (hκ : KernelOK κ) (A D : ℕ) :
    KernelOK (kapW (m₂ := m₂) κ A D) := by
  intro I Q tb h f hf
  simp only [kapW, PMF.support_map, Set.mem_image] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  obtain ⟨h1, -, -, h4, -⟩ := hκ I Q _ _ g hg
  refine ⟨h1, ?_, ?_, h4, ?_⟩ <;> intros <;> simp_all
end CombX.Wrap
end
section
namespace OptCompactLib
open OblivCircuit
section Layout
variable {W : Type}
def lay {s : ℕ} (hs : 0 < s) (M : ℕ → Fin s → W) : ℕ → W := fun a => M (a / s) ⟨a % s, Nat.mod_lt _ hs⟩
end Layout
end OptCompactLib
end
section
namespace OblivRAMLib.CkPeel
variable {n : ℕ} (b : Fin n → Fin 2 → ℕ)
def held (st : Fin n → ℕ) (i : Fin n) (v : ℕ) : Prop :=
  (st i = 2 ∧ b i 0 = v) ∨ (st i = 3 ∧ b i 1 = v)
instance instFlatC10 (st : Fin n → ℕ) (i : Fin n) (v : ℕ) : Decidable (held b st i v) := by
  unfold held; infer_instance
end OblivRAMLib.CkPeel
end
section
namespace OblivRAMLib.CkLevel
open OblivCircuit OptCompact OptCompactLib
open OblivRAMLib.CkPeel
variable {w : ℕ}
theorem pos_split {n p : ℕ} (hp : p < 2 * n) : ∃ (i : Fin n) (t : Fin 2), p = 2 * i + t :=
  ⟨⟨p / 2, by omega⟩, ⟨p % 2, by omega⟩, by simp; omega⟩
theorem card_pos (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (2 * n)).filter P).card =
      (Finset.univ.filter fun x : Fin n × Fin 2 => P (2 * x.1 + x.2)).card := by
  symm
  apply Finset.card_bij (fun x _ => 2 * (x.1 : ℕ) + x.2)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
    exact ⟨by have := x.1.2; have := x.2.2; omega, hx⟩
  · intro x _ y _ h
    have h1 : (x.1 : ℕ) = y.1 := by have := x.2.2; have := y.2.2; omega
    have h2 : (x.2 : ℕ) = y.2 := by omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨i, t, rfl⟩ := pos_split hp.1
    exact ⟨(i, t), by simp [hp.2], rfl⟩
def gz : Word w := Word.zero w
def heavyB (N p : ℕ) (l : List (Word w)) : Prop :=
  ∃ a < 4, 3 ≤ p + a ∧ p + a < N ∧ l.getD a gz = l.getD 3 gz ∧ l.getD (a + 3) gz = l.getD 3 gz
instance instFlatC11 (N p : ℕ) (l : List (Word w)) : Decidable (heavyB N p l) := by
  unfold heavyB; infer_instance
end OblivRAMLib.CkLevel
end
section
namespace OblivRAMLib2.CLook4
open OblivRAM OblivHT OblivRAMLib
open OblivRAMLib2.ScanHT2
variable {w : ℕ}
def iQ : Fin (960 + 3) := 13
def mtc (r : Rg w) : Prop := r iV0 = one w ∧ r iV1 = r 1 ∧ r iQ = one w
instance instFlatC12 (r : Rg w) : Decidable (mtc r) := by unfold mtc; infer_instance
end OblivRAMLib2.CLook4
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxLook
open OblivRAMLib
open OblivRAM OblivHT OblivRAMLib2.ScanHT2
open OblivRAMLib2.Embed3
variable {w n : ℕ}
def lay (j T0 P sp : ℕ) : CLook4.Lay := ⟨j, T0, T0 + 4 * (6 * P + 3), T0 + 4 * (6 * P), sp⟩
end OblivRAMLib2.CkxLook
end
open OblivRAM OblivHT OblivHT2
section
set_option autoImplicit false
namespace CombXA.C6Rw
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.JunkB CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost CombX.C6Mass CombX.C6Orun CombX.C6LkInst CombX.C6Lazy OblivRAMLib2.SecXCond CombX.SpecS CombX.C6Clip CombX.C6Data CombX.C6Ans CombX.C6Count
open OblivCircuit (Rec readRecs Circuit)
open OblivCircuit (uprob)
open scoped ENNReal
open CombX.C6Rw OblivHTXA
variable {w : ℕ}
section outer
variable (o : OG w)
  {L m : ℕ} {jP' jB jC' : ℕ} {Z₁ : Type}
  {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teP' teB teC' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {LTB : SmallX.Bins jB → Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  {κE₁ : (Fin L → Bool) → PMF Z₁} {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
noncomputable def trW {K : ℕ} (tbP tb : Trace) (a : Lat o.e.g K) {Λ : Type}
    (cs : List (BCo Λ m)) : Trace :=
  trAll o.e.g.q (βfun o.e.g a.1) ++ trS o.e.g tbP tb cs
noncomputable def SfLb (J : Fin o.e.g.q.n → Elem w) (adv : OblivHT.Adversary w o.e.g.q.n) (T : ℕ)
    (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    {K : ℕ} (a : Lat o.e.g K) (O' : Oracle w) (π : Equiv.Perm (Fin o.e.g.q.n))
    (uk : Word w → Fin o.p.B) (τP bP τB bB τC bC : ℕ) {jP jC : ℕ} {Λ : Type} [iF : Fintype Λ]
    [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (cs : List (BCo Λ m)) : PMF (Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m)) :=
        (OblivRAMLib2.SecXComb.idealL o.e.g.m (StPof o.e.g (βfun o.e.g a.1) J a.2.1
            (clipF o.e.g.m StP) (HP := fun O => O ∘ tagF τP bP) O' π)).bind
          fun A1 =>
        (OblivRAMLib2.SecXComb.idealL o.e.g.m (StCof o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1)
            J a.2.1 stp (clipF o.e.g.m StC) (HB := fun O => O ∘ tagF τB bB)
            (HC := fun O => O ∘ tagF τC bC) O' π cs)).bind fun A2 =>
        ((PMF.uniformOfFintype (Word w → YH o.p jB jC')).bind fun ψ =>
          realP adv.next (nxA (AH adv (fun k => idealAnswer J (some k)))
            (LTH o.p LTP' LTB LTC'))
            (mixO (PkH o.p (placeArr (pIn o.e.g (βfun o.e.g a.1) J a.2.1 π) A1)
                (sig0 o.e.g o.p hpB (βfun o.e.g a.1) (βfun_lt o.e.g a.1) J a.2.1
                  (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
                  (HC := fun O => O ∘ tagF τC bC) (clipF o.e.g.m StP) stp (clipF o.e.g.m StC)
                  O' π cs))
              (mgH o.p O' HPf)
              (fun k => (HPf O' k,
                rbin J (RoJ o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) π a.2.1) hpB.symm
                  uk k, HBf O' k, HCf O' k)) ψ)
            T []).bind fun h =>
          tailR o (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
            (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι (trS o.e.g tbP tb cs)
            (placeArr (pIn o.e.g (βfun o.e.g a.1) J a.2.1 π) A1)
            (placeArr (ICof o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) J a.2.1 stp
              (HB := fun O => O ∘ tagF τB bB) O' π cs) A2)
            (LBof o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) J a.2.1 lay
              (HB := fun O => O ∘ tagF τB bB) O' π cs)
            (sFH o.p adv (sig0 o.e.g o.p hpB (βfun o.e.g a.1) (βfun_lt o.e.g a.1) J a.2.1
                  (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
                  (HC := fun O => O ∘ tagF τC bC) (clipF o.e.g.m StP) stp (clipF o.e.g.m StC)
                  O' π cs) h, h)
noncomputable def SfLA (I : Fin o.e.g.q.n → Elem w) (ab : Trace → OblivHT.Adversary w o.e.g.q.n)
    (T : ℕ) (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    {K : ℕ} (a : Lat o.e.g K) (O' : Oracle w) (π : Equiv.Perm (Fin o.e.g.q.n))
    (uk : Word w → Fin o.p.B) (τP bP τB bB τC bC : ℕ) {jP jC : ℕ} {Λ : Type} [iF : Fintype Λ]
    [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (ν : PMF Trace) : PMF (Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m)) :=
  (lpL (ρB (Λ := Λ) (m := m) ν) o.e.g.q.B).bind fun cs =>
    SfLb o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
      (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) I
      (ab (trW o tbP tb a cs)) T hpB hn ι a O' π uk τP bP τB bB τC bC StP lay stp StC tbP tb cs
open Classical in
theorem sfull_lk_cs (J : Fin o.e.g.q.n → Elem w) (adv : OblivHT.Adversary w o.e.g.q.n)
    (hJI : adv.input = J) (hJ : DistinctKeys J)
    (hval : ∀ h k, adv.next h = some k → some k ∉ queried adv h) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B]
    (hpB : o.p.B = o.e.g.q.B) (hw : 16 ≤ w) (hnw : o.e.g.q.n < 2 ^ w)
    (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (a : Lat o.e.g K) (hGd : GdL o.e.g a) (O' : Oracle w) (π : Equiv.Perm (Fin o.e.g.q.n))
    (uk : Word w → Fin o.p.B)
    (hU : ukey o.p O' = patchB J
      (binC o.e.g o.p hpB a (cvec o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) a.2.1 π)) uk)
    {τP bP τB bB τC bC jP jC : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (cs : List (BCo Λ m)) :
    specC o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) J a.2.1
        (clipF o.e.g.m StP) lay stp (clipF o.e.g.m StC) tbP tb
        (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
        (HC := fun O => O ∘ tagF τC bC)
        (PsiR o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
          (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
          O' adv T (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι)
        O' π cs =
      SfLb o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
        (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) J adv T hpB hn ι a O' π
        uk τP bP τB bB τC bC StP lay stp StC tbP tb cs := by
  subst hJI
  unfold specC SfLb
  refine bind_congr_on _ _ _ fun A1 hA1 => ?_
  refine bind_congr_on _ _ _ fun A2 hA2 => ?_
  rw [psiR_split]
  have hl := lk_specG o.e.g o.p hpB adv hJ hval hw hnw a hGd O' π uk hU
    (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB) (HC := fun O => O ∘ tagF τC bC)
    (clipF o.e.g.m StP) stp hstp (clipF o.e.g.m StC) cs A1 A2
    (clip_cover StP _ A1 hA1) (clip_cover StC _ A2 hA2) HPf HBf HCf LTP' LTB LTC' T
  have hm := fun ψ => mix_roleG o.e.g o.p hpB adv hJ (by omega) hnw a hGd O' π uk hU
    (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB) (HC := fun O => O ∘ tagF τC bC)
    (clipF o.e.g.m StP) stp (clipF o.e.g.m StC) cs A1 (clip_cover StP _ A1 hA1) HPf HBf HCf ψ
  simp only at hl hm
  unfold sig0 at hl hm ⊢
  rw [hl, PMF.bind_map]
  simp only [hm]
  rfl
open Classical in
theorem sfull_lkGA (I : Fin o.e.g.q.n → Elem w) (ab : Trace → OblivHT.Adversary w o.e.g.q.n)
    (hI : ∀ t, (ab t).input = I) (hJ : DistinctKeys I)
    (hval : ∀ t h k, (ab t).next h = some k → some k ∉ queried (ab t) h) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B]
    (hpB : o.p.B = o.e.g.q.B) (hw : 16 ≤ w) (hnw : o.e.g.q.n < 2 ^ w)
    (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (a : Lat o.e.g K) (hGd : GdL o.e.g a) (O' : Oracle w) (π : Equiv.Perm (Fin o.e.g.q.n))
    (uk : Word w → Fin o.p.B)
    (hU : ukey o.p O' = patchB I
      (binC o.e.g o.p hpB a (cvec o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) a.2.1 π)) uk)
    {τP bP τB bB τC bC jP jC : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (ν : PMF Trace) :
    CombX.C6Mass.Sfull o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) I a.2.1
        (clipF o.e.g.m StP) lay stp (clipF o.e.g.m StC) tbP tb ν
        (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
        (HC := fun O => O ∘ tagF τC bC)
        (PsiRA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
          (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
          O' ab T (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι)
        O' π =
      SfLA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
        (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) I ab T hpB hn ι a O' π uk
        τP bP τB bB τC bC StP lay stp StC tbP tb ν := by
  unfold SfLA CombX.C6Mass.Sfull
  refine bind_congr_on _ _ _ fun cs _ => ?_
  exact sfull_lk_cs o I (ab (trW o tbP tb a cs)) (hI _) hJ (hval _) T hpB hw hnw hn ι a hGd O' π uk
    hU StP lay stp hstp StC tbP tb cs
open Classical in
theorem sfull_facA (ab : Trace → OblivHT.Adversary w o.e.g.q.n) (T : ℕ) (tpre : Trace)
    (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    {τP bP τB bB τC bC jP jC : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (ν : PMF Trace)
    (β : ℕ → ℕ) (hβ : ∀ p, β p < o.e.g.q.B) (J : Fin o.e.g.q.n → Elem w) (t : List ℕ)
    (π : Equiv.Perm (Fin o.e.g.q.n)) (z : Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m))
    (hPf : ∀ O O', h4 o.p jP τP bP jB τB bB jC τC bC O = h4 o.p jP τP bP jB τB bB jC τC bC O' →
      HPf O = HPf O')
    (hBf : ∀ O O', h4 o.p jP τP bP jB τB bB jC τC bC O = h4 o.p jP τP bP jB τB bB jC τC bC O' →
      HBf O = HBf O')
    (hCf : ∀ O O', h4 o.p jP τP bP jB τB bB jC τC bC O = h4 o.p jP τP bP jB τB bB jC τC bC O' →
      HCf O = HCf O')
    (O O' : Oracle w) (h : h4 o.p jP τP bP jB τB bB jC τC bC O = h4 o.p jP τP bP jB τB bB jC τC bC O') :
    CombX.C6Mass.Sfull o.e.g β hβ J t StP lay stp StC tbP tb ν
      (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB) (HC := fun O => O ∘ tagF τC bC)
      (PsiRA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
        (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) O ab T tpre hpB hn ι)
      O π z =
    CombX.C6Mass.Sfull o.e.g β hβ J t StP lay stp StC tbP tb ν
      (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB) (HC := fun O => O ∘ tagF τC bC)
      (PsiRA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
        (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) O' ab T tpre hpB hn ι)
      O' π z := by
  have eP : OblivHTSpec.hsh jP (O ∘ tagF τP bP) = OblivHTSpec.hsh jP (O' ∘ tagF τP bP) :=
    congrArg Prod.fst h
  have eB : OblivHTSpec.hsh jB (O ∘ tagF τB bB) = OblivHTSpec.hsh jB (O' ∘ tagF τB bB) :=
    congrArg (fun x => x.2.1) h
  have eC : OblivHTSpec.hsh jC (O ∘ tagF τC bC) = OblivHTSpec.hsh jC (O' ∘ tagF τC bC) :=
    congrArg (fun x => x.2.2.1) h
  have eU : CombX.Look.ukey o.p O = CombX.Look.ukey o.p O' := congrArg (fun x => x.2.2.2) h
  have ePf := hPf O O' h
  have eBf := hBf O O' h
  have eCf := hCf O O' h
  have eK : ∀ {nP nB nC m₁ m₂ : ℕ} (S1 : Fin m₁ → Elem w) (S2 : Fin m₂ → Elem w)
      (adv : OblivHT.Adversary w o.e.g.q.n),
      κH (nP := nP) (nB := nB) (nC := nC) o.p O HPf HBf HCf S1 S2 adv =
        κH (nP := nP) (nB := nB) (nC := nC) o.p O' HPf HBf HCf S1 S2 adv :=
    fun S1 S2 adv => by
      funext σ hh
      simp only [κH, ePf, eBf, eCf, eU]
  unfold CombX.C6Mass.Sfull
  congr 2
  funext cs
  simp only [specC, StPof, XPof, LBof, XBof, ICof, StCof, XCof, stS, PsiRA, PsiR, eK, eP, eB, eC]
theorem sfull_avgOA (I : Fin o.e.g.q.n → Elem w) (ab : Trace → OblivHT.Adversary w o.e.g.q.n)
    (T : ℕ) {K : ℕ} [iB : NeZero o.e.g.q.B]
    [iK : NeZero K] [iBp : NeZero o.p.B] (hBK : K * o.e.g.q.B = 2 ^ w)
    (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (hpd : o.p.dom = o.e.g.q.dom) (hpt : o.p.tau = o.e.g.q.tau) (hw : 1 ≤ w) (hnw : o.e.g.q.n < 2 ^ w)
    (hdom : wd w o.e.g.q.dom ≠ wd w o.e.g.q.domD) (hJ : DistinctKeys I)
    {τP bP τB bB τC bC jP jC : ℕ}
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w)
    (hPB : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τB bB)
    (hPC : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τC bC)
    (hBC : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hPU : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hBU : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hCU : ∀ x, x ∈ tagS (w := w) τC bC → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hqP : ∀ q, qR o.e.g.q.qA I q ∉ tagS τP bP)
    (hqB : ∀ q, qR o.e.g.q.qA I q ∉ tagS τB bB)
    (hqC : ∀ q, qR o.e.g.q.qA I q ∉ tagS τC bC)
    (hPf : ∀ O O', h4 o.p jP τP bP jB τB bB jC τC bC O = h4 o.p jP τP bP jB τB bB jC τC bC O' →
      HPf O = HPf O')
    (hBf : ∀ O O', h4 o.p jP τP bP jB τB bB jC τC bC O = h4 o.p jP τP bP jB τB bB jC τC bC O' →
      HBf O = HBf O')
    (hCf : ∀ O O', h4 o.p jP τP bP jB τB bB jC τC bC O = h4 o.p jP τP bP jB τB bB jC τC bC O' →
      HCf O = HCf O')
    {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (ν : PMF Trace)
    (a : Lat o.e.g K) (π : Equiv.Perm (Fin o.e.g.q.n)) :
    (PMF.uniformOfFintype (Oracle w)).bind (fun O =>
        CombX.C6Mass.Sfull o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) I a.2.1 StP lay stp StC tbP tb ν
          (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB) (HC := fun O => O ∘ tagF τC bC)
          (PsiRA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
            (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) (OrunI o I hBK a O π) ab T
            (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι)
          (OrunI o I hBK a O π) π) =
      (law4 jP jB jC o.p.B).bind fun t =>
        lift4 (h4 o.p jP τP bP jB τB bB jC τC bC) (fun O' =>
          CombX.C6Mass.Sfull o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) I a.2.1 StP lay stp StC tbP tb ν
          (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB) (HC := fun O => O ∘ tagF τC bC)
          (PsiRA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
            (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) (O') ab T
            (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι)
          (O') π)
          (pt I (binC o.e.g o.p hpB a (cvec o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) a.2.1 π)) t) :=
  avg_orun o.e.g o.p hpB hpd hpt I hBK hw hnw hdom hJ hjP hbP hjB hbB hjC hbC hPB hPC hBC hPU
    hBU hCU hqP hqB hqC _
    (fun O O' h => DFunLike.ext _ _ fun z => sfull_facA o ab T _ hpB hn ι StP lay stp StC tbP tb ν
      _ _ _ _ π z hPf hBf hCf O O' h)
    a _
open Classical in
theorem sfull_avgLA (I : Fin o.e.g.q.n → Elem w) (ab : Trace → OblivHT.Adversary w o.e.g.q.n)
    (hI : ∀ t, (ab t).input = I) (hJ : DistinctKeys I)
    (hval : ∀ t h k, (ab t).next h = some k → some k ∉ queried (ab t) h) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] [iBp : NeZero o.p.B]
    (hBK : K * o.e.g.q.B = 2 ^ w) (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (hpd : o.p.dom = o.e.g.q.dom) (hpt : o.p.tau = o.e.g.q.tau) (hw : 16 ≤ w)
    (hnw : o.e.g.q.n < 2 ^ w) (hdom : wd w o.e.g.q.dom ≠ wd w o.e.g.q.domD)
    {τP bP τB bB τC bC jP jC : ℕ}
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w)
    (hPB : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τB bB)
    (hPC : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τC bC)
    (hBC : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hPU : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hBU : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hCU : ∀ x, x ∈ tagS (w := w) τC bC → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hqP : ∀ q, qR o.e.g.q.qA I q ∉ tagS τP bP)
    (hqB : ∀ q, qR o.e.g.q.qA I q ∉ tagS τB bB)
    (hqC : ∀ q, qR o.e.g.q.qA I q ∉ tagS τC bC)
    (hPf : ∀ O O', h4 o.p jP τP bP jB τB bB jC τC bC O = h4 o.p jP τP bP jB τB bB jC τC bC O' →
      HPf O = HPf O')
    (hBf : ∀ O O', h4 o.p jP τP bP jB τB bB jC τC bC O = h4 o.p jP τP bP jB τB bB jC τC bC O' →
      HBf O = HBf O')
    (hCf : ∀ O O', h4 o.p jP τP bP jB τB bB jC τC bC O = h4 o.p jP τP bP jB τB bB jC τC bC O' →
      HCf O = HCf O')
    (a : Lat o.e.g K) (hGd : GdL o.e.g a) (π : Equiv.Perm (Fin o.e.g.q.n))
    {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (ν : PMF Trace)
    :
    (PMF.uniformOfFintype (Oracle w)).bind (fun O =>
        CombX.C6Mass.Sfull o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) I a.2.1
          (clipF o.e.g.m StP) lay stp (clipF o.e.g.m StC) tbP tb ν
          (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
          (HC := fun O => O ∘ tagF τC bC)
          (PsiRA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
            (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
            (OrunI o I hBK a O π) ab T (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι)
          (OrunI o I hBK a O π) π) =
      (law4 jP jB jC o.p.B).bind fun t =>
        SfLA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
            (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) I ab T hpB hn ι a
          (lift4 (h4 o.p jP τP bP jB τB bB jC τC bC) id
            (pt I (binC o.e.g o.p hpB a
              (cvec o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) a.2.1 π)) t))
          π t.2.2.2 τP bP τB bB τC bC StP lay stp StC tbP tb ν := by
  have hw1 : 1 ≤ w := by omega
  rw [sfull_avgOA o I ab T hBK hpB hn ι hpd hpt hw1 hnw hdom hJ hjP hbP hjB hbB hjC hbC
    hPB hPC hBC hPU hBU hCU hqP hqB hqC hPf hBf hCf (clipF o.e.g.m StP) lay stp (clipF o.e.g.m StC)
    tbP tb ν a π]
  congr 1
  funext t
  rw [lift4_id]
  set x := pt I (binC o.e.g o.p hpB a
    (cvec o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) a.2.1 π)) t with hxdef
  have hx := h4_lift4 (h4 o.p jP τP bP jB τB bB jC τC bC) x
    (h4_surj hw1 o.p (hBKp o.e.g o.p hpB hBK) hjP hbP hjB hbB hjC hbC hPB hPC hBC hPU hBU hCU x)
  refine sfull_lkGA o I ab hI hJ hval T hpB hw hnw hn ι a hGd _ π t.2.2.2 ?_ StP lay stp hstp StC
    tbP tb ν
  have := congrArg (fun y => y.2.2.2) hx
  simpa [h4, hxdef, pt] using this
open Classical in
theorem mix_avgLA (I : Fin o.e.g.q.n → Elem w) (ab : Trace → OblivHT.Adversary w o.e.g.q.n)
    (hI : ∀ t, (ab t).input = I) (hJ : DistinctKeys I)
    (hval : ∀ t h k, (ab t).next h = some k → some k ∉ queried (ab t) h) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] [iBp : NeZero o.p.B]
    (hBK : K * o.e.g.q.B = 2 ^ w) (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (hpd : o.p.dom = o.e.g.q.dom) (hpt : o.p.tau = o.e.g.q.tau) (hw : 16 ≤ w)
    (hnw : o.e.g.q.n < 2 ^ w) (hdom : wd w o.e.g.q.dom ≠ wd w o.e.g.q.domD)
    {τP bP τB bB τC bC jP jC : ℕ}
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w)
    (hPB : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τB bB)
    (hPC : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τC bC)
    (hBC : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hPU : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hBU : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hCU : ∀ x, x ∈ tagS (w := w) τC bC → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hqP : ∀ q, qR o.e.g.q.qA I q ∉ tagS τP bP)
    (hqB : ∀ q, qR o.e.g.q.qA I q ∉ tagS τB bB)
    (hqC : ∀ q, qR o.e.g.q.qA I q ∉ tagS τC bC)
    (hPf : ∀ O O', h4 o.p jP τP bP jB τB bB jC τC bC O = h4 o.p jP τP bP jB τB bB jC τC bC O' →
      HPf O = HPf O')
    (hBf : ∀ O O', h4 o.p jP τP bP jB τB bB jC τC bC O = h4 o.p jP τP bP jB τB bB jC τC bC O' →
      HBf O = HBf O')
    (hCf : ∀ O O', h4 o.p jP τP bP jB τB bB jC τC bC O = h4 o.p jP τP bP jB τB bB jC τC bC O' →
      HCf O = HCf O')
    (a : Lat o.e.g K) (hGd : GdL o.e.g a)
    {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (ν : PMF Trace)
    :
    (PMF.uniformOfFintype (Oracle w)).bind (fun O =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind fun π =>
        CombX.C6Mass.Sfull o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) I a.2.1
          (clipF o.e.g.m StP) lay stp (clipF o.e.g.m StC) tbP tb ν
          (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
          (HC := fun O => O ∘ tagF τC bC)
          (PsiRA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
            (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
            (OrunI o I hBK a O π) ab T (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι)
          (OrunI o I hBK a O π) π) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind fun π =>
      (law4 jP jB jC o.p.B).bind fun t =>
        SfLA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
            (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) I ab T hpB hn ι a
          (lift4 (h4 o.p jP τP bP jB τB bB jC τC bC) id
            (pt I (binC o.e.g o.p hpB a
              (cvec o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) a.2.1 π)) t))
          π t.2.2.2 τP bP τB bB τC bC StP lay stp StC tbP tb ν := by
  rw [PMF.bind_comm]
  congr 1
  funext π
  exact sfull_avgLA o I ab hI hJ hval T hBK hpB hn ι hpd hpt hw hnw hdom hjP hbP hjB hbB hjC hbC
    hPB hPC hBC hPU hBU hCU hqP hqB hqC hPf hBf hCf a hGd π StP lay stp hstp StC tbP tb ν
open Classical in
theorem hsub_of_LA (I : Fin o.e.g.q.n → Elem w) (ab : Trace → OblivHT.Adversary w o.e.g.q.n)
    (hI : ∀ t, (ab t).input = I) (hJ : DistinctKeys I)
    (hval : ∀ t h k, (ab t).next h = some k → some k ∉ queried (ab t) h) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] [iBp : NeZero o.p.B]
    (hBK : K * o.e.g.q.B = 2 ^ w) (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (hpd : o.p.dom = o.e.g.q.dom) (hpt : o.p.tau = o.e.g.q.tau) (hw : 16 ≤ w)
    (hnw : o.e.g.q.n < 2 ^ w) (hdom : wd w o.e.g.q.dom ≠ wd w o.e.g.q.domD)
    {τP bP τB bB τC bC jP jC : ℕ}
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w)
    (hPB : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τB bB)
    (hPC : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τC bC)
    (hBC : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hPU : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hBU : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hCU : ∀ x, x ∈ tagS (w := w) τC bC → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hqP : ∀ q, qR o.e.g.q.qA I q ∉ tagS τP bP)
    (hqB : ∀ q, qR o.e.g.q.qA I q ∉ tagS τB bB)
    (hqC : ∀ q, qR o.e.g.q.qA I q ∉ tagS τC bC)
    (hPf : ∀ O O', h4 o.p jP τP bP jB τB bB jC τC bC O = h4 o.p jP τP bP jB τB bB jC τC bC O' →
      HPf O = HPf O')
    (hBf : ∀ O O', h4 o.p jP τP bP jB τB bB jC τC bC O = h4 o.p jP τP bP jB τB bB jC τC bC O' →
      HBf O = HBf O')
    (hCf : ∀ O O', h4 o.p jP τP bP jB τB bB jC τC bC O = h4 o.p jP τP bP jB τB bB jC τC bC O' →
      HCf O = HCf O')
    {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (ν : PMF Trace)
    (Sim : ℕ → PMF (List Trace)) (κ : StashKernel w o.e.g.q.n o.e.g.m o.e.g.m)
    (hL : ∀ z, ∑' a, (Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK) a *
        (if GdL o.e.g a then
          ((PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind fun π =>
            (law4 jP jB jC o.p.B).bind fun t =>
            SfLA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
            (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) I ab T hpB hn ι a
              (lift4 (h4 o.p jP τP bP jB τB bB jC τC bC) id
                (pt I (binC o.e.g o.p hpB a
                  (cvec o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) a.2.1 π)) t))
              π t.2.2.2 τP bP τB bB τC bC StP lay stp StC tbP tb ν) z else 0) ≤
        idealExpXA o.e.g.m o.e.g.m Sim κ I ab T z) :
    ∀ z, ∑' a, (Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK) a *
        (if GdL o.e.g a then
          (((PMF.uniformOfFintype (Oracle w)).bind fun O =>
            (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind fun π =>
              CombX.C6Mass.Sfull o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) I a.2.1
              (clipF o.e.g.m StP) lay stp (clipF o.e.g.m StC) tbP tb ν
              (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
              (HC := fun O => O ∘ tagF τC bC)
              (PsiRA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
                (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
                (OrunI o I hBK a O π) ab T (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι)
              (OrunI o I hBK a O π) π) z) else 0) ≤
        idealExpXA o.e.g.m o.e.g.m Sim κ I ab T z := by
  intro z
  refine le_trans (le_of_eq ?_) (hL z)
  refine tsum_congr fun a => ?_
  by_cases ha : GdL o.e.g a
  · rw [if_pos ha, if_pos ha, mix_avgLA o I ab hI hJ hval T hBK hpB hn ι hpd hpt hw hnw hdom hjP hbP
      hjB hbB hjC hbC hPB hPC hBC hPU hBU hCU hqP hqB hqC hPf hBf hCf a ha StP lay stp hstp StC tbP
      tb ν]
  · rw [if_neg ha, if_neg ha]
open Classical in
theorem sfL_congrA (I : Fin o.e.g.q.n → Elem w) (ab : Trace → OblivHT.Adversary w o.e.g.q.n)
    (T : ℕ) (hpB : o.p.B = o.e.g.q.B)
    (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    {K : ℕ} (a : Lat o.e.g K) (O₁ O₂ : Oracle w) (π : Equiv.Perm (Fin o.e.g.q.n))
    (uk : Word w → Fin o.p.B) (τP bP τB bB τC bC : ℕ) {jP jC : ℕ} {Λ : Type} [iF : Fintype Λ]
    [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (ν : PMF Trace)
    (eP : OblivHTSpec.hsh jP (O₁ ∘ tagF τP bP) = OblivHTSpec.hsh jP (O₂ ∘ tagF τP bP))
    (eB : OblivHTSpec.hsh jB (O₁ ∘ tagF τB bB) = OblivHTSpec.hsh jB (O₂ ∘ tagF τB bB))
    (eC : OblivHTSpec.hsh jC (O₁ ∘ tagF τC bC) = OblivHTSpec.hsh jC (O₂ ∘ tagF τC bC))
    (ePf : HPf O₁ = HPf O₂) (eBf : HBf O₁ = HBf O₂) (eCf : HCf O₁ = HCf O₂) :
    SfLA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
        (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) I ab T hpB hn ι a O₁ π uk
        τP bP τB bB τC bC StP lay stp StC tbP tb ν =
      SfLA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
        (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) I ab T hpB hn ι a O₂ π uk
        τP bP τB bB τC bC StP lay stp StC tbP tb ν := by
  have eM : mgH (jB := jB) (jC := jC') o.p O₁ HPf = mgH o.p O₂ HPf := by
    funext k y; simp only [mgH, ePf]
  unfold SfLA SfLb LBof
  simp only [StPof, StCof, ICof, sig0, XPof, XBof, XCof, stS, eP, eB, eC, ePf, eBf, eCf, eM]
open Classical in
theorem hsub_of_L3A (I : Fin o.e.g.q.n → Elem w) (ab : Trace → OblivHT.Adversary w o.e.g.q.n)
    (hI : ∀ t, (ab t).input = I) (hJ : DistinctKeys I)
    (hval : ∀ t h k, (ab t).next h = some k → some k ∉ queried (ab t) h) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] [iBp : NeZero o.p.B]
    (hBK : K * o.e.g.q.B = 2 ^ w) (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (hpd : o.p.dom = o.e.g.q.dom) (hpt : o.p.tau = o.e.g.q.tau) (hw : 16 ≤ w)
    (hnw : o.e.g.q.n < 2 ^ w) (hdom : wd w o.e.g.q.dom ≠ wd w o.e.g.q.domD)
    {τP bP τB bB τC bC jP jC : ℕ}
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w)
    (hPB : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τB bB)
    (hPC : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τC bC)
    (hBC : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hPU : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hBU : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hCU : ∀ x, x ∈ tagS (w := w) τC bC → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hqP : ∀ q, qR o.e.g.q.qA I q ∉ tagS τP bP)
    (hqB : ∀ q, qR o.e.g.q.qA I q ∉ tagS τB bB)
    (hqC : ∀ q, qR o.e.g.q.qA I q ∉ tagS τC bC)
    (hPf : ∀ O O', H3 o.p jP τP bP jB τB bB jC τC bC O = H3 o.p jP τP bP jB τB bB jC τC bC O' →
      HPf O = HPf O')
    (hBf : ∀ O O', H3 o.p jP τP bP jB τB bB jC τC bC O = H3 o.p jP τP bP jB τB bB jC τC bC O' →
      HBf O = HBf O')
    (hCf : ∀ O O', H3 o.p jP τP bP jB τB bB jC τC bC O = H3 o.p jP τP bP jB τB bB jC τC bC O' →
      HCf O = HCf O')
    {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (ν : PMF Trace)
    (Sim : ℕ → PMF (List Trace)) (κ : StashKernel w o.e.g.q.n o.e.g.m o.e.g.m)
    (hL3 : ∀ z, ∑' a, (Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK) a *
        (if GdL o.e.g a then
          ((law4 jP jB jC o.p.B).bind fun t =>
            (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind fun π =>
            SfLA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
            (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) I ab T hpB hn ι a
              (lift4 (h4 o.p jP τP bP jB τB bB jC τC bC) id t)
              π t.2.2.2 τP bP τB bB τC bC StP lay stp StC tbP tb ν) z else 0) ≤
        idealExpXA o.e.g.m o.e.g.m Sim κ I ab T z) :
    ∀ z, ∑' a, (Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK) a *
        (if GdL o.e.g a then
          (((PMF.uniformOfFintype (Oracle w)).bind fun O =>
            (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind fun π =>
              CombX.C6Mass.Sfull o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) I a.2.1
              (clipF o.e.g.m StP) lay stp (clipF o.e.g.m StC) tbP tb ν
              (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
              (HC := fun O => O ∘ tagF τC bC)
              (PsiRA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
                (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
                (OrunI o I hBK a O π) ab T (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι)
              (OrunI o I hBK a O π) π) z) else 0) ≤
        idealExpXA o.e.g.m o.e.g.m Sim κ I ab T z := by
  have hw1 : 1 ≤ w := by omega
  have hsurj := h4_surj hw1 o.p (hBKp o.e.g o.p hpB hBK) hjP hbP hjB hbB hjC hbC hPB hPC hBC hPU hBU
    hCU (τP := τP) (τB := τB) (τC := τC)
  refine hsub_of_LA o I ab hI hJ hval T hBK hpB hn ι hpd hpt hw hnw hdom hjP hbP hjB hbB hjC hbC hPB
    hPC hBC hPU hBU hCU hqP hqB hqC (fun O O' h => hPf O O' (H3_of_h4 _ _ _ _ _ _ _ _ _ _ _ _ h))
    (fun O O' h => hBf O O' (H3_of_h4 _ _ _ _ _ _ _ _ _ _ _ _ h))
    (fun O O' h => hCf O O' (H3_of_h4 _ _ _ _ _ _ _ _ _ _ _ _ h)) StP lay stp hstp StC tbP tb ν Sim κ
    (fun z => le_trans (le_of_eq ?_) (hL3 z))
  refine tsum_congr fun a => ?_
  by_cases ha : GdL o.e.g a
  · rw [if_pos ha, if_pos ha]
    refine congrArg (fun P : PMF (Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m)) =>
      (Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK) a * P z) ?_
    rw [PMF.bind_comm]
    refine congrArg (fun F => (law4 jP jB jC o.p.B).bind F) (funext fun t => ?_)
    refine congrArg (fun F => (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind F)
      (funext fun π => ?_)
    set x := pt I (binC o.e.g o.p hpB a
      (cvec o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) a.2.1 π)) t
    have h1 := h4_lift4 (h4 o.p jP τP bP jB τB bB jC τC bC) x (hsurj x)
    have h2 := h4_lift4 (h4 o.p jP τP bP jB τB bB jC τC bC) t (hsurj t)
    have e3 : H3 o.p jP τP bP jB τB bB jC τC bC (lift4 (h4 o.p jP τP bP jB τB bB jC τC bC) id x) =
        H3 o.p jP τP bP jB τB bB jC τC bC (lift4 (h4 o.p jP τP bP jB τB bB jC τC bC) id t) := by
      unfold H3; rw [h1, h2]; rfl
    refine sfL_congrA o I ab T hpB hn ι a _ _ π t.2.2.2 τP bP τB bB τC bC StP lay stp StC tbP tb ν
      (congrArg Prod.fst e3) (congrArg (fun y => y.2.1) e3) (congrArg (fun y => y.2.2) e3)
      (hPf _ _ e3) (hBf _ _ e3) (hCf _ _ e3)
  · rw [if_neg ha, if_neg ha]
end outer
end CombXA.C6Rw
end
section
set_option autoImplicit false
namespace CombXA.C6ClipA
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.JunkB CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost CombX.SpecS CombX.C6Clip CombX.C6Mass OblivHTXA CombX
open CombXA.C6Rw (PsiRA OrunI)
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
variable {w : ℕ}
section outer
variable (o : OG w) (hk : OGOK o) (hg : BGOK o.e.g)
  {τP bP τB bB τC bC : ℕ}
  {jP mP sP : ℕ}
  {RepP : Oracle w → (Fin (o.e.g.q.n - o.e.g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
    Finset (Fin (o.e.g.q.n - o.e.g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec o.e.g.MP (fun O => O ∘ tagF τP bP) o.e.g.fuP jP mP sP RepP StP tbP
    teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin o.e.g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin o.e.g.q.μ)) → (Fin o.e.g.q.μ → Elem w) → Regs w 960 →
    Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec o.e.g.MB (fun O => O ∘ tagF τB bB) o.e.g.fuBn jB m s L Λ act lay stp ν Z
    κE θ' Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo o.e.g m cOff) {pB cB : ℕ} (hE : EGeo o.e.g pB cB) (he : EGOK o.e)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (o.e.g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec o.e.g.MC (fun O => O ∘ tagF τC bC) o.e.g.fuC jC mC sC RepC StC tb
    teC LTC)
  {fP jP' fB m₁B fC jC' : ℕ} {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {teP' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {Λ₁ : Type} [iF₁ : Fintype Λ₁] [iN₁ : Nonempty Λ₁] {act₁ : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ₁}
  {lay₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin m₁B → Option (Fin o.e.g.q.μ)}
  {ν₁ : PMF Trace} {Z₁ : Type} {κE₁ : (Fin L → Bool) → PMF Z₁}
  {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
  {GoodB : Oracle w → (Fin o.e.g.q.μ → Elem w) → Prop} {teB : Trace} {LTB : SmallX.Bins jB → Trace}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teC' : Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  (SPl : LkX o.p.MP fP jP' HPf RepP teP' LTP')
  (SBl : CombX.SpecB2 o.p.MB fB jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCl : LkX o.p.MC fC jC' HCf RepC teC' LTC')
  (SPe : LkX o.e.g.MP o.e.fuPe jP' HPf RepP teP' LTP')
  (SBe : CombX.SpecB2 o.e.g.MB o.e.fuBe jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCe : LkX o.e.g.MC o.e.fuCe jC' HCf RepC teC' LTC')
open Classical in
include hk hg SP S hstp hCG hE he SC SPl SBl SCl SPe SBe SCe in
theorem real_idealCA (fuel : ℕ) (hfuel : fuel = 1 + F100 o.e.g)
    (I : Fin o.e.g.q.n → Elem w) (hJ : DistinctKeys I)
    (ab : Trace → OblivHT.Adversary w o.e.g.q.n) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] (hBK : K * o.e.g.q.B = 2 ^ w)
    (hdom : CombX.Look.wd w o.e.g.q.dom ≠ CombX.Look.wd w o.e.g.q.domD)
    (hdD : wd w o.p.dom ≠ wd w o.e.g.q.domD)
    (hsub0 : ∀ r c, PO o r = some c → ∀ ri x nx, c.M.step ri = .query x nx →
      x 1 ≠ wd w o.e.g.q.domD)
    (hμ : o.e.g.q.μ < 2 ^ w)
    (hP0 : ∀ O X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ O ℓ X r m, Rep O ℓ X r m → Rep O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ O X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hpbP : o.p.bP = o.e.g.q.ovA) (hpSP : o.p.SpP = o.e.g.SpP) (hpbB : o.p.bB = o.e.g.q.binA)
    (hpSB : o.p.SpB = o.e.g.q.st) (hpB : o.p.B = o.e.g.q.B) (hpbC : o.p.bC = o.e.g.bC)
    (hpSC : o.p.SpC = o.e.g.SpC)
    (hlay : o.p.bB + o.p.B * o.p.SpB ≤ o.p.bP ∧ o.p.bP + o.p.SpP ≤ o.p.bC)
    (haP : ∀ a, ∀ e ∈ LTP' a, e.2 < o.p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < o.p.SpB) (haC : ∀ c, ∀ e ∈ LTC' c, e.2 < o.p.SpC)
    (hbL : ∀ a b c, (LTP' a).length + (LTB b).length + (LTC' c).length ≤ o.p.Cl)
    (hX : o.e.g.bC + o.e.g.SpC ≤ o.e.XA + 3 * o.e.NT)
    (htP : ∀ a ∈ teP', a.2 < o.e.g.SpP) (htB : ∀ a ∈ teB, a.2 < o.e.g.q.st)
    (htC : ∀ a ∈ teC', a.2 < o.e.g.SpC)
    (hcn : teP'.length + o.e.g.q.B * teB.length + teC'.length + K330 o.e < o.e.g.C)
    (hsP : 3 * (o.e.g.q.n - o.e.g.q.nK) ≤ o.e.g.SpP)
    (hbP3 : 3 * o.e.g.q.n ≤ o.p.bB) (hl : Lay o.e (3 * o.e.g.q.n))
    (hfL : fL fP fB fC ≤ fuel) (hfE : 1 + F300 o.e ≤ fuel)
    (TB : ℕ) (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < o.e.g.q.st) ∧ tr.length ≤ TB)
    (htbP : ∀ e ∈ tbP, e.2 < o.e.g.SpP) (htb : ∀ e ∈ tb, e.2 < o.e.g.SpC)
    (hb : c1 o.e.g + 2 * (ccTC w o.e.g.q.n).cost + KRD o.e.g + tbP.length + o.e.g.q.B * TB +
      2 * (2 * o.e.g.NI) + tb.length + K200 o.e.g < o.e.g.C)
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hmP : 16 * (o.e.g.q.n - o.e.g.q.nK) ≤ 2 ^ jP)
    (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w) (hmB : 16 * o.e.g.q.μ ≤ 2 ^ jB)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w) (hmC : 16 * (o.e.g.q.B * m) ≤ 2 ^ jC)
    (hdisj : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hqP : ∀ p, qR o.e.g.q.qA I p ∉ tagS τP bP)
    (hqB : ∀ p, qR o.e.g.q.qA I p ∉ tagS τB bB)
    (hqC : ∀ p, qR o.e.g.q.qA I p ∉ tagS τC bC)
    (hmPe : mP = o.e.g.m) (hmCe : mC = o.e.g.m)
    (hpB' : pB = o.e.g.q.ovA + 3 * (o.e.g.q.n - o.e.g.q.nK))
    (hszP : 3 * (o.e.g.q.n - o.e.g.q.nK) + 3 * o.e.g.m ≤ o.e.g.SpP)
    (hcB : cB = o.e.g.bC + 3 * (o.e.g.q.B * m)) (hszC : 3 * (o.e.g.q.B * m) + 3 * o.e.g.m ≤ o.e.g.SpC)
    (hst : 3 * o.e.g.q.μ ≤ o.e.g.q.st) (ho : EOGeo o.e) (hn : o.e.g.q.n ≤ o.e.NT)
    (hs : ∀ a < 3 * o.e.g.q.n, o.e.srcO a = o.e.XA + a)
    (hSG : SrcGeo o.e (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.μ (o.e.g.q.B * m))
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (hA : EAGeo o.e (sRof o.e ι))
    (hι : Function.Injective ι)
    (Sim : ℕ → PMF (List Trace)) (κ : StashKernel w o.e.g.q.n o.e.g.m o.e.g.m)
    (hsub : ∀ z, ∑' a, (Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK) a *
        (if GdL o.e.g a then
          (((PMF.uniformOfFintype (Oracle w)).bind fun O =>
            (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind fun π =>
              CombX.C6Mass.Sfull o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) I a.2.1
              (clipF o.e.g.m StP) lay stp (clipF o.e.g.m StC) tbP tb ν
              (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
              (HC := fun O => O ∘ tagF τC bC)
              (PsiRA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
                (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
                (OrunI o I hBK a O π) ab T (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι)
              (OrunI o I hBK a O π) π) z) else 0) ≤
        idealExpXA o.e.g.m o.e.g.m Sim κ I ab T z) :
    Close (realExpXA o.e.g.m o.e.g.m (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel I ab T)
      (idealExpXA o.e.g.m o.e.g.m Sim κ I ab T)
      (del140 o.e.g sP s sC m + uprob (fun p : (Fin o.e.g.q.n → Fin o.e.g.q.B) ×
          (Fin o.e.g.q.nK → Fin o.e.g.q.B) => ¬ GLoad o.e.g.q.μ p.1 p.2) +
        (del140 o.e.g sP s sC m + del140 o.e.g sP s sC m)) := by
  obtain ⟨Y, hY⟩ := CombX.C6Mass.fill_bad (Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK) (GdL o.e.g)
    (fun a => (PMF.uniformOfFintype (Oracle w)).bind fun O =>
            (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind fun π =>
              CombX.C6Mass.Sfull o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) I a.2.1
              (clipF o.e.g.m StP) lay stp (clipF o.e.g.m StC) tbP tb ν
              (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
              (HC := fun O => O ∘ tagF τC bC)
              (PsiRA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
                (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
                (OrunI o I hBK a O π) ab T (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι)
              (OrunI o I hBK a O π) π) _ hsub
  have h := OptHT.comb_real_full_xa o hk hg SP S hstp hCG hE he SC SPl SBl SCl SPe SBe SCe fuel
    hfuel I hJ ab T hBK hdom hdD hsub0 hμ hP0 hB0 hC0 hpbP hpSP hpbB hpSB hpB hpbC hpSC hlay haP haB
    haC hbL hX htP htB htC hcn hsP hbP3 hl hfL hfE TB hν htbP htb hb hjP hbP hmP hjB hbB hmB hjC hbC
    hmC hdisj hqP hqB hqC (fun _ _ => Y) hmPe hmCe hpB' hszP hcB hszC hst ho hn hs hSG ι hA hι
  rw [← hY]
  refine (congrArg (fun P => Close _ P _) ?_).mp h
  congr 1
  funext a
  by_cases ha : GdL o.e.g a
  · simp only [if_pos ha]
  · simp only [if_neg ha]
    exact PMF.bind_const _ _
end outer
end CombXA.C6ClipA
end
section
set_option autoImplicit false
namespace CombXA.C6Glue
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.SecXCond CombX.C6Glue CombX.C6GlueA OblivHTXA
open scoped ENNReal
variable {w n : ℕ} {X : Type} [iXf : Fintype X] [iXn : Nonempty X]
theorem idealXA_eq {m₁ m₂ : ℕ} (I : Fin n → Elem w) (ab : Trace → OblivHT.Adversary w n)
    (Ptb : PMF Trace) (LT : X → Trace) (TX : Trace) (κ : StashKernel w n m₁ m₂) (T : ℕ) :
    idealExpXA m₁ m₂ (simG Ptb LT TX) κ I ab T =
      Ptb.bind fun tb => (idealP (nxA (ansI (ab tb)) LT) T []).bind fun h =>
        (κ I (queried (ab tb) h) tb h).bind fun f => postX I (queried (ab tb) h) tb h TX f := by
  unfold idealExpXA simG
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind Ptb) (funext fun tb => ?_)
  rw [PMF.bind_map, ← ideal_lk (ab tb) LT TX T [] [tb] rfl, PMF.bind_map]
  refine bind_congr_supp _ _ _ fun trs htrs => ?_
  have hl := iidTr_len LT T trs htrs
  have eT : (tb :: (trs ++ [TX])).getD (T + 1) [] = TX := by
    rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [hl]
  simp only [Function.comp_apply, eT]
  rfl
section kernel
variable {Ω : Type} {m₁ m₂ : ℕ}
open Classical in
theorem glueA (I : Fin n → Elem w) (ab : Trace → OblivHT.Adversary w n) (μ : PMF Ω)
    (G : Ω → Prop) (H : Ω → Word w → X)
    (tb : Ω → Trace) (F : Ω → PMF ((Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))))
    (LT : X → Trace) (Ptb : PMF Trace) (TX : Trace) (T : ℕ)
    (hU : ∀ tb₀ h, ∑' ω, μ ω * (if G ω ∧ tb ω = tb₀ then
        realP (ab tb₀).next (nxA (ansI (ab tb₀)) LT) (H ω) T [] h else 0) ≤
      Ptb tb₀ * idealP (nxA (ansI (ab tb₀)) LT) T [] h)
    (z : Option (OutcomeX w n m₁ m₂)) :
    ∑' ω, μ ω * (if G ω then ((realP (ab (tb ω)).next (nxA (ansI (ab (tb ω))) LT) (H ω) T []).bind
        fun h => (F ω).bind fun f => postX I (queried (ab (tb ω)) h) (tb ω) h TX f) z else 0) ≤
      (Ptb.bind fun tb₀ => (idealP (nxA (ansI (ab tb₀)) LT) T []).bind fun h =>
        (kapW μ G H tb F LT (queried (ab tb₀) h) tb₀ h).bind fun f =>
          postX I (queried (ab tb₀) h) tb₀ h TX f) z := by
  have eA : ∀ ω, μ ω * (if G ω then ((realP (ab (tb ω)).next (nxA (ansI (ab (tb ω))) LT) (H ω) T
      []).bind fun h => (F ω).bind fun f => postX I (queried (ab (tb ω)) h) (tb ω) h TX f) z
      else 0) =
      ∑' (tb₀ : Trace) (h : LHist w) (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))),
        μ ω * (if G ω ∧ tb ω = tb₀ then
          realP (ab tb₀).next (nxA (ansI (ab tb₀)) LT) (H ω) T [] h * F ω f else 0) *
          postX I (queried (ab tb₀) h) tb₀ h TX f z := by
    intro ω
    rw [tsum_eq_single (tb ω) (fun tb₀ hne => by
      refine ENNReal.tsum_eq_zero.mpr fun h => ENNReal.tsum_eq_zero.mpr fun f => ?_
      rw [if_neg (fun x => hne x.2.symm)]; simp)]
    simp only [and_true]
    by_cases hg : G ω
    · simp only [if_pos hg, PMF.bind_apply]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun h => ?_
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun f => ?_
      ring
    · simp only [if_neg hg, mul_zero, zero_mul, tsum_zero]
  rw [tsum_congr eA]
  rw [ENNReal.tsum_comm, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun tb₀ => ?_
  rw [ENNReal.tsum_comm, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun h => ?_
  rw [ENNReal.tsum_comm, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun f => ?_
  rw [ENNReal.tsum_mul_right]
  have k := key_le (ab tb₀) μ G H tb F LT Ptb T tb₀ h (hU tb₀ h) f
  calc (∑' ω, μ ω * (if G ω ∧ tb ω = tb₀ then
        realP (ab tb₀).next (nxA (ansI (ab tb₀)) LT) (H ω) T [] h * F ω f else 0)) *
        postX I (queried (ab tb₀) h) tb₀ h TX f z
      ≤ (Ptb tb₀ * idealP (nxA (ansI (ab tb₀)) LT) T [] h *
          kapW μ G H tb F LT (queried (ab tb₀) h) tb₀ h f) *
          postX I (queried (ab tb₀) h) tb₀ h TX f z := by gcongr
    _ = _ := by ring
open Classical in
theorem glueXA (I : Fin n → Elem w) (ab : Trace → OblivHT.Adversary w n)
    (μ : (Fin n → Elem w) → PMF Ω)
    (G : (Fin n → Elem w) → Ω → Prop) (H : (Fin n → Elem w) → Ω → Word w → X)
    (tb : (Fin n → Elem w) → Ω → Trace)
    (F : (Fin n → Elem w) → Ω → PMF ((Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))))
    (LT : X → Trace) (Ptb : PMF Trace) (TX : Trace) (T : ℕ)
    (hU : ∀ tb₀ h, ∑' ω, μ I ω * (if G I ω ∧ tb I ω = tb₀ then
        realP (ab tb₀).next (nxA (ansI (ab tb₀)) LT) (H I ω) T [] h else 0) ≤
      Ptb tb₀ * idealP (nxA (ansI (ab tb₀)) LT) T [] h)
    (z : Option (OutcomeX w n m₁ m₂)) :
    ∑' ω, μ I ω * (if G I ω then
        ((realP (ab (tb I ω)).next (nxA (ansI (ab (tb I ω))) LT) (H I ω) T []).bind fun h =>
          (F I ω).bind fun f => postX I (queried (ab (tb I ω)) h) (tb I ω) h TX f) z
        else 0) ≤
      idealExpXA m₁ m₂ (simG Ptb LT TX) (kapG μ G H tb F LT) I ab T z := by
  rw [idealXA_eq]
  exact glueA I ab (μ I) (G I) (H I) (tb I) (F I) LT Ptb TX T hU z
open Classical in
theorem glue_avgA (I : Fin n → Elem w) (ab : Trace → OblivHT.Adversary w n)
    (μ : (Fin n → Elem w) → PMF Ω)
    (G : (Fin n → Elem w) → Ω → Prop) (H : (Fin n → Elem w) → Ω → Word w → X)
    (tb : (Fin n → Elem w) → Ω → Trace)
    (F : (Fin n → Elem w) → Ω → PMF ((Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))))
    (LT : X → Trace) (Ptb : PMF Trace) (TX : Trace) (T : ℕ)
    (tail : Ω → LHist w → PMF (Option (OutcomeX w n m₁ m₂)))
    (hU : ∀ tb₀ h, ∑' ω, μ I ω * (if G I ω ∧ tb I ω = tb₀ then
        realP (ab tb₀).next (nxA (ansI (ab tb₀)) LT) (H I ω) T [] h else 0) ≤
      Ptb tb₀ * idealP (nxA (ansI (ab tb₀)) LT) T [] h)
    (hE : ∀ tb₀ h z, ∑' ω, μ I ω * (if G I ω ∧ tb I ω = tb₀ then
        realP (ab tb₀).next (nxA (ansI (ab tb₀)) LT) (H I ω) T [] h * tail ω h z else 0) ≤
      ∑' ω, μ I ω * (if G I ω ∧ tb I ω = tb₀ then
        realP (ab tb₀).next (nxA (ansI (ab tb₀)) LT) (H I ω) T [] h *
          ((F I ω).bind fun f => postX I (queried (ab tb₀) h) tb₀ h TX f) z else 0))
    (z : Option (OutcomeX w n m₁ m₂)) :
    ∑' ω, μ I ω * (if G I ω then
        ((realP (ab (tb I ω)).next (nxA (ansI (ab (tb I ω))) LT) (H I ω) T []).bind (tail ω)) z
        else 0) ≤
      idealExpXA m₁ m₂ (simG Ptb LT TX) (kapG μ G H tb F LT) I ab T z := by
  refine le_trans ?_ (glueXA I ab μ G H tb F LT Ptb TX T hU z)
  have e1 := spread (μ I) (G I) (tb I)
    (fun ω => realP (ab (tb I ω)).next (nxA (ansI (ab (tb I ω))) LT) (H I ω) T [])
    (fun ω _ h => tail ω h) z
  have e2 := spread (μ I) (G I) (tb I)
    (fun ω => realP (ab (tb I ω)).next (nxA (ansI (ab (tb I ω))) LT) (H I ω) T [])
    (fun ω tb₀ h => (F I ω).bind fun f => postX I (queried (ab tb₀) h) tb₀ h TX f) z
  rw [e1, e2]
  refine ENNReal.tsum_le_tsum fun tb₀ => ENNReal.tsum_le_tsum fun h => ?_
  refine le_trans (le_of_eq ?_) (le_trans (hE tb₀ h z) (le_of_eq ?_))
  · refine tsum_congr fun ω => ?_
    by_cases hg : G I ω ∧ tb I ω = tb₀
    · rw [if_pos hg, if_pos hg, hg.2]
    · rw [if_neg hg, if_neg hg]
  · refine tsum_congr fun ω => ?_
    by_cases hg : G I ω ∧ tb I ω = tb₀
    · rw [if_pos hg, if_pos hg, hg.2]
    · rw [if_neg hg, if_neg hg]
end kernel
end CombXA.C6Glue
end
section
set_option autoImplicit false
namespace CombXA.C6W
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.JunkB CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost CombX.C6Mass CombX.C6Orun CombX.C6LkInst CombX.C6Lazy OblivRAMLib2.SecXCond CombX.SpecS CombX.C6Clip CombX.C6Data CombX.C6Ans CombX.C6Count
open OblivCircuit (Rec readRecs Circuit)
open OblivCircuit (uprob)
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6Lz
open scoped ENNReal
open CombX.C6W CombXA.C6Rw OblivHTXA
variable {w : ℕ}
section outer
variable (o : OG w)
  {L m : ℕ} {jP' jB jC' : ℕ} {Z₁ : Type}
  {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teP' teB teC' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {LTB : SmallX.Bins jB → Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  {κE₁ : (Fin L → Bool) → PMF Z₁} {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
open Classical in
theorem sfLb_world (J : Fin o.e.g.q.n → Elem w) (adv : OblivHT.Adversary w o.e.g.q.n)
    (hJI : adv.input = J) (hJ : DistinctKeys J) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] (hpB : o.p.B = o.e.g.q.B) (hw1 : 1 ≤ w)
    (hnw : o.e.g.q.n < 2 ^ w) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (a : Lat o.e.g K) (hGd : GdL o.e.g a) (O' : Oracle w) (π : Equiv.Perm (Fin o.e.g.q.n))
    (uk : Word w → Fin o.p.B)
    (τP bP τB bB τC bC : ℕ) {jP jC : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (cs : List (BCo Λ m)) :
    SfLb o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
        (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) J adv T hpB hn ι a O' π
        uk τP bP τB bB τC bC StP lay stp StC tbP tb cs =
      (PMF.uniformOfFintype (Word w → YH o.p jB jC')).bind fun ψ =>
        (realP adv.next (nxA (ansI adv) (LTH o.p LTP' LTB LTC'))
          (HcG (idxJ J) (crsJ hpB.symm (RoJ o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) π a.2.1))
            (HPf O') (HBf O') (HCf O') uk ψ) T []).bind fun h =>
        tailW o (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) adv hpB hn ι
          a O' π τP bP τB bB τC bC StP lay stp StC tbP tb cs h := by
  subst hJI
  unfold SfLb tailW
  rw [ah_ansI]
  refine Eq.trans (bind_swap3 _ _ _ ((PMF.uniformOfFintype (Word w → YH o.p jB jC')).bind fun ψ =>
    realP adv.next (nxA (ansI adv) (LTH o.p LTP' LTB LTC'))
      (HcG (idxJ adv.input) (crsJ hpB.symm (RoJ o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) π a.2.1))
        (HPf O') (HBf O') (HCf O') uk ψ) T []) _ ?hQ) ?e
  case e =>
    simp only [PMF.bind_bind]
  case hQ =>
    intro A1 hA1
    have hm := fun ψ => mix_hcg o.e.g o.p hpB adv hJ hw1 hnw a hGd O' π uk
      (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB) (HC := fun O => O ∘ tagF τC bC)
      (clipF o.e.g.m StP) stp (clipF o.e.g.m StC) cs A1 (clip_cover StP _ A1 hA1) HPf HBf HCf ψ
    simp only at hm
    simp only [hm]
open Classical in
theorem sfL_worldA (I : Fin o.e.g.q.n → Elem w) (ab : Trace → OblivHT.Adversary w o.e.g.q.n)
    (hI : ∀ t, (ab t).input = I) (hJ : DistinctKeys I) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] (hpB : o.p.B = o.e.g.q.B) (hw1 : 1 ≤ w)
    (hnw : o.e.g.q.n < 2 ^ w) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (a : Lat o.e.g K) (hGd : GdL o.e.g a) (O' : Oracle w) (π : Equiv.Perm (Fin o.e.g.q.n))
    (uk : Word w → Fin o.p.B)
    (τP bP τB bB τC bC : ℕ) {jP jC : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (ν : PMF Trace) :
    SfLA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
        (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) I ab T hpB hn ι a O' π uk
        τP bP τB bB τC bC StP lay stp StC tbP tb ν =
      (lpL (ρB (Λ := Λ) (m := m) ν) o.e.g.q.B).bind fun cs =>
        (PMF.uniformOfFintype (Word w → YH o.p jB jC')).bind fun ψ =>
          (realP (ab (trW o tbP tb a cs)).next
            (nxA (ansI (ab (trW o tbP tb a cs))) (LTH o.p LTP' LTB LTC'))
            (HcG (idxJ I) (crsJ hpB.symm (RoJ o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) π a.2.1))
              (HPf O') (HBf O') (HCf O') uk ψ) T []).bind fun h =>
          tailW o (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
            (ab (trW o tbP tb a cs)) hpB hn ι a O' π τP bP τB bB τC bC StP lay stp StC tbP tb cs h := by
  unfold SfLA
  refine congrArg (PMF.bind _) (funext fun cs => ?_)
  exact sfLb_world o I (ab (trW o tbP tb a cs)) (hI _) hJ T hpB hw1 hnw hn ι a hGd O' π uk
    τP bP τB bB τC bC StP lay stp StC tbP tb cs
open Classical in
theorem hL3_worldA (I : Fin o.e.g.q.n → Elem w) (ab : Trace → OblivHT.Adversary w o.e.g.q.n)
    (hI : ∀ t, (ab t).input = I) (hJ : DistinctKeys I) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] [iBp : NeZero o.p.B]
    (hpB : o.p.B = o.e.g.q.B) (hw1 : 1 ≤ w)
    (hnw : o.e.g.q.n < 2 ^ w) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (τP bP τB bB τC bC jP jC : ℕ) {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (ν : PMF Trace) (u0 : Fin o.e.g.q.n → Fin K)
    (z : Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m)) :
    ∑' a, (Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK) a *
        (if GdL o.e.g a then
          ((law4 jP jB jC o.p.B).bind fun t =>
            (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind fun π =>
            SfLA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
              (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) I ab T hpB hn ι a
              (lift4 (h4 o.p jP τP bP jB τB bB jC τC bC) id t)
              π t.2.2.2 τP bP τB bB τC bC StP lay stp StC tbP tb ν) z else 0) =
      ∑' ω, (muW o (m := m) (jB := jB) (jC' := jC') jP jC Λ ν) ω *
        (if GdL o.e.g (ω.1.1, ω.2.1, u0) then
          ((realP (ab (tbW o tbP tb ω.1)).next
            (nxA (ansI (ab (tbW o tbP tb ω.1))) (LTH o.p LTP' LTB LTC'))
            (HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf)
              jP τP bP τB bB jC τC bC) I ω.2) T []).bind fun h =>
            tailW o (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
              (ab (tbW o tbP tb ω.1)) hpB hn ι
              (ω.1.1, ω.2.1, u0) (Ot o jP τP bP τB bB jC τC bC ω.2.2.1) ω.2.2.2.1
              τP bP τB bB τC bC StP lay stp StC tbP tb ω.1.2 h) z else 0) := by
  refine Eq.trans (tsum_congr fun a => ?_) (rearr _ _ (PMF.uniformOfFintype (Fin o.e.g.q.n → Fin K))
    _ _ _ _ (fun a => GdL o.e.g a) (fun a t π cs ψ =>
      (realP (ab (trW o tbP tb a cs)).next
        (nxA (ansI (ab (trW o tbP tb a cs))) (LTH o.p LTP' LTB LTC'))
        (HcG (idxJ I) (crsJ hpB.symm (RoJ o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) π a.2.1))
          (HPf (Ot o jP τP bP τB bB jC τC bC t)) (HBf (Ot o jP τP bP τB bB jC τC bC t))
          (HCf (Ot o jP τP bP τB bB jC τC bC t)) t.2.2.2 ψ) T []).bind fun h =>
        tailW o (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
          (ab (trW o tbP tb a cs)) hpB hn ι
          a (Ot o jP τP bP τB bB jC τC bC t) π τP bP τB bB τC bC StP lay stp StC tbP tb cs h)
    u0 (fun _ _ _ => Iff.rfl) (fun _ _ _ => rfl) z)
  by_cases hG : GdL o.e.g a
  · rw [if_pos hG, if_pos hG]
    congr 1
    simp only [sfL_worldA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB)
      (LTC' := LTC') (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
      I ab hI hJ T hpB hw1 hnw hn ι a hG]
    rfl
  · rw [if_neg hG, if_neg hG]; rfl
open Classical in
theorem hU_worldA (I : Fin o.e.g.q.n → Elem w) (ab : Trace → OblivHT.Adversary w o.e.g.q.n)
    (hI : ∀ t, (ab t).input = I)
    (hval : ∀ t h k, (ab t).next h = some k → some k ∉ queried (ab t) h) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iBp : NeZero o.p.B] (hpB : o.p.B = o.e.g.q.B)
    (τP bP τB bB τC bC jP jC : ℕ) (Λ : Type) [iF : Fintype Λ] [iN : Nonempty Λ]
    (ν : PMF Trace) (tbP tb : Trace) (u0 : Fin o.e.g.q.n → Fin K)
    (hφ : (law4 (w := w) jP jB jC o.p.B).map
        (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC) =
      PMF.uniformOfFintype _)
    (hnK : o.e.g.q.nK ≤ o.e.g.q.n) (tb₀ : Trace) (h : LHist w) :
    ∑' ω, (muW o (m := m) (jB := jB) (jC' := jC') jP jC Λ ν) ω *
        (if GdL o.e.g (ω.1.1, ω.2.1, u0) ∧ tbW o tbP tb ω.1 = tb₀ then
          realP (ab tb₀).next (nxA (ansI (ab tb₀)) (LTH o.p LTP' LTB LTC'))
            (HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf)
              jP τP bP τB bB jC τC bC) I ω.2) T [] h else 0) ≤
      (PtbW o (m := m) Λ ν tbP tb) tb₀ *
        idealP (nxA (ansI (ab tb₀)) (LTH o.p LTP' LTB LTC')) T [] h := by
  have k := hU_world o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB)
    (LTC' := LTC') (m := m) (ab tb₀) (hval tb₀) T hpB τP bP τB bB τC bC jP jC Λ ν tbP tb u0 hφ
    hnK tb₀ h
  rw [hI tb₀] at k
  exact k
end outer
end CombXA.C6W
end
section
set_option autoImplicit false
namespace CombXA.C6L3
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.JunkB CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost CombX.C6Mass CombX.C6Orun CombX.C6LkInst CombX.C6Lazy OblivRAMLib2.SecXCond CombX.SpecS CombX.C6Clip CombX.C6Data CombX.C6Ans CombX.C6Count
open OblivCircuit (Rec readRecs Circuit)
open OblivCircuit (uprob)
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6Lz
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6Lz CombX.C6W CombX.C6E
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6GlueA CombX.C6Lz CombX.C6W CombX.C6E CombX.C6WE
open scoped ENNReal
variable {w : ℕ}
section gen
variable {n : ℕ} {X : Type} [iXf : Fintype X] [iXn : Nonempty X] {Ω : Type} {m₁ m₂ : ℕ}
open Classical in
theorem hE_of1 (a : OblivHT.Adversary w n) (μ : PMF Ω) (G : Ω → Prop) (H : Ω → Word w → X)
    (tb : Ω → Trace) (fW : Ω → (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n)))
    (LT : X → Trace) (T : ℕ) (TX : Trace)
    (tail : Ω → LHist w → PMF (Option (OutcomeX w n m₁ m₂)))
    (Ex : Ω → LHist w → PMF (Fin n → Elem w))
    (htail : ∀ ω h, G ω → tail ω h =
      postG (tb ω) (placeArr a.input (fW ω).1) (placeArr a.input (fW ω).2) h (Ex ω h) TX)
    (tb₀ : Trace) (h : LHist w)
    (hX : ∀ f e, ∑' ω, μ ω * (if G ω ∧ tb ω = tb₀ ∧ fW ω = f then
        realP a.next (nxA (ansI a) LT) (H ω) T [] h * Ex ω h e else 0) ≤
      ∑' ω, μ ω * (if G ω ∧ tb ω = tb₀ ∧ fW ω = f then
        realP a.next (nxA (ansI a) LT) (H ω) T [] h * exI a.input (queried a h) f e else 0))
    (z : Option (OutcomeX w n m₁ m₂)) :
    ∑' ω, μ ω * (if G ω ∧ tb ω = tb₀ then
        realP a.next (nxA (ansI a) LT) (H ω) T [] h * tail ω h z else 0) ≤
      ∑' ω, μ ω * (if G ω ∧ tb ω = tb₀ then
        realP a.next (nxA (ansI a) LT) (H ω) T [] h *
          ((PMF.pure (fW ω)).bind fun f => postX a.input (queried a h) tb₀ h TX f) z else 0) := by
  have e1 : ∀ ω, μ ω * (if G ω ∧ tb ω = tb₀ then
      realP a.next (nxA (ansI a) LT) (H ω) T [] h * tail ω h z else 0) =
      μ ω * (if G ω ∧ tb ω = tb₀ then realP a.next (nxA (ansI a) LT) (H ω) T [] h *
        (postG tb₀ (placeArr a.input (fW ω).1) (placeArr a.input (fW ω).2) h (Ex ω h) TX) z
        else 0) := by
    intro ω
    by_cases hg : G ω ∧ tb ω = tb₀
    · rw [if_pos hg, if_pos hg, htail ω h hg.1, hg.2]
    · rw [if_neg hg, if_neg hg]
  have e2 : ∀ ω, μ ω * (if G ω ∧ tb ω = tb₀ then realP a.next (nxA (ansI a) LT) (H ω) T [] h *
          ((PMF.pure (fW ω)).bind fun f => postX a.input (queried a h) tb₀ h TX f) z else 0) =
      μ ω * (if G ω ∧ tb ω = tb₀ then realP a.next (nxA (ansI a) LT) (H ω) T [] h *
        (postG tb₀ (placeArr a.input (fW ω).1) (placeArr a.input (fW ω).2) h
          ((fun ω => exI a.input (queried a h) (fW ω)) ω) TX) z else 0) := by
    intro ω
    rw [PMF.pure_bind, postX_eq]
  rw [tsum_congr e1, tsum_congr e2,
    lhs_form μ G tb tb₀ (fun ω => realP a.next (nxA (ansI a) LT) (H ω) T [] h) fW a.input h TX
      (fun ω => Ex ω h) z,
    lhs_form μ G tb tb₀ (fun ω => realP a.next (nxA (ansI a) LT) (H ω) T [] h) fW a.input h TX
      (fun ω => exI a.input (queried a h) (fW ω)) z]
  refine ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun e => ?_
  refine mul_le_mul_of_nonneg_left (le_of_le_of_eq (hX f e) (tsum_congr fun ω => ?_)) zero_le
  by_cases hg : G ω ∧ tb ω = tb₀ ∧ fW ω = f
  · rw [if_pos hg, if_pos hg, hg.2.2]
  · rw [if_neg hg, if_neg hg]
end gen
open CombX.C6E CombX.C6L3 CombXA.C6Rw CombXA.C6W CombXA.C6Glue OblivHTXA
variable {w : ℕ}
section outer
variable (o : OG w)
  {L m : ℕ} {jP' jB jC' : ℕ} {Z₁ : Type}
  {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teP' teB teC' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {LTB : SmallX.Bins jB → Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  {κE₁ : (Fin L → Bool) → PMF Z₁} {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
open Classical in
theorem hL3_ofA (I : Fin o.e.g.q.n → Elem w) (ab : Trace → OblivHT.Adversary w o.e.g.q.n)
    (hI : ∀ t, (ab t).input = I) (hJ : DistinctKeys I)
    (hval : ∀ t h k, (ab t).next h = some k → some k ∉ queried (ab t) h) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] [iBp : NeZero o.p.B]
    (hpB : o.p.B = o.e.g.q.B) (hw1 : 1 ≤ w)
    (hnw : o.e.g.q.n < 2 ^ w) (hn : o.e.g.q.n ≤ o.e.NT) (hnK : o.e.g.q.nK ≤ o.e.g.q.n)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (τP bP τB bB τC bC jP jC : ℕ) {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (ν : PMF Trace) (u0 : Fin o.e.g.q.n → Fin K)
    (hφ : (law4 (w := w) jP jB jC o.p.B).map
        (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC) =
      PMF.uniformOfFintype _)
    (hXA : ∀ (tb₀ : Trace) (h : LHist w)
        (f : (Fin o.e.g.m → Option (Fin o.e.g.q.n)) × (Fin o.e.g.m → Option (Fin o.e.g.q.n)))
        (e : Fin o.e.g.q.n → Elem w),
      ∑' ω, (muW o (m := m) (jB := jB) (jC' := jC') jP jC Λ ν) ω *
          (if GdL o.e.g (ω.1.1, ω.2.1, u0) ∧ tbW o tbP tb ω.1 = tb₀ ∧
              fW o τP bP τB bB τC bC jP jC StP stp StC I ω = f then
            realP (ab tb₀).next (nxA (ansI (ab tb₀)) (LTH o.p LTP' LTB LTC'))
              (HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf)
                jP τP bP τB bB jC τC bC) I ω.2) T [] h *
            ExW o (κE₁ := κE₁) (θ₁ := θ₁) (ab tb₀) hpB hn ι τP bP τB bB τC bC jP jC StP lay stp StC
              ω h e
          else 0) ≤
        ∑' ω, (muW o (m := m) (jB := jB) (jC' := jC') jP jC Λ ν) ω *
          (if GdL o.e.g (ω.1.1, ω.2.1, u0) ∧ tbW o tbP tb ω.1 = tb₀ ∧
              fW o τP bP τB bB τC bC jP jC StP stp StC I ω = f then
            realP (ab tb₀).next (nxA (ansI (ab tb₀)) (LTH o.p LTP' LTB LTC'))
              (HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf)
                jP τP bP τB bB jC τC bC) I ω.2) T [] h *
            exI I (queried (ab tb₀) h) f e
          else 0))
    (z : Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m)) :
    ∑' a, (Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK) a *
        (if GdL o.e.g a then
          ((law4 jP jB jC o.p.B).bind fun t =>
            (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind fun π =>
            SfLA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
              (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) I ab T hpB hn ι a
              (lift4 (h4 o.p jP τP bP jB τB bB jC τC bC) id t)
              π t.2.2.2 τP bP τB bB τC bC StP lay stp StC tbP tb ν) z else 0) ≤
      idealExpXA o.e.g.m o.e.g.m
        (simG (PtbW o (m := m) Λ ν tbP tb) (LTH o.p LTP' LTB LTC') (TX o.e teP' teB teC'))
        (kapG (fun _ => muW o (m := m) (jB := jB) (jC' := jC') jP jC Λ ν)
          (fun _ ω => GdL o.e.g (ω.1.1, ω.2.1, u0))
          (fun I ω => HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf)
            jP τP bP τB bB jC τC bC) I ω.2)
          (fun _ ω => tbW o tbP tb ω.1)
          (fun I ω => PMF.pure (fW o τP bP τB bB τC bC jP jC StP stp StC I ω))
          (LTH o.p LTP' LTB LTC'))
        I ab T z := by
  rw [hL3_worldA o I ab hI hJ T hpB hw1 hnw hn ι τP bP τB bB τC bC jP jC StP lay stp StC tbP tb ν u0 z]
  refine glue_avgA I ab (fun _ => muW o (m := m) (jB := jB) (jC' := jC') jP jC Λ ν)
    (fun _ ω => GdL o.e.g (ω.1.1, ω.2.1, u0))
    (fun I ω => HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf)
      jP τP bP τB bB jC τC bC) I ω.2)
    (fun _ ω => tbW o tbP tb ω.1)
    (fun I ω => PMF.pure (fW o τP bP τB bB τC bC jP jC StP stp StC I ω))
    (LTH o.p LTP' LTB LTC') (PtbW o (m := m) Λ ν tbP tb) (TX o.e teP' teB teC') T
    (fun ω h => tailW o (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
      (ab (tbW o tbP tb ω.1)) hpB hn ι
      (ω.1.1, ω.2.1, u0) (Ot o jP τP bP τB bB jC τC bC ω.2.2.1) ω.2.2.2.1
      τP bP τB bB τC bC StP lay stp StC tbP tb ω.1.2 h)
    (fun tb₀ h => hU_worldA o I ab hI hval T hpB τP bP τB bB τC bC jP jC Λ ν tbP tb u0 hφ hnK tb₀ h)
    ?_ z
  intro tb₀ h z
  have e1 : ∀ ω, (muW o (m := m) (jB := jB) (jC' := jC') jP jC Λ ν) ω *
      (if GdL o.e.g (ω.1.1, ω.2.1, u0) ∧ tbW o tbP tb ω.1 = tb₀ then
        realP (ab tb₀).next (nxA (ansI (ab tb₀)) (LTH o.p LTP' LTB LTC'))
          (HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf)
            jP τP bP τB bB jC τC bC) I ω.2) T [] h *
        tailW o (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
          (ab (tbW o tbP tb ω.1)) hpB hn ι
          (ω.1.1, ω.2.1, u0) (Ot o jP τP bP τB bB jC τC bC ω.2.2.1) ω.2.2.2.1
          τP bP τB bB τC bC StP lay stp StC tbP tb ω.1.2 h z else 0) =
      (muW o (m := m) (jB := jB) (jC' := jC') jP jC Λ ν) ω *
      (if GdL o.e.g (ω.1.1, ω.2.1, u0) ∧ tbW o tbP tb ω.1 = tb₀ then
        realP (ab tb₀).next (nxA (ansI (ab tb₀)) (LTH o.p LTP' LTB LTC'))
          (HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf)
            jP τP bP τB bB jC τC bC) I ω.2) T [] h *
        tailW o (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
          (ab tb₀) hpB hn ι
          (ω.1.1, ω.2.1, u0) (Ot o jP τP bP τB bB jC τC bC ω.2.2.1) ω.2.2.2.1
          τP bP τB bB τC bC StP lay stp StC tbP tb ω.1.2 h z else 0) := by
    intro ω
    by_cases hg : GdL o.e.g (ω.1.1, ω.2.1, u0) ∧ tbW o tbP tb ω.1 = tb₀
    · rw [if_pos hg, if_pos hg, hg.2]
    · rw [if_neg hg, if_neg hg]
  refine le_of_eq_of_le (tsum_congr e1) ?_
  have hIt := hI tb₀
  have hX0 := hXA tb₀ h
  generalize ab tb₀ = a0 at hIt hX0 ⊢
  subst hIt
  exact hE_of1 a0 (muW o (m := m) (jB := jB) (jC' := jC') jP jC Λ ν)
    (fun ω => GdL o.e.g (ω.1.1, ω.2.1, u0))
    (fun ω => HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf)
      jP τP bP τB bB jC τC bC) a0.input ω.2)
    (fun ω => tbW o tbP tb ω.1)
    (fW o τP bP τB bB τC bC jP jC StP stp StC a0.input)
    (LTH o.p LTP' LTB LTC') T (TX o.e teP' teB teC') _
    (fun ω h => ExW o (κE₁ := κE₁) (θ₁ := θ₁) a0 hpB hn ι τP bP τB bB τC bC jP jC StP lay stp StC ω h)
    (fun ω h _ => tailW_postG o a0 hpB hn ι (ω.1.1, ω.2.1, u0) _ ω.2.2.2.1
      τP bP τB bB τC bC StP lay stp StC tbP tb ω.1.2 h)
    tb₀ h hX0 z
end outer
end CombXA.C6L3
end
section
set_option autoImplicit false
namespace CombXA.C6XK
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.JunkB CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost CombX.C6Mass CombX.C6Orun CombX.C6LkInst CombX.C6Lazy OblivRAMLib2.SecXCond CombX.SpecS CombX.C6Clip CombX.C6Data CombX.C6Ans CombX.C6Count
open OblivCircuit (Rec readRecs Circuit)
open OblivCircuit (uprob)
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6Lz
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6Lz CombX.C6W CombX.C6E
open CombX.C6Rw CombX.C6A1 CombX.C6Unif CombX.C6Glue CombX.C6GlueA CombX.C6Lz CombX.C6W CombX.C6E CombX.C6WE
open scoped ENNReal
open CombX.C6XW CombX.C6XA CombX.C6XB CombX.C6X CombX.C6L3 CombX.C6XH
open CombXA.C6Rw CombXA.C6W CombXA.C6L3 OblivHTXA
variable {w : ℕ}
theorem idealExpXA_kapG {n m₁ m₂ : ℕ} {Ω X : Type} (Sim : ℕ → PMF (List Trace))
    (μ : (Fin n → Elem w) → PMF Ω) (G G' : (Fin n → Elem w) → Ω → Prop)
    (H : (Fin n → Elem w) → Ω → Word w → X) (tb : (Fin n → Elem w) → Ω → Trace)
    (F : (Fin n → Elem w) → Ω → PMF ((Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))))
    (LT : X → Trace) (I : Fin n → Elem w) (ab : Trace → OblivHT.Adversary w n) (T : ℕ)
    (hG : ∀ ω, G' I ω ↔ G I ω) :
    idealExpXA m₁ m₂ Sim (CombX.C6Glue.kapG μ G H tb F LT) I ab T =
      idealExpXA m₁ m₂ Sim (CombX.C6Glue.kapG μ G' H tb F LT) I ab T := by
  have e : G' I = G I := funext fun ω => propext (hG ω)
  unfold idealExpXA CombX.C6Glue.kapG
  rw [e]
section outer2
variable (o : OG w)
  {L m : ℕ} {jP' jB jC' : ℕ} {Z₁ : Type}
  {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teP' teB teC' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {LTB : SmallX.Bins jB → Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  {κE₁ : (Fin L → Bool) → PMF Z₁} {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
open Classical in
theorem hL3KA (I : Fin o.e.g.q.n → Elem w) (ab : Trace → OblivHT.Adversary w o.e.g.q.n)
    (hI : ∀ t, (ab t).input = I) (hJ : DistinctKeys I)
    (hval : ∀ t h k, (ab t).next h = some k → some k ∉ queried (ab t) h) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] [iBp : NeZero o.p.B]
    (hpB : o.p.B = o.e.g.q.B) (hw1 : 1 ≤ w)
    (hnw : o.e.g.q.n < 2 ^ w) (hn : o.e.g.q.n ≤ o.e.NT) (hnK : o.e.g.q.nK ≤ o.e.g.q.n)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (τP bP τB bB τC bC jP jC : ℕ) {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (tbP tb : Trace) (ν : PMF Trace) (u0 : Fin o.e.g.q.n → Fin K)
    (hφ : (law4 (w := w) jP jB jC o.p.B).map
        (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC) =
      PMF.uniformOfFintype _)
    (hOt : ∀ t, h4 o.p jP τP bP jB τB bB jC τC bC (Ot o jP τP bP τB bB jC τC bC t) = t)
    (hloc : ∀ (κ : Equiv.Perm (Word w)) t d, κ.symm d = d →
      (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).1 d =
          (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC t).1 d ∧
      (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).2.1 d =
          (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC t).2.1 d ∧
      (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).2.2.1 d =
          (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC t).2.2.1 d ∧
      (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC (t.1 ∘ ⇑κ.symm, t.2.1 ∘ ⇑κ.symm, t.2.2.1 ∘ ⇑κ.symm, t.2.2.2 ∘ ⇑κ.symm)).2.2.2 d =
          (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC t).2.2.2 d)
    (hE3 : ∀ (t : Trace) (h : LHist w)
        (f : (Fin o.e.g.m → Option (Fin o.e.g.q.n)) × (Fin o.e.g.m → Option (Fin o.e.g.q.n)))
        (ω : OmW o (jB := jB) (jC' := jC') (m := m) jP jC Λ),
      GdL o.e.g (ω.1.1, ω.2.1, u0) →
      fW o τP bP τB bB τC bC jP jC StP stp StC I ω = f →
      realP (ab t).next (nxA (ansI (ab t)) (LTH o.p LTP' LTB LTC'))
          (HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf) jP τP bP τB bB jC τC bC) I ω.2) T [] h ≠ 0 →
      ∃ τ : (Fin o.e.g.q.B → Z₁) → Equiv.Perm (Fin o.e.g.q.n),
        ∀ z ∈ (nuR o (κE₁ := κE₁) hpB (LBW o τP bP τB bB τC bC jP jC I lay ω)
            (stW o (ab t) hpB τP bP τB bB τC bC jP jC StP stp StC ω h)).support,
          RDin o (θ₁ := θ₁) hpB hn ι (LBW o τP bP τB bB τC bC jP jC I lay ω)
              (stW o (ab t) hpB τP bP τB bB τC bC jP jC StP stp StC ω h) z =
            maskX I (queried (ab t) h) f ∘ ⇑(τ z))
    (z : Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m)) :
    ∑' a, (Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK) a *
        (if GdL o.e.g a then
          ((law4 jP jB jC o.p.B).bind fun t =>
            (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind fun π =>
            SfLA o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
              (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) I ab T hpB hn ι a
              (lift4 (h4 o.p jP τP bP jB τB bB jC τC bC) id t)
              π t.2.2.2 τP bP τB bB τC bC StP lay stp StC tbP tb ν) z else 0) ≤
      idealExpXA o.e.g.m o.e.g.m
        (simG (PtbW o (m := m) Λ ν tbP tb) (LTH o.p LTP' LTB LTC') (TX o.e teP' teB teC'))
        (kapG (fun _ => muW o (m := m) (jB := jB) (jC' := jC') jP jC Λ ν)
          (fun I ω => GdL o.e.g (ω.1.1, ω.2.1, u0) ∧ DistinctKeys I)
          (fun I ω => HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := HPf) (HBf := HBf) (HCf := HCf)
            jP τP bP τB bB jC τC bC) I ω.2)
          (fun _ ω => tbW o tbP tb ω.1)
          (fun I ω => PMF.pure (fW o τP bP τB bB τC bC jP jC StP stp StC I ω))
          (LTH o.p LTP' LTB LTC'))
        I ab T z := by
  refine le_of_le_of_eq (hL3_ofA o I ab hI hJ hval T hpB hw1 hnw hn hnK ι τP bP τB bB τC bC jP jC StP
    lay stp StC tbP tb ν u0 hφ (fun tb₀ => ?_) z) ?_
  · have hIt := hI tb₀
    have h3 := hE3 tb₀
    generalize ab tb₀ = a0 at hIt h3 ⊢
    subst hIt
    exact hX_of o a0 hJ T hpB hw1 hnw hn ι τP bP τB bB τC bC jP jC StP lay stp StC
      tbP tb ν u0 hOt hloc h3 tb₀
  · refine congrFun (congrArg DFunLike.coe (idealExpXA_kapG _ _ _ _ _ _ _ _ I ab T ?_)) z
    intro ω; exact and_iff_left hJ
end outer2
end CombXA.C6XK
end
section
set_option autoImplicit false
namespace CombXA.C7L
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.C6W CombX.C6Rw CombX.C6Orun CombX.OutM OblivRAMLib2.Retag CombX.C6L3 CombX.C6XB CombX.C6XK CombX.C6XE7 CombX.C7H CombX.ExtSrc CombX.C6Glue CombX.C6Lz CombX.C6E CombX.C6LkInst CombX.RealCloseQ CombX.Outer140 CombX.C6WE CombX.C6Clip CombX.C6Unif CombX.ExtTail CombX.BadG CombX.SpecS CombX.RouteAll
open CombXA.C6Rw CombXA.C6W CombXA.C6L3 CombXA.C6XK OblivHTXA
variable {w : ℕ}
section outer
variable (o : OG w) {L m jB : ℕ} {Z₁ : Type} (jP jC : ℕ)
  {teP' teB teC' : Trace} {LTP' : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {LTB : SmallX.Bins jB → Trace} {LTC' : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
  {κE₁ : (Fin L → Bool) → PMF Z₁} {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
open Classical in
theorem hL3HA (I : Fin o.e.g.q.n → Elem w) (ab : Trace → OblivHT.Adversary w o.e.g.q.n)
    (hI : ∀ t, (ab t).input = I) (hJ : DistinctKeys I)
    (hval : ∀ t h k, (ab t).next h = some k → some k ∉ queried (ab t) h) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] [iBp : NeZero o.p.B]
    (hpB : o.p.B = o.e.g.q.B) (hw1 : 1 ≤ w)
    (hnw : o.e.g.q.n < 2 ^ w) (hNT : o.e.NT < 2 ^ w) (hn : o.e.g.q.n ≤ o.e.NT)
    (hnK : o.e.g.q.nK ≤ o.e.g.q.n)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (hι : Function.Bijective ι)
    (τP bP τB bB τC bC : ℕ) {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (hlay : ∀ hv l, SmallX.LayOK hv (lay hv l) (stp hv l)) (hθ : CombX.ThetaOK2 κE₁ θ₁)
    (hsurj : ∀ x, ∃ O, h4 o.p jP τP bP jB τB bB jC τC bC O = x)
    (tbP tb : Trace) (ν : PMF Trace) (u0 : Fin o.e.g.q.n → Fin K)
    (z : Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m)) :
    ∑' a, (Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK) a *
        (if GdL o.e.g a then
          ((law4 jP jB jC o.p.B).bind fun t =>
            (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind fun π =>
            SfLA o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB) (HCf := hshT jC τC bC)
              (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
              (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) I ab T hpB hn ι a
              (lift4 (h4 o.p jP τP bP jB τB bB jC τC bC) id t)
              π t.2.2.2 τP bP τB bB τC bC StP lay stp StC tbP tb ν) z else 0) ≤
      idealExpXA o.e.g.m o.e.g.m
        (simG (PtbW o (m := m) Λ ν tbP tb) (LTH o.p LTP' LTB LTC') (TX o.e teP' teB teC'))
        (kapG (fun _ => muW o (m := m) (jB := jB) (jC' := jC) jP jC Λ ν)
          (fun I ω => GdL o.e.g (ω.1.1, ω.2.1, u0) ∧ DistinctKeys I)
          (fun I ω => HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB)
            (HCf := hshT jC τC bC) jP τP bP τB bB jC τC bC) I ω.2)
          (fun _ ω => tbW o tbP tb ω.1)
          (fun I ω => PMF.pure (fW o τP bP τB bB τC bC jP jC StP stp StC I ω))
          (LTH o.p LTP' LTB LTC'))
        I ab T z := by
  have hOt := hOt_of o jP τP bP τB bB jC τC bC hsurj
  refine hL3KA o I ab hI hJ hval T hpB hw1 hnw hn hnK ι τP bP τB bB τC bC jP jC StP lay stp StC tbP tb
    ν u0 (hφ_hsh o jP τP bP τB bB jC τC bC hOt) hOt (hloc_hsh o jP τP bP τB bB jC τC bC hOt)
    (fun t h f ω hG hf _ => ?_) z
  have hIt := hI t
  generalize ab t = a0 at hIt ⊢
  subst hIt
  exact hE3_of o a0 hJ hpB hw1 hnw hNT hn ι hι τP bP τB bB τC bC jP jC StP lay stp
    StC hlay hθ u0 h f ω hG hf
open Classical in
theorem hsubHA (I : Fin o.e.g.q.n → Elem w) (ab : Trace → OblivHT.Adversary w o.e.g.q.n)
    (hI : ∀ t, (ab t).input = I) (hJ : DistinctKeys I)
    (hval : ∀ t h k, (ab t).next h = some k → some k ∉ queried (ab t) h) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] [iBp : NeZero o.p.B]
    (hBK : K * o.e.g.q.B = 2 ^ w) (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (hNT : o.e.NT < 2 ^ w) (hnK : o.e.g.q.nK ≤ o.e.g.q.n)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (hι : Function.Bijective ι)
    (hpd : o.p.dom = o.e.g.q.dom) (hpt : o.p.tau = o.e.g.q.tau) (hw : 16 ≤ w)
    (hnw : o.e.g.q.n < 2 ^ w) (hdom : CombX.Look.wd w o.e.g.q.dom ≠ CombX.Look.wd w o.e.g.q.domD)
    {τP bP τB bB τC bC : ℕ}
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w)
    (hPB : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τB bB)
    (hPC : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τC bC)
    (hBC : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hPU : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hBU : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hCU : ∀ x, x ∈ tagS (w := w) τC bC → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hqP : ∀ q, CombX.Outer140.qR o.e.g.q.qA I q ∉ tagS τP bP)
    (hqB : ∀ q, CombX.Outer140.qR o.e.g.q.qA I q ∉ tagS τB bB)
    (hqC : ∀ q, CombX.Outer140.qR o.e.g.q.qA I q ∉ tagS τC bC)
    {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
    (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
      Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
    (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
    (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
    (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
    (hlay : ∀ hv l, SmallX.LayOK hv (lay hv l) (stp hv l)) (hθ : CombX.ThetaOK2 κE₁ θ₁)
    (tbP tb : Trace) (ν : PMF Trace) :
    ∀ z, ∑' a, (Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK) a *
        (if GdL o.e.g a then
          (((PMF.uniformOfFintype (Oracle w)).bind fun O =>
            (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind fun π =>
              CombX.C6Mass.Sfull o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) I a.2.1
              (clipF o.e.g.m StP) lay stp (clipF o.e.g.m StC) tbP tb ν
              (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
              (HC := fun O => O ∘ tagF τC bC)
              (PsiRA o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB) (HCf := hshT jC τC bC)
                (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
                (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
                (OrunI o I hBK a O π) ab T (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι)
              (OrunI o I hBK a O π) π) z) else 0) ≤
        idealExpXA o.e.g.m o.e.g.m
          (simG (PtbW o (m := m) Λ ν tbP tb) (LTH o.p LTP' LTB LTC') (TX o.e teP' teB teC'))
          (kapG (fun _ => muW o (m := m) (jB := jB) (jC' := jC) jP jC Λ ν)
            (fun I ω => GdL o.e.g (ω.1.1, ω.2.1, (fun _ => 0 : Fin o.e.g.q.n → Fin K)) ∧
              DistinctKeys I)
            (fun I ω => HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB)
              (HCf := hshT jC τC bC) jP τP bP τB bB jC τC bC) I ω.2)
            (fun _ ω => tbW o tbP tb ω.1)
            (fun I ω => PMF.pure (fW o τP bP τB bB τC bC jP jC StP stp StC I ω))
            (LTH o.p LTP' LTB LTC'))
          I ab T z := by
  have hw1 : 1 ≤ w := by omega
  have hsurj := h4_surj hw1 o.p (hBKp o.e.g o.p hpB hBK) hjP hbP hjB hbB hjC hbC hPB hPC hBC hPU hBU
    hCU (τP := τP) (τB := τB) (τC := τC)
  exact hsub_of_L3A o I ab hI hJ hval T hBK hpB hn ι hpd hpt hw hnw hdom hjP hbP hjB hbB hjC hbC hPB hPC
    hBC hPU hBU hCU hqP hqB hqC (hPf_H3 o jP τP bP τB bB jC τC bC) (hBf_H3 o jP τP bP τB bB jC τC bC)
    (hCf_H3 o jP τP bP τB bB jC τC bC) StP lay stp (CombX.C7L.hstp_of lay stp hlay) StC tbP tb ν _ _
    (fun z => hL3HA o jP jC I ab hI hJ hval T hpB hw1 hnw hNT hn hnK ι hι τP bP τB bB τC bC StP lay stp
      StC hlay hθ hsurj tbP tb ν (fun _ => 0) z)
end outer
end CombXA.C7L
end
section
set_option autoImplicit false
namespace CombXA.C7RA
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.JunkB CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
open CombX.SpecS CombX.C6Clip CombX.C6Rw CombX.C6W CombX.C6Orun CombX.C6L3 CombX.C6Glue CombX.C6Lz CombX.C6E CombX.C6LkInst CombX.C6WE CombX.C6XK CombX.C7H CombX.C7L
open CombXA.C6ClipA CombXA.C7L OblivHTXA CombX
variable {w : ℕ}
section outer
variable (o : OG w) (hk : OGOK o) (hg : BGOK o.e.g)
  {τP bP τB bB τC bC : ℕ}
  {jP mP sP : ℕ}
  {RepP : Oracle w → (Fin (o.e.g.q.n - o.e.g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
    Finset (Fin (o.e.g.q.n - o.e.g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec o.e.g.MP (fun O => O ∘ tagF τP bP) o.e.g.fuP jP mP sP RepP StP tbP
    teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin o.e.g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin o.e.g.q.μ)) → (Fin o.e.g.q.μ → Elem w) → Regs w 960 →
    Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec o.e.g.MB (fun O => O ∘ tagF τB bB) o.e.g.fuBn jB m s L Λ act lay stp ν Z
    κE θ' Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo o.e.g m cOff) {pB cB : ℕ} (hE : EGeo o.e.g pB cB) (he : EGOK o.e)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (o.e.g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec o.e.g.MC (fun O => O ∘ tagF τC bC) o.e.g.fuC jC mC sC RepC StC tb
    teC LTC)
  {fP fB m₁B fC : ℕ}
  {teP' : Trace} {LTP' : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {Λ₁ : Type} [iF₁ : Fintype Λ₁] [iN₁ : Nonempty Λ₁] {act₁ : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ₁}
  {lay₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin m₁B → Option (Fin o.e.g.q.μ)}
  {ν₁ : PMF Trace} {Z₁ : Type} {κE₁ : (Fin L → Bool) → PMF Z₁}
  {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
  {GoodB : Oracle w → (Fin o.e.g.q.μ → Elem w) → Prop} {teB : Trace} {LTB : SmallX.Bins jB → Trace}
  {teC' : Trace} {LTC' : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
  (SPl : LkX o.p.MP fP jP (hshT jP τP bP) RepP teP' LTP')
  (SBl : CombX.SpecB2 o.p.MB fB jB m₁B L (hshT jB τB bB) Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCl : LkX o.p.MC fC jC (hshT jC τC bC) RepC teC' LTC')
  (SPe : LkX o.e.g.MP o.e.fuPe jP (hshT jP τP bP) RepP teP' LTP')
  (SBe : CombX.SpecB2 o.e.g.MB o.e.fuBe jB m₁B L (hshT jB τB bB) Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCe : LkX o.e.g.MC o.e.fuCe jC (hshT jC τC bC) RepC teC' LTC')
open Classical in
include hk hg SP S hstp hCG hE he SC SPl SBl SCl SPe SBe SCe in
theorem real_idealHA [iBp : NeZero o.p.B] (fuel : ℕ) (hfuel : fuel = 1 + F100 o.e.g)
    (I : Fin o.e.g.q.n → Elem w) (hJ : DistinctKeys I)
    (ab : Trace → OblivHT.Adversary w o.e.g.q.n) (hI : ∀ t, (ab t).input = I) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] (hBK : K * o.e.g.q.B = 2 ^ w)
    (hdom : CombX.Look.wd w o.e.g.q.dom ≠ CombX.Look.wd w o.e.g.q.domD)
    (hdD : wd w o.p.dom ≠ wd w o.e.g.q.domD)
    (hsub0 : ∀ r c, PO o r = some c → ∀ ri x nx, c.M.step ri = .query x nx →
      x 1 ≠ wd w o.e.g.q.domD)
    (hμ : o.e.g.q.μ < 2 ^ w)
    (hP0 : ∀ O X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ O ℓ X r m, Rep O ℓ X r m → Rep O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ O X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hpbP : o.p.bP = o.e.g.q.ovA) (hpSP : o.p.SpP = o.e.g.SpP) (hpbB : o.p.bB = o.e.g.q.binA)
    (hpSB : o.p.SpB = o.e.g.q.st) (hpB : o.p.B = o.e.g.q.B) (hpbC : o.p.bC = o.e.g.bC)
    (hpSC : o.p.SpC = o.e.g.SpC)
    (hlay : o.p.bB + o.p.B * o.p.SpB ≤ o.p.bP ∧ o.p.bP + o.p.SpP ≤ o.p.bC)
    (haP : ∀ a, ∀ e ∈ LTP' a, e.2 < o.p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < o.p.SpB) (haC : ∀ c, ∀ e ∈ LTC' c, e.2 < o.p.SpC)
    (hbL : ∀ a b c, (LTP' a).length + (LTB b).length + (LTC' c).length ≤ o.p.Cl)
    (hX : o.e.g.bC + o.e.g.SpC ≤ o.e.XA + 3 * o.e.NT)
    (htP : ∀ a ∈ teP', a.2 < o.e.g.SpP) (htB : ∀ a ∈ teB, a.2 < o.e.g.q.st)
    (htC : ∀ a ∈ teC', a.2 < o.e.g.SpC)
    (hcn : teP'.length + o.e.g.q.B * teB.length + teC'.length + K330 o.e < o.e.g.C)
    (hsP : 3 * (o.e.g.q.n - o.e.g.q.nK) ≤ o.e.g.SpP)
    (hbP3 : 3 * o.e.g.q.n ≤ o.p.bB) (hl : Lay o.e (3 * o.e.g.q.n))
    (hfL : fL fP fB fC ≤ fuel) (hfE : 1 + F300 o.e ≤ fuel)
    (TB : ℕ) (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < o.e.g.q.st) ∧ tr.length ≤ TB)
    (htbP : ∀ e ∈ tbP, e.2 < o.e.g.SpP) (htb : ∀ e ∈ tb, e.2 < o.e.g.SpC)
    (hb : c1 o.e.g + 2 * (ccTC w o.e.g.q.n).cost + KRD o.e.g + tbP.length + o.e.g.q.B * TB +
      2 * (2 * o.e.g.NI) + tb.length + K200 o.e.g < o.e.g.C)
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hmP : 16 * (o.e.g.q.n - o.e.g.q.nK) ≤ 2 ^ jP)
    (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w) (hmB : 16 * o.e.g.q.μ ≤ 2 ^ jB)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w) (hmC : 16 * (o.e.g.q.B * m) ≤ 2 ^ jC)
    (hdisj : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hqP : ∀ p, qR o.e.g.q.qA I p ∉ tagS τP bP)
    (hqB : ∀ p, qR o.e.g.q.qA I p ∉ tagS τB bB)
    (hqC : ∀ p, qR o.e.g.q.qA I p ∉ tagS τC bC)
    (hmPe : mP = o.e.g.m) (hmCe : mC = o.e.g.m)
    (hpB' : pB = o.e.g.q.ovA + 3 * (o.e.g.q.n - o.e.g.q.nK))
    (hszP : 3 * (o.e.g.q.n - o.e.g.q.nK) + 3 * o.e.g.m ≤ o.e.g.SpP)
    (hcB : cB = o.e.g.bC + 3 * (o.e.g.q.B * m)) (hszC : 3 * (o.e.g.q.B * m) + 3 * o.e.g.m ≤ o.e.g.SpC)
    (hst : 3 * o.e.g.q.μ ≤ o.e.g.q.st) (ho : EOGeo o.e) (hn : o.e.g.q.n ≤ o.e.NT)
    (hs : ∀ a < 3 * o.e.g.q.n, o.e.srcO a = o.e.XA + a)
    (hSG : SrcGeo o.e (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.μ (o.e.g.q.B * m))
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (hA : EAGeo o.e (sRof o.e ι))
    (hι : Function.Injective ι)
    (hbij : Function.Bijective ι) (hNT : o.e.NT < 2 ^ w) (hnK : o.e.g.q.nK ≤ o.e.g.q.n)
    (hval : ∀ t h k, (ab t).next h = some k → some k ∉ queried (ab t) h)
    (hpd : o.p.dom = o.e.g.q.dom) (hpt : o.p.tau = o.e.g.q.tau) (hw : 16 ≤ w)
    (hnw : o.e.g.q.n < 2 ^ w)
    (hPB : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τB bB)
    (hPC : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τC bC)
    (hPU : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hBU : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hCU : ∀ x, x ∈ tagS (w := w) τC bC → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau) :
    Close (realExpXA o.e.g.m o.e.g.m (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel I ab T)
      (idealExpXA o.e.g.m o.e.g.m
        (simG (PtbW o (m := m) Λ ν tbP tb) (LTH o.p LTP' LTB LTC') (TX o.e teP' teB teC'))
        (kapG (fun _ => muW o (m := m) (jB := jB) (jC' := jC) jP jC Λ ν)
          (fun I ω => GdL o.e.g (ω.1.1, ω.2.1, (fun _ => 0 : Fin o.e.g.q.n → Fin K)) ∧
            DistinctKeys I)
          (fun I ω => HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB)
            (HCf := hshT jC τC bC) jP τP bP τB bB jC τC bC) I ω.2)
          (fun _ ω => tbW o tbP tb ω.1)
          (fun I ω => PMF.pure (fW o τP bP τB bB τC bC jP jC StP stp StC I ω))
          (LTH o.p LTP' LTB LTC'))
        I ab T)
      (del140 o.e.g sP s sC m + uprob (fun p : (Fin o.e.g.q.n → Fin o.e.g.q.B) ×
          (Fin o.e.g.q.nK → Fin o.e.g.q.B) => ¬ GLoad o.e.g.q.μ p.1 p.2) +
        (del140 o.e.g sP s sC m + del140 o.e.g sP s sC m)) :=
  real_idealCA o hk hg SP S hstp hCG hE he SC SPl SBl SCl SPe SBe SCe fuel
    hfuel I hJ ab T hBK hdom hdD hsub0 hμ hP0 hB0 hC0 hpbP hpSP hpbB hpSB hpB hpbC hpSC hlay haP haB
    haC hbL hX htP htB htC hcn hsP hbP3 hl hfL hfE TB hν htbP htb hb hjP hbP hmP hjB hbB hmB hjC hbC
    hmC hdisj hqP hqB hqC hmPe hmCe hpB' hszP hcB hszC hst ho hn hs hSG ι hA hι _ _
    (hsubHA o jP jC I ab hI hJ hval T hBK hpB hn hNT hnK ι hbij hpd hpt hw hnw hdom hjP hbP hjB hbB hjC
      hbC hPB hPC hdisj hPU hBU hCU hqP hqB hqC StP lay stp StC (fun hv l => S.valid hv l)
      SBe.theta tbP tb ν)
open Classical in
include hk hg SP S hstp hCG hE he SC SPl SBl SCl SPe SBe SCe in
theorem secureHA [iBp : NeZero o.p.B] (fuel : ℕ) (hfuel : fuel = 1 + F100 o.e.g)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] (hBK : K * o.e.g.q.B = 2 ^ w)
    (hdom : CombX.Look.wd w o.e.g.q.dom ≠ CombX.Look.wd w o.e.g.q.domD)
    (hdD : wd w o.p.dom ≠ wd w o.e.g.q.domD)
    (hsub0 : ∀ r c, PO o r = some c → ∀ ri x nx, c.M.step ri = .query x nx →
      x 1 ≠ wd w o.e.g.q.domD)
    (hμ : o.e.g.q.μ < 2 ^ w)
    (hP0 : ∀ O X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ O ℓ X r m, Rep O ℓ X r m → Rep O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ O X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hpbP : o.p.bP = o.e.g.q.ovA) (hpSP : o.p.SpP = o.e.g.SpP) (hpbB : o.p.bB = o.e.g.q.binA)
    (hpSB : o.p.SpB = o.e.g.q.st) (hpB : o.p.B = o.e.g.q.B) (hpbC : o.p.bC = o.e.g.bC)
    (hpSC : o.p.SpC = o.e.g.SpC)
    (hlay : o.p.bB + o.p.B * o.p.SpB ≤ o.p.bP ∧ o.p.bP + o.p.SpP ≤ o.p.bC)
    (haP : ∀ a, ∀ e ∈ LTP' a, e.2 < o.p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < o.p.SpB) (haC : ∀ c, ∀ e ∈ LTC' c, e.2 < o.p.SpC)
    (hbL : ∀ a b c, (LTP' a).length + (LTB b).length + (LTC' c).length ≤ o.p.Cl)
    (hX : o.e.g.bC + o.e.g.SpC ≤ o.e.XA + 3 * o.e.NT)
    (htP : ∀ a ∈ teP', a.2 < o.e.g.SpP) (htB : ∀ a ∈ teB, a.2 < o.e.g.q.st)
    (htC : ∀ a ∈ teC', a.2 < o.e.g.SpC)
    (hcn : teP'.length + o.e.g.q.B * teB.length + teC'.length + K330 o.e < o.e.g.C)
    (hsP : 3 * (o.e.g.q.n - o.e.g.q.nK) ≤ o.e.g.SpP)
    (hbP3 : 3 * o.e.g.q.n ≤ o.p.bB) (hl : Lay o.e (3 * o.e.g.q.n))
    (hfL : fL fP fB fC ≤ fuel) (hfE : 1 + F300 o.e ≤ fuel)
    (TB : ℕ) (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < o.e.g.q.st) ∧ tr.length ≤ TB)
    (htbP : ∀ e ∈ tbP, e.2 < o.e.g.SpP) (htb : ∀ e ∈ tb, e.2 < o.e.g.SpC)
    (hb : c1 o.e.g + 2 * (ccTC w o.e.g.q.n).cost + KRD o.e.g + tbP.length + o.e.g.q.B * TB +
      2 * (2 * o.e.g.NI) + tb.length + K200 o.e.g < o.e.g.C)
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hmP : 16 * (o.e.g.q.n - o.e.g.q.nK) ≤ 2 ^ jP)
    (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w) (hmB : 16 * o.e.g.q.μ ≤ 2 ^ jB)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w) (hmC : 16 * (o.e.g.q.B * m) ≤ 2 ^ jC)
    (hdisj : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hqP : ∀ (I : Fin o.e.g.q.n → Elem w) p, qR o.e.g.q.qA I p ∉ tagS τP bP)
    (hqB : ∀ (I : Fin o.e.g.q.n → Elem w) p, qR o.e.g.q.qA I p ∉ tagS τB bB)
    (hqC : ∀ (I : Fin o.e.g.q.n → Elem w) p, qR o.e.g.q.qA I p ∉ tagS τC bC)
    (hmPe : mP = o.e.g.m) (hmCe : mC = o.e.g.m)
    (hpB' : pB = o.e.g.q.ovA + 3 * (o.e.g.q.n - o.e.g.q.nK))
    (hszP : 3 * (o.e.g.q.n - o.e.g.q.nK) + 3 * o.e.g.m ≤ o.e.g.SpP)
    (hcB : cB = o.e.g.bC + 3 * (o.e.g.q.B * m)) (hszC : 3 * (o.e.g.q.B * m) + 3 * o.e.g.m ≤ o.e.g.SpC)
    (hst : 3 * o.e.g.q.μ ≤ o.e.g.q.st) (ho : EOGeo o.e) (hn : o.e.g.q.n ≤ o.e.NT)
    (hs : ∀ a < 3 * o.e.g.q.n, o.e.srcO a = o.e.XA + a)
    (hSG : SrcGeo o.e (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.μ (o.e.g.q.B * m))
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (hA : EAGeo o.e (sRof o.e ι))
    (hι : Function.Injective ι)
    (hbij : Function.Bijective ι) (hNT : o.e.NT < 2 ^ w) (hnK : o.e.g.q.nK ≤ o.e.g.q.n)
    (hpd : o.p.dom = o.e.g.q.dom) (hpt : o.p.tau = o.e.g.q.tau) (hw : 16 ≤ w)
    (hnw : o.e.g.q.n < 2 ^ w)
    (hPB : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τB bB)
    (hPC : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ tagS (w := w) τC bC)
    (hPU : ∀ x, x ∈ tagS (w := w) τP bP → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hBU : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (hCU : ∀ x, x ∈ tagS (w := w) τC bC → x ∉ CombX.C6Hash.udS (w := w) o.p.dom o.p.tau)
    (ε : ℝ) (herr : del140 o.e.g sP s sC m + uprob (fun p : (Fin o.e.g.q.n → Fin o.e.g.q.B) ×
          (Fin o.e.g.q.nK → Fin o.e.g.q.B) => ¬ GLoad o.e.g.q.μ p.1 p.2) +
        (del140 o.e.g sP s sC m + del140 o.e.g sP s sC m) ≤ ε) :
    HTSecureXA o.e.g.q.n o.e.g.m o.e.g.m (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel ε := by
  refine ⟨simG (PtbW o (m := m) Λ ν tbP tb) (LTH o.p LTP' LTB LTC') (TX o.e teP' teB teC'),
    kapG (fun _ => muW o (m := m) (jB := jB) (jC' := jC) jP jC Λ ν)
          (fun I ω => GdL o.e.g (ω.1.1, ω.2.1, (fun _ => 0 : Fin o.e.g.q.n → Fin K)) ∧
            DistinctKeys I)
          (fun I ω => HrS o.e.g o.p hpB ω.1.1 (phiW o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB)
            (HCf := hshT jC τC bC) jP τP bP τB bB jC τC bC) I ω.2)
          (fun _ ω => tbW o tbP tb ω.1)
          (fun I ω => PMF.pure (fW o τP bP τB bB τC bC jP jC StP stp StC I ω))
          (LTH o.p LTP' LTB LTC'), ?_, fun I ab T hI hv => ?_⟩
  · exact kapW_ok o (HPf := hshT jP τP bP) (HBf := hshT jB τB bB) (HCf := hshT jC τC bC)
      (LTP' := LTP') (LTB := LTB) (LTC' := LTC') hpB τP bP τB bB τC bC jP jC StP stp hstp StC tbP tb ν
      (fun _ => 0)
  · exact OblivRAMLib.close_mono (real_idealHA o hk hg SP S hstp hCG hE he SC SPl SBl SCl SPe SBe SCe
      fuel hfuel I (hI [] ▸ (hv []).1) ab hI T hBK hdom hdD hsub0 hμ hP0 hB0 hC0 hpbP hpSP hpbB hpSB hpB hpbC hpSC hlay
      haP haB haC hbL hX htP htB htC hcn hsP hbP3 hl hfL hfE TB hν htbP htb hb hjP hbP hmP hjB hbB
      hmB hjC hbC hmC hdisj (hqP I) (hqB I) (hqC I) hmPe hmCe hpB' hszP hcB
      hszC hst ho hn hs hSG ι hA hι hbij hNT hnK (fun t => (hv t).2) hpd hpt hw hnw hPB hPC hPU hBU hCU) herr
end outer
end CombXA.C7RA
end
section
set_option autoImplicit false
namespace CombXA.R2SecA
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.ExtG CombX.OutM CombX.Look CombX.RouteAll CombX.CombSIn CombX.CopyORP CombX.R2Iota CombX.Compact CombX.RDLoop CombX.Place CombX.LkJunk CombX.Ctl CombX.BadG OblivRAMLib2.Retag CombX.R2Tag CombX.R2Q CombX.Close140A CombX.Params CombX.Load
open OblivCircuit (uprob)
open CombX CombX.R2Inst OblivHTXA
variable {w : ℕ}
section sec
variable (d : Inp w)
  {jP sP : ℕ}
  {RepP : Oracle w → (Fin (d.n - d.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (d.n - d.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (d.n - d.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  {jB s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin d.μ) → Equiv.Perm Λ}
  {lay : (Fin d.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin d.μ)}
  {stp : (Fin d.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin d.mb → Option (Fin d.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin d.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin d.μ)) → (Fin d.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {teB : Trace} {LTB : OblivHTSpec.Bins jB → Trace}
  {jC sC : ℕ} {RepC : Oracle w → (Fin (d.B * d.mb) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (d.B * d.mb) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (d.B * d.mb))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
open Classical in
theorem secure_instA (hl : 64 ≤ d.l) (hln : d.l ^ 11 ≤ d.n)
    (hmb : d.mb = 2 * (d.l + 1) ∨ d.mb = 0)
    (hw : 16 ≤ w) (hnw : 32 * d.n ≤ 2 ^ w) (hW : 2 ^ 1200 ≤ 2 ^ w)
    (hC : d.C < 2 ^ w * 2 ^ w) (hCl : d.Cl < 2 ^ w * 2 ^ w) (hR : 18 * d.n + d.B ≤ d.C)
    (SP : OblivHTSpec.CuckooSpec d.MP (fun O => O ∘ tagF d.τ 2) d.fuP jP d.m d.l RepP StP tbP
      teP LTP)
    (S : OblivHTSpec.BinSpec d.MB (fun O => O ∘ tagF d.τ 4) d.fuB jB d.mb d.l L Λ act lay stp ν
      Z κE θ' Rep teB LTB)
    (SC0 : OblivHTSpec.CuckooSpec d.MC (fun O => O ∘ tagF d.τ 6) d.fuC0 jC d.m d.l RepC StC tb
      teC LTC)
    (hQP : NoQ1 d.MP) (hQB : NoQ1 d.MB) (hQC : NoQ1 d.MC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < d.SpP) (haB : ∀ b, ∀ e ∈ LTB b, e.2 < d.st)
    (haC : ∀ c, ∀ e ∈ LTC c, e.2 < d.SpC)
    (hbL : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ d.Cl)
    (htP : ∀ a ∈ teP, a.2 < d.SpP) (htB : ∀ a ∈ teB, a.2 < d.st) (htC : ∀ a ∈ teC, a.2 < d.SpC)
    (hcn : teP.length + d.B * teB.length + teC.length + K330 d.e < d.C)
    (TB : ℕ) (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < d.st) ∧ tr.length ≤ TB)
    (htbP : ∀ e ∈ tbP, e.2 < d.SpP) (htb : ∀ e ∈ tb, e.2 < d.SpC)
    (hb : c1 d.g + 2 * (ccTC w d.n).cost + KRD d.g + tbP.length + d.B * TB +
      2 * (2 * (3 * d.NC)) + tb.length + K200 d.g < d.C)
    (hjP : jP ≤ w) (hmP : 16 * (d.n - d.nK) ≤ 2 ^ jP)
    (hjB : jB ≤ w) (hmB : 16 * d.μ ≤ 2 ^ jB)
    (hjC : jC ≤ w) (hmC : 16 * (d.B * d.mb) ≤ 2 ^ jC) :
    HTSecureXA d.n d.m d.m (gM (PO d.o) dn (cmOf d.o) d.o.Sm (ctlO d.o)) (1 + F100 d.g)
      ((d.n : ℝ) ^ 2 * ((d.l : ℝ) ^ ((d.l : ℝ) / 2))⁻¹) := by
  have iB : NeZero d.o.e.g.q.B := ⟨d.B_pos.ne'⟩
  have iBp : NeZero d.o.p.B := ⟨d.B_pos.ne'⟩
  have iK : NeZero (2 ^ (w - (Nat.log 2 d.n - 9 * xx d.l))) := ⟨by positivity⟩
  have hn1 := n_pos d hl hln
  have hnT := n_le_NT d hl hln
  have hnlt := n_lt d hl hln hnw
  have hm := m_le_n d hl hln
  have hw1 : 2 ^ 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA0 : d.o.e.g.q.qA.dom = 0 := rfl
  have hA1 : d.o.e.g.q.qA.domD = 1 := rfl
  have hq0 : d.o.e.g.q.dom = 0 := rfl
  have hq1 : d.o.e.g.q.domD = 1 := rfl
  have hp0 : d.o.p.dom = 0 := rfl
  have SC := CombX.R2Fuel.cuckoo_fuel SC0 (show d.fuC0 ≤ d.fuC from Nat.le_add_right _ _)
  refine CombXA.C7RA.secureHA d.o (ogok d hl hln hmb hw hnw hC hCl hR) (bgok d hl hln hmb hnw hW hC)
    SP S (C7L.hstp_of lay stp (fun hv l => S.valid hv l)) d.cgeo d.egeo
    (egok d hl hln hmb hnw hW hC) SC
    (LkX.ofCuckoo SP) (BinSpec.toSpecB2 S) (LkX.ofCuckoo SC0)
    (LkX.ofCuckoo SP) (BinSpec.toSpecB2 S) (LkX.ofCuckoo SC0)
    (1 + F100 d.g) rfl (hBK_inst d (by omega) hln hnlt)
    (wd_ne hw (by norm_num [hA0, hA1, hq0, hq1, hp0]) (by norm_num [hA0, hA1, hq0, hq1, hp0]) (by norm_num [hA0, hA1, hq0, hq1, hp0]))
    (wd_ne hw (by norm_num [hA0, hA1, hq0, hq1, hp0]) (by norm_num [hA0, hA1, hq0, hq1, hp0]) (by norm_num [hA0, hA1, hq0, hq1, hp0]))
    (hsub0_of d.o rfl hQP hQB hQC hQP hQB hQC)
    (by have := μ_le d hl hln; show d.μ < 2 ^ w; omega)
    SP.regs S.regs SC.regs rfl rfl rfl rfl rfl rfl rfl d.hlay haP haB haC hbL
    (Nat.le_add_right _ _) htP htB htC hcn
    (d.srcgeo.hP) (d.lay.hbin) d.lay (hfL_inst d) (hfE_inst d) TB hν htbP htb hb
    hjP (by omega) hmP hjB (by omega) hmB hjC (by omega) hmC
    (tag_disj hw d.τ d.τ 4 6 (by omega) (by omega) (by omega))
    (fun I p => qR_tag hw _ I p d.τ 2 (Or.inl (by norm_num [hA0, hA1, hq0, hq1, hp0])) (Or.inl (by norm_num [hA0, hA1, hq0, hq1, hp0])) (by norm_num [hA0, hA1, hq0, hq1, hp0])
      (by norm_num [hA0, hA1, hq0, hq1, hp0]) (by norm_num [hA0, hA1, hq0, hq1, hp0]))
    (fun I p => qR_tag hw _ I p d.τ 4 (Or.inl (by norm_num [hA0, hA1, hq0, hq1, hp0])) (Or.inl (by norm_num [hA0, hA1, hq0, hq1, hp0])) (by norm_num [hA0, hA1, hq0, hq1, hp0])
      (by norm_num [hA0, hA1, hq0, hq1, hp0]) (by norm_num [hA0, hA1, hq0, hq1, hp0]))
    (fun I p => qR_tag hw _ I p d.τ 6 (Or.inl (by norm_num [hA0, hA1, hq0, hq1, hp0])) (Or.inl (by norm_num [hA0, hA1, hq0, hq1, hp0])) (by norm_num [hA0, hA1, hq0, hq1, hp0])
      (by norm_num [hA0, hA1, hq0, hq1, hp0]) (by norm_num [hA0, hA1, hq0, hq1, hp0]))
    rfl rfl rfl
    (by show 3 * (d.n - d.nK) + 3 * d.m ≤ d.SpP; unfold Inp.SpP; omega)
    rfl
    (by show 3 * (d.B * d.mb) + 3 * d.m ≤ d.SpC; unfold Inp.SpC Inp.NC; omega)
    (by show 3 * d.μ ≤ d.st; unfold Inp.st; omega)
    (d.eogeo hnT) hnT (fun _ _ => rfl) d.srcgeo d.ι d.eageo d.ι_bij.1 d.ι_bij
    (by have := NT_le d hl hln hmb; show d.NT < 2 ^ w; omega)
    (by show d.nK ≤ d.n; unfold Inp.nK Params.nK; omega)
    rfl rfl hw hnlt
    (tag_disj hw d.τ d.τ 2 4 (by omega) (by omega) (by omega))
    (tag_disj hw d.τ d.τ 2 6 (by omega) (by omega) (by omega))
    (tag_udS hw d.τ 2 0 d.τ (Or.inl (by norm_num [hA0, hA1, hq0, hq1, hp0])) (by norm_num [hA0, hA1, hq0, hq1, hp0]) (by norm_num [hA0, hA1, hq0, hq1, hp0]))
    (tag_udS hw d.τ 4 0 d.τ (Or.inl (by norm_num [hA0, hA1, hq0, hq1, hp0])) (by norm_num [hA0, hA1, hq0, hq1, hp0]) (by norm_num [hA0, hA1, hq0, hq1, hp0]))
    (tag_udS hw d.τ 6 0 d.τ (Or.inl (by norm_num [hA0, hA1, hq0, hq1, hp0])) (by norm_num [hA0, hA1, hq0, hq1, hp0]) (by norm_num [hA0, hA1, hq0, hq1, hp0]))
    _ ?_
  have hG := gload_R2 (n := d.n) (l := d.l) hl hln
  exact C6Clip.budget_R2C d.g hl hln d.nK_eq rfl rfl d.mb hmb _ hG
end sec
end CombXA.R2SecA
end

-- ===== solution =====
open OblivRAM OblivHT OblivHT2
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.ExtG CombX.OutM CombX.Look
  CombX.RouteAll CombX.CombSIn CombX.CopyORP CombX.Compact CombX.RDLoop CombX.Place CombX.LkJunk
  CombX.Ctl CombX.BadG OblivRAMLib2.Retag CombX.R2Q CombX.Close140A CombX.Params CombX.Load
open OblivCircuit (uprob)
open CombX CombX.R2Inst OblivHTXA
open CombXA

variable {w : ℕ}
variable (d : Inp w)
  {jP sP : ℕ}
  {RepP : Oracle w → (Fin (d.n - d.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (d.n - d.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (d.n - d.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  {jB s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin d.μ) → Equiv.Perm Λ}
  {lay : (Fin d.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin d.μ)}
  {stp : (Fin d.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin d.mb → Option (Fin d.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin d.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin d.μ)) → (Fin d.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {teB : Trace} {LTB : OblivHTSpec.Bins jB → Trace}
  {jC sC : ℕ} {RepC : Oracle w → (Fin (d.B * d.mb) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (d.B * d.mb) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (d.B * d.mb))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}

open Classical in
theorem solution (hl : 64 ≤ d.l) (hln : d.l ^ 11 ≤ d.n)
    (hmb : d.mb = 2 * (d.l + 1) ∨ d.mb = 0)
    (hw : 16 ≤ w) (hnw : 32 * d.n ≤ 2 ^ w) (hW : 2 ^ 1200 ≤ 2 ^ w)
    (hC : d.C < 2 ^ w * 2 ^ w) (hCl : d.Cl < 2 ^ w * 2 ^ w) (hR : 18 * d.n + d.B ≤ d.C)
    (SP : OblivHTSpec.CuckooSpec d.MP (fun O => O ∘ tagF d.τ 2) d.fuP jP d.m d.l RepP StP tbP
      teP LTP)
    (S : OblivHTSpec.BinSpec d.MB (fun O => O ∘ tagF d.τ 4) d.fuB jB d.mb d.l L Λ act lay stp ν
      Z κE θ' Rep teB LTB)
    (SC0 : OblivHTSpec.CuckooSpec d.MC (fun O => O ∘ tagF d.τ 6) d.fuC0 jC d.m d.l RepC StC tb
      teC LTC)
    (hQP : NoQ1 d.MP) (hQB : NoQ1 d.MB) (hQC : NoQ1 d.MC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < d.SpP) (haB : ∀ b, ∀ e ∈ LTB b, e.2 < d.st)
    (haC : ∀ c, ∀ e ∈ LTC c, e.2 < d.SpC)
    (hbL : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ d.Cl)
    (htP : ∀ a ∈ teP, a.2 < d.SpP) (htB : ∀ a ∈ teB, a.2 < d.st) (htC : ∀ a ∈ teC, a.2 < d.SpC)
    (hcn : teP.length + d.B * teB.length + teC.length + K330 d.e < d.C)
    (TB : ℕ) (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < d.st) ∧ tr.length ≤ TB)
    (htbP : ∀ e ∈ tbP, e.2 < d.SpP) (htb : ∀ e ∈ tb, e.2 < d.SpC)
    (hb : c1 d.g + 2 * (ccTC w d.n).cost + KRD d.g + tbP.length + d.B * TB +
      2 * (2 * (3 * d.NC)) + tb.length + K200 d.g < d.C)
    (hjP : jP ≤ w) (hmP : 16 * (d.n - d.nK) ≤ 2 ^ jP)
    (hjB : jB ≤ w) (hmB : 16 * d.μ ≤ 2 ^ jB)
    (hjC : jC ≤ w) (hmC : 16 * (d.B * d.mb) ≤ 2 ^ jC) :
    HTSecureXA d.n d.m d.m (gM (PO d.o) dn (cmOf d.o) d.o.Sm (ctlO d.o)) (1 + F100 d.g)
      ((d.n : ℝ) ^ 2 * ((d.l : ℝ) ^ ((d.l : ℝ) / 2))⁻¹) :=
  @CombXA.R2SecA.secure_instA w d jP RepP StP tbP teP LTP jB L Λ iF iN act lay stp ν Z κE θ' Rep teB LTB jC RepC StC tb teC LTC hl hln hmb hw hnw hW hC hCl hR SP S SC0 hQP hQB hQC haP haB haC hbL htP htB htC hcn TB hν htbP htb hb hjP hmP hjB hmB hjC hmC
