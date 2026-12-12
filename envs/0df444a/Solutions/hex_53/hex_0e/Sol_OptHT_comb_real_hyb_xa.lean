-- Prove2me | solution 1 for OptHT.comb_real_hyb_xa
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-11T23:03:43.010474+00:00
-- url     : https://prove2.me/submissions/bd12af9a-18aa-4f8b-a226-b8ea51dd4806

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
set_option autoImplicit false
set_option autoImplicit false
section
set_option autoImplicit false
namespace CombX.Wrap
open OblivRAM OblivHT OblivHT2
variable {w K K' : ℕ}
variable (hK : K ≤ K')
theorem rd_ext (r' : Regs w K') (r : Regs w K) : rd hK (ext r' r) = r := by
  funext i; simp [rd, ext, i.isLt]
theorem ext_ext (r' : Regs w K') (r1 r2 : Regs w K) : ext (ext r' r1) r2 = ext r' r2 := by
  funext i; simp only [ext]; split_ifs <;> rfl
theorem ext_rd (r' : Regs w K') : ext r' (rd hK r') = r' := by
  funext i; simp only [ext, rd]; split_ifs <;> rfl
theorem ext_lo (r' : Regs w K') (r : Regs w K) (i : Fin (K' + 3)) (hi : (i : ℕ) < 3) :
    ext r' r i = r ⟨i, by omega⟩ := by
  simp only [ext]; rw [dif_pos (by omega)]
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
theorem close_trans {α : Type*} {p q r : PMF α} {ε δ : ℝ} (h1 : Close p q ε) (h2 : Close q r δ) :
    Close p r (ε + δ) := by
  intro E
  calc _ = |((p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal)
            + ((q.toOuterMeasure E).toReal - (r.toOuterMeasure E).toReal)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (h1 E) (h2 E)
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
theorem run_succ_skip (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {hk : 0 < 1} {nx : Fin 1 → Regs w K} (h : M.step r = .sample 1 hk nx) :
    M.run O (f + 1) r m = M.run O f (nx 0) m := by
  rw [run_succ_sample M O f r m h]
  have : PMF.uniformOfFintype (Fin 1) = PMF.pure 0 := by
    ext i; fin_cases i; simp
  rw [this, PMF.pure_bind]
theorem halt_of_mem_support (M : Machine w K) (O : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (m : Mem w) (r' : Regs w K) (m' : Mem w) (t : Trace),
      some (r', m', t) ∈ (M.run O f r m).support → M.step r' = .halt := by
  intro f
  induction f with
  | zero => intro r m r' m' t h; simp [Machine.run] at h
  | succ f ih =>
    intro r m r' m' t h
    unfold Machine.run at h
    split at h
    · next hs => simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact hs
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      cases x with
      | none => simp at hx'
      | some x =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        rw [← hx'.1]; exact ih _ _ x.1 x.2.1 x.2.2 hx
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      cases x with
      | none => simp at hx'
      | some x =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        rw [← hx'.1]; exact ih _ _ x.1 x.2.1 x.2.2 hx
    · simp only [PMF.mem_support_bind_iff] at h
      obtain ⟨i, -, hi⟩ := h
      exact ih _ _ _ _ _ hi
    · exact ih _ _ _ _ _ h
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
namespace OblivRAMLib
open OblivRAM
variable {w K : ℕ}
namespace Machine
def appendOut (t1 : Trace) : Option (Regs w K × Mem w × Trace) → Option (Regs w K × Mem w × Trace) :=
  Option.map fun x => (x.1, x.2.1, t1 ++ x.2.2)
variable (M1 M2 : Machine w K) (pc : Fin (K + 3)) (c1 c2 : Word w) (O : Oracle w)
end Machine
end OblivRAMLib
end
section
namespace OblivRAMLib
open OblivRAM
variable {w K : ℕ}
namespace DetExec
variable {M : Machine w K} {O : Oracle w}
theorem iter (s : ℕ → Regs w K) (mm : ℕ → Mem w) (τ : ℕ → Trace) (c : ℕ) :
    ∀ n, (∀ j < n, DetExec M O (s j) (mm j) (s (j + 1)) (mm (j + 1)) (τ j) c) →
      DetExec M O (s 0) (mm 0) (s n) (mm n) ((List.range n).flatMap τ) (n * c) := by
  intro n
  induction n with
  | zero => intro _; simpa using DetExec.refl (M := M) (O := O) (s 0) (mm 0)
  | succ n ih =>
    intro h
    have := (ih fun j hj => h j (by omega)).trans (h n (by omega))
    refine this.cast ?_ ?_
    · simp [List.range_succ, List.flatMap_append]
    · ring
end DetExec
end OblivRAMLib
end
section
set_option autoImplicit false
namespace CombX.Call
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap
variable {w : ℕ}
theorem cnt_lt (r : Regs w 990) : cnt r < 2 ^ w * 2 ^ w := by
  unfold cnt
  have h1 := (r iHi).isLt
  have h2 := (r iLo).isLt
  calc (r iHi).val * 2 ^ w + (r iLo).val < (r iHi).val * 2 ^ w + 2 ^ w := by omega
    _ = ((r iHi).val + 1) * 2 ^ w := by ring
    _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ h1
theorem iLo_ne_iHi : iLo ≠ iHi := by decide
theorem cnt_setCnt (r : Regs w 990) (x : ℕ) (hx : x < 2 ^ w * 2 ^ w) : cnt (setCnt r x) = x := by
  unfold cnt setCnt
  rw [Function.update_self, Function.update_of_ne iLo_ne_iHi, Function.update_self]
  simp only [Word.ofNat]
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  have : x / 2 ^ w < 2 ^ w := (Nat.div_lt_iff_lt_mul hp).mpr hx
  rw [Nat.mod_eq_of_lt this]
  exact Nat.div_add_mod' x (2 ^ w)
theorem setCnt_cnt (r : Regs w 990) : setCnt r (cnt r) = r := by
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  have hlo : (r iLo).val < 2 ^ w := (r iLo).isLt
  have hhi : (r iHi).val < 2 ^ w := (r iHi).isLt
  have e1 : cnt r % 2 ^ w = (r iLo).val := by
    unfold cnt; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo]
  have e2 : cnt r / 2 ^ w = (r iHi).val := by
    unfold cnt; rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hlo, Nat.add_zero]
  funext i
  unfold setCnt
  by_cases h1 : i = iHi
  · subst h1; rw [Function.update_self]; apply Fin.ext; simp only [Word.ofNat]
    rw [e2, Nat.mod_eq_of_lt hhi]
  · rw [Function.update_of_ne h1]
    by_cases h2 : i = iLo
    · subst h2; rw [Function.update_self]; apply Fin.ext; simp only [Word.ofNat]; rw [e1]
    · rw [Function.update_of_ne h2]
theorem hiEq_trans {r r' r'' : Regs w 990} (h : HiEq r r') (h' : HiEq r' r'') : HiEq r r'' :=
  fun i hi => (h i hi).trans (h' i hi)
theorem hiEq_ext (r : Regs w 990) (x : Regs w 960) : HiEq (ext r x) r := by
  intro i hi; simp only [ext]; rw [dif_neg (by omega)]
theorem hiEq_setCnt (r : Regs w 990) (x : ℕ) : HiEq (setCnt r x) r := by
  intro i hi
  unfold setCnt
  have h1 : i ≠ iHi := by intro e; subst e; simp [iHi] at hi
  have h2 : i ≠ iLo := by intro e; subst e; simp [iLo] at hi
  rw [Function.update_of_ne h1, Function.update_of_ne h2]
theorem setCnt_ext_congr {r r' : Regs w 990} (h : HiEq r r') (x : Regs w 960) (y : ℕ) :
    setCnt (ext r x) y = setCnt (ext r' x) y := by
  funext i
  unfold setCnt
  by_cases h1 : i = iHi
  · subst h1; simp only [Function.update_self]
  · rw [Function.update_of_ne h1, Function.update_of_ne h1]
    by_cases h2 : i = iLo
    · subst h2; simp only [Function.update_self]
    · rw [Function.update_of_ne h2, Function.update_of_ne h2]
      simp only [ext]
      split_ifs with h3
      · rfl
      · apply h
        have : i.val ≠ 963 := fun e => h2 (Fin.ext e)
        have : i.val ≠ 964 := fun e => h1 (Fin.ext e)
        omega
theorem cnt_ext (r : Regs w 990) (x : Regs w 960) : cnt (ext r x) = cnt r := by
  unfold cnt; simp only [ext, iHi, iLo]; rfl
theorem rd_setCnt (r : Regs w 990) (y : ℕ) : rd h960 (setCnt r y) = rd h960 r := by
  funext i
  simp only [rd, setCnt]
  have hi := i.isLt
  rw [Function.update_of_ne, Function.update_of_ne]
  · intro e; have := congrArg Fin.val e; simp [iLo] at this; omega
  · intro e; have := congrArg Fin.val e; simp [iHi] at this; omega
theorem view_update (b Sp a : ℕ) (ha : a < Sp) (mem : Mem w) (v : Word w) :
    view b Sp (Function.update mem (b + a) v) = Function.update (view b Sp mem) a v := by
  funext c
  by_cases hc : c = a
  · subst hc; simp [view, ha]
  · rw [Function.update_of_ne hc]
    simp only [view]
    split_ifs
    · rw [Function.update_of_ne (by omega)]
    · rfl
theorem merge_update (b Sp a : ℕ) (ha : a < Sp) (mem mi : Mem w) (v : Word w) :
    merge b Sp (Function.update mem (b + a) v) mi = merge b Sp mem mi := by
  funext x
  simp only [merge]
  split_ifs with h
  · rfl
  · rw [Function.update_of_ne (by omega)]
theorem merge_view (b Sp : ℕ) (mem : Mem w) : merge b Sp mem (view b Sp mem) = mem := by
  funext x
  simp only [merge, view]
  split_ifs with h1 h2
  · congr 1; omega
  · omega
  · rfl
theorem view_merge (b Sp : ℕ) (mem mi : Mem w) (hz : ∀ a, Sp ≤ a → mi a = Word.zero w) :
    view b Sp (merge b Sp mem mi) = mi := by
  funext a
  simp only [view, merge]
  split_ifs with h1 h2
  · congr 1; omega
  · omega
  · rw [hz a (by omega)]
theorem view_merge_disj (b Sp b' Sp' : ℕ) (hd : b + Sp ≤ b' ∨ b' + Sp' ≤ b) (mem mi : Mem w) :
    view b Sp (merge b' Sp' mem mi) = view b Sp mem := by
  funext a
  simp only [view, merge]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl
theorem view_zero_hi (b Sp : ℕ) (mem : Mem w) (a : ℕ) (ha : Sp ≤ a) :
    view b Sp mem a = Word.zero w := by
  simp only [view]; rw [if_neg (by omega)]
theorem run_frame {K : ℕ} (M : Machine w K) (O : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (m : Mem w) (r' : Regs w K) (m' : Mem w) (t : Trace),
      some (r', m', t) ∈ (M.run O f r m).support →
      ∀ a, (∀ e ∈ t, e.1 = true → e.2 ≠ a) → m' a = m a := by
  intro f
  induction f with
  | zero => intro r m r' m' t h; simp [Machine.run] at h
  | succ f ih =>
    intro r m r' m' t h a ha
    cases hs : M.step r with
    | halt =>
      rw [run_succ_halt M O f r m hs] at h
      simp at h; obtain ⟨-, rfl, -⟩ := h; rfl
    | read b nx =>
      rw [run_succ_read M O f r m hs] at h
      simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      rcases x with _ | ⟨r1, m1, t1⟩
      · simp at hx'
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        obtain ⟨rfl, rfl, rfl⟩ := hx'
        exact ih _ _ _ _ _ hx a (fun e he => ha e (List.mem_cons_of_mem _ he))
    | write b v nx =>
      rw [run_succ_write M O f r m hs] at h
      simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      rcases x with _ | ⟨r1, m1, t1⟩
      · simp at hx'
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        obtain ⟨rfl, rfl, rfl⟩ := hx'
        rw [ih _ _ _ _ _ hx a (fun e he => ha e (List.mem_cons_of_mem _ he))]
        have hb : b ≠ a := ha (true, b) (by simp) rfl
        rw [Function.update_of_ne (Ne.symm hb)]
    | sample k hk nx =>
      rw [run_succ_sample M O f r m hs] at h
      simp only [PMF.mem_support_bind_iff] at h
      obtain ⟨i, -, hi⟩ := h
      exact ih _ _ _ _ _ hi a ha
    | query x nx =>
      rw [run_succ_query M O f r m hs] at h
      exact ih _ _ _ _ _ h a ha
theorem run_det {K : ℕ} {M : Machine w K} {O : Oracle w} {r : Regs w K} {m : Mem w}
    {r' : Regs w K} {m' : Mem w} {t : Trace} {k : ℕ} (h : DetExec M O r m r' m' t k) :
    ∀ F, M.run O (k + F) r m = (M.run O F r' m').map (Machine.appendOut t) := by
  induction h with
  | refl r m =>
    intro F
    rw [Nat.zero_add]
    conv_lhs => rw [← PMF.map_id (M.run O F r m)]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
  | read hs _ ih =>
    intro F
    rw [Nat.add_right_comm, run_succ_read M O _ _ _ hs, ih, PMF.map_comp]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
  | write hs _ ih =>
    intro F
    rw [Nat.add_right_comm, run_succ_write M O _ _ _ hs, ih, PMF.map_comp]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
  | skip hs _ ih =>
    intro F
    rw [Nat.add_right_comm, run_succ_skip M O _ _ _ hs, ih]
  | query hs _ ih =>
    intro F
    rw [Nat.add_right_comm, run_succ_query M O _ _ _ hs, ih]
theorem appendOut_appendOut {K : ℕ} (t1 t2 : Trace) :
    (Machine.appendOut (w := w) (K := K) t1) ∘ (Machine.appendOut t2) =
      Machine.appendOut (t1 ++ t2) := by
  funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
theorem appendOut_nil {K : ℕ} : Machine.appendOut (w := w) (K := K) [] = id := by
  funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
theorem callM_step (P : Regs w 990 → Option (CallS w)) (ctl : Regs w 990 → Op w 990)
    (r : Regs w 990) (c : CallS w) (h : P r = some c) : (callM P ctl).step r = callOp c r := by
  simp [callM, h]
theorem callM_step_ctl (P : Regs w 990 → Option (CallS w)) (ctl : Regs w 990 → Op w 990)
    (r : Regs w 990) (h : P r = none) : (callM P ctl).step r = ctl r := by
  simp [callM, h]
def post (c : CallS w) (r : Regs w 990) (ri : Regs w 960) (k : ℕ) : Regs w 990 :=
  c.ret (setCnt (ext r ri) (cnt r + k))
noncomputable def contF (N : Machine w 990) (O : Oracle w) (f2 : ℕ) (c : CallS w)
    (r : Regs w 990) (mem : Mem w) :
    Option (Regs w 960 × Mem w × Trace) → PMF (Option (Regs w 990 × Mem w × Trace))
  | none => PMF.pure none
  | some (ri, mi, ti) =>
    (N.run O f2 (post c r ri ti.length) (merge c.base c.Sp mem mi)).map
      (Machine.appendOut (relT c.base ti))
def CallOK (N : Machine w 990) (O : Oracle w) (f2 : ℕ) (c : CallS w) (r : Regs w 990)
    (mem : Mem w) (p : PMF (Option (Regs w 960 × Mem w × Trace))) : Prop :=
  none ∉ p.support ∧ ∀ ri mi ti, some (ri, mi, ti) ∈ p.support →
    (∀ e ∈ ti, e.2 < c.Sp) ∧ cnt r + ti.length ≤ c.C ∧
    none ∉ (N.run O f2 (post c r ri ti.length) (merge c.base c.Sp mem mi)).support
section run
variable (P : Regs w 990 → Option (CallS w)) (ctl : Regs w 990 → Op w 990) (O : Oracle w)
theorem exists_some_of_none_not_mem {α : Type*} (p : PMF (Option α)) (h : none ∉ p.support) :
    ∃ x, some x ∈ p.support := by
  obtain ⟨y, hy⟩ := p.support_nonempty
  rcases y with _ | x
  · exact absurd hy h
  · exact ⟨x, hy⟩
theorem run_call (hP : CtlDep P) (c : CallS w) (hC : c.C < 2 ^ w * 2 ^ w) (f2 : ℕ) :
    ∀ (f : ℕ) (r : Regs w 990) (mem : Mem w), P r = some c →
      CallOK (callM P ctl) O f2 c r mem (c.M.run O f (rd h960 r) (view c.base c.Sp mem)) →
      (callM P ctl).run O (f + 1 + f2) r mem =
        (c.M.run O f (rd h960 r) (view c.base c.Sp mem)).bind
          (contF (callM P ctl) O f2 c r mem) := by
  intro f
  induction f with
  | zero => intro r mem _ h; exact absurd (by simp [Machine.run]) h.1
  | succ f ih =>
    intro r mem hr hok
    have hst := callM_step P ctl r c hr
    cases hs : c.M.step (rd h960 r) with
    | halt =>
      have hop : callOp c r = .sample 1 Nat.one_pos (fun _ => c.ret r) := by
        simp only [callOp, hs]
      rw [run_succ_halt c.M O f _ _ hs] at hok ⊢
      rw [PMF.pure_bind]
      have hp := hok.2 (rd h960 r) (view c.base c.Sp mem) [] (by simp)
      simp only [List.length_nil, Nat.add_zero, post, ext_rd, setCnt_cnt,
        merge_view] at hp
      rw [show f + 1 + 1 + f2 = (f + 1 + f2) + 1 by omega,
        run_succ_skip _ O _ r mem (hst.trans hop)]
      simp only [contF, List.length_nil, post, Nat.add_zero, ext_rd, setCnt_cnt, merge_view, relT,
        List.map_nil, appendOut_nil, PMF.map_id]
      exact run_mono _ O f2 _ _ hp.2.2 _ (by omega)
    | read a nx =>
      rw [run_succ_read c.M O f _ _ hs] at hok ⊢
      obtain ⟨x0, hx0⟩ := exists_some_of_none_not_mem _ hok.1
      have hx0' := hx0
      simp only [PMF.support_map, Set.mem_image] at hx0'
      obtain ⟨y, hy, hy'⟩ := hx0'
      rcases y with _ | ⟨ry, my, ty⟩
      · simp at hy'
      simp only [Option.map_some, Option.some.injEq] at hy'
      subst hy'
      have hg := hok.2 _ _ _ hx0
      have ha : a < c.Sp := hg.1 (false, a) (by simp)
      have hcn : cnt r < c.C := by have := hg.2.1; simp at this; omega
      have hop : callOp c r =
          .read (c.base + a) (fun v => setCnt (ext r (nx v)) (cnt r + 1)) := by
        simp only [callOp, hs, if_pos (And.intro ha hcn)]
      obtain ⟨r1, hr1⟩ : ∃ r1, r1 = setCnt (ext r (nx (mem (c.base + a)))) (cnt r + 1) := ⟨_, rfl⟩
      have hva : view c.base c.Sp mem a = mem (c.base + a) := by simp [view, ha]
      have hrd : rd h960 r1 = nx (mem (c.base + a)) := by rw [hr1, rd_setCnt, rd_ext]
      have hhi : HiEq r1 r := by rw [hr1]; exact hiEq_trans (hiEq_setCnt _ _) (hiEq_ext _ _)
      have hc1 : cnt r1 = cnt r + 1 := by rw [hr1]; exact cnt_setCnt _ _ (by omega)
      have hpost : ∀ ri k, post c r1 ri k = post c r ri (k + 1) := by
        intro ri k; simp only [post]; rw [setCnt_ext_congr hhi, hc1]; congr 2; omega
      have hP1 : P r1 = some c := (hP _ _ hhi).trans hr
      rw [show f + 1 + 1 + f2 = (f + 1 + f2) + 1 by omega,
        run_succ_read _ O _ r mem (hst.trans hop), ← hr1]
      have hok1 : CallOK (callM P ctl) O f2 c r1 mem
          (c.M.run O f (rd h960 r1) (view c.base c.Sp mem)) := by
        rw [hrd, ← hva]
        refine ⟨fun hn => hok.1 ?_, fun ri mi ti hx => ?_⟩
        · simp only [PMF.support_map, Set.mem_image]; exact ⟨none, hn, rfl⟩
        · have := hok.2 ri mi ((false, a) :: ti) (by
            simp only [PMF.support_map, Set.mem_image]; exact ⟨_, hx, rfl⟩)
          refine ⟨fun e he => this.1 e (List.mem_cons_of_mem _ he), ?_, ?_⟩
          · rw [hc1]; have := this.2.1; simp at this; omega
          · rw [hpost]; simpa using this.2.2
      rw [ih r1 mem hP1 hok1, hrd, ← hva, PMF.map_bind, PMF.bind_map]
      congr 1; funext y
      rcases y with _ | ⟨ri, mi, ti⟩
      · simp [contF, PMF.pure_map]
      · simp only [contF, Function.comp_apply, Option.map_some, PMF.map_comp, List.length_cons,
          hpost]
        congr 1; funext z; rcases z with _ | ⟨a', b', c'⟩ <;> simp [Machine.appendOut, relT]
    | write a v nx =>
      rw [run_succ_write c.M O f _ _ hs] at hok ⊢
      obtain ⟨x0, hx0⟩ := exists_some_of_none_not_mem _ hok.1
      have hx0' := hx0
      simp only [PMF.support_map, Set.mem_image] at hx0'
      obtain ⟨y, hy, hy'⟩ := hx0'
      rcases y with _ | ⟨ry, my, ty⟩
      · simp at hy'
      simp only [Option.map_some, Option.some.injEq] at hy'
      subst hy'
      have hg := hok.2 _ _ _ hx0
      have ha : a < c.Sp := hg.1 (true, a) (by simp)
      have hcn : cnt r < c.C := by have := hg.2.1; simp at this; omega
      have hop : callOp c r = .write (c.base + a) v (setCnt (ext r nx) (cnt r + 1)) := by
        simp only [callOp, hs, if_pos (And.intro ha hcn)]
      obtain ⟨r1, hr1⟩ : ∃ r1, r1 = setCnt (ext r nx) (cnt r + 1) := ⟨_, rfl⟩
      have hrd : rd h960 r1 = nx := by rw [hr1, rd_setCnt, rd_ext]
      have hhi : HiEq r1 r := by rw [hr1]; exact hiEq_trans (hiEq_setCnt _ _) (hiEq_ext _ _)
      have hc1 : cnt r1 = cnt r + 1 := by rw [hr1]; exact cnt_setCnt _ _ (by omega)
      have hpost : ∀ ri k, post c r1 ri k = post c r ri (k + 1) := by
        intro ri k; simp only [post]; rw [setCnt_ext_congr hhi, hc1]; congr 2; omega
      have hP1 : P r1 = some c := (hP _ _ hhi).trans hr
      obtain ⟨mem1, hm1⟩ : ∃ m1, m1 = Function.update mem (c.base + a) v := ⟨_, rfl⟩
      have hvw : view c.base c.Sp mem1 = Function.update (view c.base c.Sp mem) a v :=
        by rw [hm1]; exact view_update _ _ _ ha _ _
      have hmg : ∀ mi, merge c.base c.Sp mem1 mi = merge c.base c.Sp mem mi :=
        fun mi => by rw [hm1]; exact merge_update _ _ _ ha _ _ _
      rw [show f + 1 + 1 + f2 = (f + 1 + f2) + 1 by omega,
        run_succ_write _ O _ r mem (hst.trans hop), ← hr1, ← hm1]
      have hok1 : CallOK (callM P ctl) O f2 c r1 mem1
          (c.M.run O f (rd h960 r1) (view c.base c.Sp mem1)) := by
        rw [hrd, hvw]
        refine ⟨fun hn => hok.1 ?_, fun ri mi ti hx => ?_⟩
        · simp only [PMF.support_map, Set.mem_image]; exact ⟨none, hn, rfl⟩
        · have := hok.2 ri mi ((true, a) :: ti) (by
            simp only [PMF.support_map, Set.mem_image]; exact ⟨_, hx, rfl⟩)
          refine ⟨fun e he => this.1 e (List.mem_cons_of_mem _ he), ?_, ?_⟩
          · rw [hc1]; have := this.2.1; simp at this; omega
          · rw [hpost, hmg]; simpa using this.2.2
      rw [ih r1 mem1 hP1 hok1, hrd, hvw, PMF.map_bind, PMF.bind_map]
      congr 1; funext y
      rcases y with _ | ⟨ri, mi, ti⟩
      · simp [contF, PMF.pure_map]
      · simp only [contF, Function.comp_apply, Option.map_some, PMF.map_comp, List.length_cons,
          hpost, hmg]
        congr 1; funext z; rcases z with _ | ⟨a', b', c'⟩ <;> simp [Machine.appendOut, relT]
    | sample k hk nx =>
      have hop : callOp c r = .sample k hk (fun i => ext r (nx i)) := by simp only [callOp, hs]
      rw [run_succ_sample c.M O f _ _ hs] at hok ⊢
      rw [show f + 1 + 1 + f2 = (f + 1 + f2) + 1 by omega,
        run_succ_sample _ O _ r mem (hst.trans hop), PMF.bind_bind]
      congr 1; funext i
      have hhi : HiEq (ext r (nx i)) r := hiEq_ext _ _
      have hpost : ∀ ri k, post c (ext r (nx i)) ri k = post c r ri k := by
        intro ri k; simp only [post]; rw [setCnt_ext_congr hhi, cnt_ext]
      have hok1 : CallOK (callM P ctl) O f2 c (ext r (nx i)) mem
          (c.M.run O f (rd h960 (ext r (nx i))) (view c.base c.Sp mem)) := by
        rw [rd_ext]
        refine ⟨fun hn => hok.1 ?_, fun ri mi ti hx => ?_⟩
        · simp only [PMF.mem_support_bind_iff]; exact ⟨i, by simp, hn⟩
        · have := hok.2 ri mi ti (by simp only [PMF.mem_support_bind_iff]; exact ⟨i, by simp, hx⟩)
          refine ⟨this.1, by rw [cnt_ext]; exact this.2.1, ?_⟩
          rw [hpost]; exact this.2.2
      rw [ih _ mem ((hP _ _ hhi).trans hr) hok1, rd_ext]
      congr 1; funext y
      rcases y with _ | ⟨ri, mi, ti⟩
      · rfl
      · simp only [contF, hpost]
    | query x nx =>
      have hop : callOp c r = .query x (fun v => ext r (nx v)) := by simp only [callOp, hs]
      rw [run_succ_query c.M O f _ _ hs] at hok ⊢
      rw [show f + 1 + 1 + f2 = (f + 1 + f2) + 1 by omega,
        run_succ_query _ O _ r mem (hst.trans hop)]
      have hhi : HiEq (ext r (nx (O x))) r := hiEq_ext _ _
      have hpost : ∀ ri k, post c (ext r (nx (O x))) ri k = post c r ri k := by
        intro ri k; simp only [post]; rw [setCnt_ext_congr hhi, cnt_ext]
      have hok1 : CallOK (callM P ctl) O f2 c (ext r (nx (O x))) mem
          (c.M.run O f (rd h960 (ext r (nx (O x)))) (view c.base c.Sp mem)) := by
        rw [rd_ext]
        refine ⟨hok.1, fun ri mi ti hx => ?_⟩
        have := hok.2 ri mi ti hx
        refine ⟨this.1, by rw [cnt_ext]; exact this.2.1, ?_⟩
        rw [hpost]; exact this.2.2
      rw [ih _ mem ((hP _ _ hhi).trans hr) hok1, rd_ext]
      congr 1; funext y
      rcases y with _ | ⟨ri, mi, ti⟩
      · rfl
      · simp only [contF, hpost]
theorem run_call_pure (hP : CtlDep P) (c : CallS w) (hC : c.C < 2 ^ w * 2 ^ w) (f f2 : ℕ)
    (r : Regs w 990) (mem : Mem w) (hr : P r = some c) (ri : Regs w 960) (mi : Mem w) (ti : Trace)
    (he : c.M.run O f (rd h960 r) (view c.base c.Sp mem) = PMF.pure (some (ri, mi, ti)))
    (ha : ∀ e ∈ ti, e.2 < c.Sp) (hb : cnt r + ti.length ≤ c.C)
    (hn : none ∉ ((callM P ctl).run O f2 (post c r ri ti.length) (merge c.base c.Sp mem mi)).support) :
    (callM P ctl).run O (f + 1 + f2) r mem =
      ((callM P ctl).run O f2 (post c r ri ti.length) (merge c.base c.Sp mem mi)).map
        (Machine.appendOut (relT c.base ti)) := by
  rw [run_call P ctl O hP c hC f2 f r mem hr (by
    rw [he]; refine ⟨by simp, fun ri' mi' ti' h => ?_⟩
    simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨ha, hb, hn⟩), he, PMF.pure_bind]
  rfl
theorem run_call_map {α : Type*} (hP : CtlDep P) (c : CallS w) (hC : c.C < 2 ^ w * 2 ^ w)
    (f f2 : ℕ) (r : Regs w 990) (mem : Mem w) (hr : P r = some c) (μ : PMF α)
    (g : α → Regs w 960 × Mem w × Trace)
    (he : c.M.run O f (rd h960 r) (view c.base c.Sp mem) = μ.map (fun x => some (g x)))
    (hg : ∀ x ∈ μ.support, (∀ e ∈ (g x).2.2, e.2 < c.Sp) ∧ cnt r + (g x).2.2.length ≤ c.C ∧
      none ∉ ((callM P ctl).run O f2 (post c r (g x).1 (g x).2.2.length)
        (merge c.base c.Sp mem (g x).2.1)).support) :
    (callM P ctl).run O (f + 1 + f2) r mem =
      μ.bind fun x => ((callM P ctl).run O f2 (post c r (g x).1 (g x).2.2.length)
        (merge c.base c.Sp mem (g x).2.1)).map (Machine.appendOut (relT c.base (g x).2.2)) := by
  rw [run_call P ctl O hP c hC f2 f r mem hr (by
    rw [he]; refine ⟨by simp, fun ri' mi' ti' h => ?_⟩
    simp only [PMF.support_map, Set.mem_image, Option.some.injEq] at h
    obtain ⟨x, hx, hxe⟩ := h
    have := hg x hx; rw [hxe] at this; exact this), he, PMF.bind_map]
  rfl
end run
theorem view_merge_run {K : ℕ} (M : Machine w K) (O : Oracle w) (f : ℕ) (b Sp : ℕ) (mem : Mem w)
    (r : Regs w K) (r' : Regs w K) (mi : Mem w) (t : Trace)
    (h : some (r', mi, t) ∈ (M.run O f r (view b Sp mem)).support) (ht : ∀ e ∈ t, e.2 < Sp) :
    view b Sp (merge b Sp mem mi) = mi := by
  apply view_merge
  intro a ha
  rw [run_frame M O f r _ r' mi t h a (fun e he _ => by have := ht e he; omega)]
  exact view_zero_hi b Sp mem a ha
end CombX.Call
end
section
set_option autoImplicit false
namespace CombX.Ctl
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call
variable {w : ℕ}
def Succ (op : Op w 990) (s : Regs w 990) : Prop :=
  match op with
  | .read _ nx => ∃ v, s = nx v
  | .write _ _ nx => s = nx
  | .sample _ _ nx => ∃ i, s = nx i
  | .query _ nx => ∃ v, s = nx v
  | .halt => False
structure GuardOK (P : Regs w 990 → Option (CallS w)) (D : Regs w 990 → Bool)
    (Cm : Regs w 990 → ℕ) (Sm : ℕ) (ctl0 : Regs w 990 → Op w 990) : Prop where
  ctlDep : CtlDep P
  dSet : ∀ s k, D (setCnt s k) = D s
  cmSet : ∀ s k, Cm (setCnt s k) = Cm s
  cmBound : ∀ r, Cm r < 2 ^ w * 2 ^ w
  haltD : ∀ r, ctl0 r = .halt → D r = true
  doneHalt : ∀ r, D r = true → P r = none ∧ ctl0 r = .halt
  ctlCm : ∀ r, P r = none → D r = false → ∀ s, Succ (ctl0 r) s → D s = true ∨ Cm s = Cm r
  call : ∀ r c, P r = some c → D r = false ∧ c.C ≤ Cm r ∧ c.base + c.Sp ≤ Sm ∧
    (∀ x : Regs w 960, Cm (ext r x) = Cm r ∧ D (ext r x) = false) ∧
    D (c.ret r) = false ∧ cnt (c.ret r) = cnt r ∧ Cm (c.ret r) = Cm r
end CombX.Ctl
namespace CombX.Ctl
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call
variable {w : ℕ}
section det
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w)
theorem det_write (r : Regs w 990) (mem : Mem w) (a : ℕ) (v : Word w) (nx : Regs w 990)
    (hP : P r = none) (hc : ctl0 r = .write a v nx) (ha : a < Sm) (hC : cnt r < Cm r) :
    DetExec (gM P D Cm Sm ctl0) O r mem (fixS D nx (cnt r + 1)) (Function.update mem a v)
      [(true, a)] 1 := by
  have hst : (gM P D Cm Sm ctl0).step r = .write a v (fixS D nx (cnt r + 1)) := by
    simp only [gM]; rw [callM_step_ctl _ _ _ hP, hc]; simp only [guardOp, if_pos (And.intro ha hC)]
  exact DetExec.write hst (DetExec.refl _ _)
theorem det_read (r : Regs w 990) (mem : Mem w) (a : ℕ) (nx : Word w → Regs w 990)
    (hP : P r = none) (hc : ctl0 r = .read a nx) (ha : a < Sm) (hC : cnt r < Cm r) :
    DetExec (gM P D Cm Sm ctl0) O r mem (fixS D (nx (mem a)) (cnt r + 1)) mem [(false, a)] 1 := by
  have hst : (gM P D Cm Sm ctl0).step r = .read a (fun v => fixS D (nx v) (cnt r + 1)) := by
    simp only [gM]; rw [callM_step_ctl _ _ _ hP, hc]; simp only [guardOp, if_pos (And.intro ha hC)]
  exact DetExec.read hst (DetExec.refl _ _)
theorem det_skip (r : Regs w 990) (mem : Mem w) (nx : Fin 1 → Regs w 990)
    (hP : P r = none) (hc : ctl0 r = .sample 1 Nat.one_pos nx) :
    DetExec (gM P D Cm Sm ctl0) O r mem (fixS D (nx 0) (cnt r)) mem [] 1 := by
  have hst : (gM P D Cm Sm ctl0).step r = .sample 1 Nat.one_pos (fun i => fixS D (nx i) (cnt r)) := by
    simp only [gM]; rw [callM_step_ctl _ _ _ hP, hc]; rfl
  exact DetExec.skip hst (DetExec.refl _ _)
theorem det_query (r : Regs w 990) (mem : Mem w) (x : Fin 3 → Word w) (nx : Word w → Regs w 990)
    (hP : P r = none) (hc : ctl0 r = .query x nx) :
    DetExec (gM P D Cm Sm ctl0) O r mem (fixS D (nx (O x)) (cnt r)) mem [] 1 := by
  have hst : (gM P D Cm Sm ctl0).step r = .query x (fun v => fixS D (nx v) (cnt r)) := by
    simp only [gM]; rw [callM_step_ctl _ _ _ hP, hc]; rfl
  exact DetExec.query hst (DetExec.refl _ _)
end det
theorem setCnt_setCnt (r : Regs w 990) (k k' : ℕ) : setCnt (setCnt r k) k' = setCnt r k' := by
  funext i
  unfold setCnt
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | (subst_vars; simp_all)
theorem setCnt_lo (r : Regs w 990) (k : ℕ) (i : Fin (990 + 3)) (hi : i.val < 963 ∨ 965 ≤ i.val) :
    setCnt r k i = r i := by
  unfold setCnt
  have h1 : i ≠ iLo := by intro e; subst e; simp [iLo] at hi
  have h2 : i ≠ iHi := by intro e; subst e; simp [iHi] at hi
  rw [Function.update_of_ne h2, Function.update_of_ne h1]
end CombX.Ctl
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
end OblivRAMLib.ScanHT
end
section
namespace OptBinsSol
open Finset OptBins OblivCircuit
lemma uprob_eq_zero {Ω : Type*} [Fintype Ω] {E : Ω → Prop} (h : ∀ ω, ¬ E ω) :
    uprob E = 0 := by
  classical
  unfold uprob
  rw [Finset.filter_false_of_mem (fun ω _ => h ω)]
  simp
end OptBinsSol
end
section
namespace OptBinsSol
open Finset OptBins OblivCircuit
lemma uprob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    uprob E ≤ uprob F := by
  classical
  unfold uprob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun ω hω => by
    simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact h ω hω
end OptBinsSol
end
section
namespace OptBinsSol
open Finset OptBins OblivCircuit
lemma uprob_exists_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] (E : ι → Ω → Prop) :
    uprob (fun ω => ∃ j, E j ω) ≤ ∑ j, uprob (E j) := by
  classical
  unfold uprob
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : (univ.filter fun ω => ∃ j, E j ω) ⊆ univ.biUnion fun j => univ.filter (E j) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hω ⊢
    exact hω
  have key : (univ.filter fun ω => ∃ j, E j ω).card ≤ ∑ j, (univ.filter (E j)).card :=
    (Finset.card_le_card h).trans Finset.card_biUnion_le
  have key' : ((univ.filter fun ω => ∃ j, E j ω).card : ℝ) ≤
      ∑ j, ((univ.filter (E j)).card : ℝ) := by exact_mod_cast key
  convert key' using 3
  all_goals first | rfl | (ext ω; simp)
end OptBinsSol
end
section
namespace OptBinsSol
open Finset OptBins OblivCircuit
lemma validCuckoo_of_hall {n m s : ℕ} (u v : Fin n → Fin m)
    (h : ∀ S : Finset (Fin n), S.card ≤ (S.image u ∪ S.image v).card + s) :
    ValidCuckoo u v s := by
  classical
  let t : Fin n → Finset (Fin m ⊕ Fin s) := fun i =>
    insert (Sum.inl (u i)) (insert (Sum.inl (v i)) (univ.map Function.Embedding.inr))
  have hall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion t).card := by
    intro S
    rcases S.eq_empty_or_nonempty with hS | ⟨i0, hi0⟩
    · subst hS; simp
    have hsub : ((S.image u ∪ S.image v).map Function.Embedding.inl) ∪
        (univ.map Function.Embedding.inr) ⊆ S.biUnion t := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
        rcases Finset.mem_union.mp hb with hb | hb
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
          exact Finset.mem_biUnion.mpr ⟨i, hi, by simp [t]⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
          exact Finset.mem_biUnion.mpr ⟨i, hi, by simp [t]⟩
      · obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_biUnion.mpr ⟨i0, hi0, by simp [t]⟩
    have hdisj : Disjoint ((S.image u ∪ S.image v).map Function.Embedding.inl)
        (univ.map Function.Embedding.inr : Finset (Fin m ⊕ Fin s)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply,
        mem_univ, true_and] at hx hx'
      obtain ⟨b, -, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hx'
      cases hc
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, card_map, card_map, card_univ,
      Fintype.card_fin] at this
    exact (h S).trans this
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨fun i => (f i).getLeft?, ?_, ?_, ?_⟩
  · intro i
    show (f i).getLeft? = none ∨ (f i).getLeft? = some (u i) ∨ (f i).getLeft? = some (v i)
    have := hft i
    simp only [t, mem_insert, mem_map, mem_univ, true_and, Function.Embedding.inr_apply] at this
    rcases this with h1 | h1 | ⟨c, h1⟩
    · right; left; rw [h1]; rfl
    · right; right; rw [h1]; rfl
    · left; rw [← h1]; rfl
  · intro i j hi hij
    simp only at hi hij
    apply hfinj
    cases hfi : f i with
    | inl b =>
      cases hfj : f j with
      | inl b' =>
        rw [hfi, hfj] at hij
        simp only [Sum.getLeft?_inl, Option.some.injEq] at hij
        rw [hij]
      | inr c =>
        rw [hfi, hfj] at hij
        simp at hij
    | inr c =>
      rw [hfi] at hi
      simp at hi
  · have hsub : (univ.filter fun i => (f i).getLeft? = none).image f ⊆
        univ.map Function.Embedding.inr := by
      intro x hx
      simp only [mem_image, mem_filter, mem_univ, true_and] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp only [mem_map, mem_univ, true_and, Function.Embedding.inr_apply]
      cases hfi : f i with
      | inl b => rw [hfi] at hi; simp at hi
      | inr c => exact ⟨c, rfl⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj, card_map, card_univ, Fintype.card_fin] at this
    convert this using 2
lemma exists_box_of_not_valid {n m s : ℕ} (u v : Fin n → Fin m) (h : ¬ ValidCuckoo u v s) :
    ∃ k ∈ Icc 1 n, ∃ K ∈ powersetCard k (univ : Finset (Fin m)),
      ∃ T ∈ powersetCard (k + s + 1) (univ : Finset (Fin n)), ∀ i ∈ T, u i ∈ K ∧ v i ∈ K := by
  classical
  have : ¬ ∀ S : Finset (Fin n), S.card ≤ (S.image u ∪ S.image v).card + s :=
    fun hh => h (validCuckoo_of_hall u v hh)
  push Not at this
  obtain ⟨S, hS⟩ := this
  set K := S.image u ∪ S.image v with hKdef
  have hSne : S.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨i0, hi0⟩ := hSne
  have hK1 : 1 ≤ K.card :=
    Finset.card_pos.mpr ⟨u i0, mem_union_left _ (mem_image_of_mem u hi0)⟩
  have hSn : S.card ≤ n := by have := card_le_univ S; simpa using this
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (s := S) (n := K.card + s + 1) (by omega)
  refine ⟨K.card, mem_Icc.mpr ⟨hK1, by omega⟩, K, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, T,
    mem_powersetCard.mpr ⟨subset_univ _, hT⟩, fun i hi => ⟨?_, ?_⟩⟩
  · exact mem_union_left _ (mem_image_of_mem u (hTS hi))
  · exact mem_union_right _ (mem_image_of_mem v (hTS hi))
lemma uprob_eq {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    uprob E = ((univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold uprob; congr
lemma uprob_bex_le {Ω ι : Type*} [Fintype Ω] (I : Finset ι) (E : ι → Ω → Prop) :
    uprob (fun ω => ∃ x ∈ I, E x ω) ≤ ∑ x ∈ I, uprob (E x) := by
  rw [← Finset.sum_coe_sort I]
  refine le_trans (uprob_mono fun ω h => ?_) (uprob_exists_le (fun (x : I) => E x.1))
  obtain ⟨x, hx, h⟩ := h
  exact ⟨⟨x, hx⟩, h⟩
lemma box_count {n m : ℕ} (hm : 0 < m) (T : Finset (Fin n)) (K : Finset (Fin m)) :
    ((univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K).card : ℝ) / (m : ℝ) ^ n
      = ((K.card : ℝ) / m) ^ T.card := by
  classical
  have h1 : (univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K) =
      Fintype.piFinset (fun i => if i ∈ T then K else univ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf i
      split_ifs with hi
      · exact hf i hi
      · exact mem_univ _
    · intro hf i hi
      have := hf i
      rwa [if_pos hi] at this
  rw [h1, Fintype.card_piFinset]
  push_cast
  rw [← Fin.prod_const n (m : ℝ), ← Finset.prod_div_distrib]
  have h2 : ∀ i : Fin n, ((if i ∈ T then K else univ).card : ℝ) / m =
      if i ∈ T then (K.card : ℝ) / m else 1 := by
    intro i
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    split_ifs
    · rfl
    · rw [card_univ, Fintype.card_fin, div_self hm']
  simp_rw [h2]
  rw [Finset.prod_ite_mem, Finset.prod_const, Finset.univ_inter]
lemma box_prob {n m : ℕ} (hm : 0 < m) (T : Finset (Fin n)) (K : Finset (Fin m)) :
    uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ∀ i ∈ T, uv.1 i ∈ K ∧ uv.2 i ∈ K)
      = ((K.card : ℝ) / m) ^ (2 * T.card) := by
  classical
  rw [uprob_eq]
  have hP : (univ.filter fun uv : (Fin n → Fin m) × (Fin n → Fin m) =>
        ∀ i ∈ T, uv.1 i ∈ K ∧ uv.2 i ∈ K) =
      (univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K) ×ˢ
        (univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_product]
    constructor
    · intro h; exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩
    · rintro ⟨h1, h2⟩ i hi; exact ⟨h1 i hi, h2 i hi⟩
  rw [hP, card_product, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [mul_comm 2, pow_mul, ← box_count hm T K]
  ring
lemma q_le : Real.exp (5 / 2) / 16 ≤ 4 / 5 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h5 : Real.exp (5 / 2) ^ 2 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hpos := Real.exp_pos (5 / 2)
  have he0 := Real.exp_pos 1
  have : Real.exp 1 ^ 5 < 2.7182818286 ^ 5 := by gcongr
  nlinarith
lemma term_bound {n m s k : ℕ} (hn : 0 < n) (hm : 16 * n ≤ m) :
    (m.choose k : ℝ) * (n.choose (k + s + 1)) * ((k : ℝ) / m) ^ (2 * (k + s + 1))
      ≤ ((s + 1).factorial : ℝ) * 2 ^ (s + 1) / ((16 : ℝ) ^ (s + 1) * 16 ^ (s + 1) * (n : ℝ) ^ (s + 1))
          * (Real.exp (5 / 2) / 16) ^ k := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : 16 * (n : ℝ) ≤ m := by exact_mod_cast hm
  have hMpos : (0 : ℝ) < m := by linarith
  have hK0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA : (m.choose k : ℝ) ≤ (m : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k m
  have hB : (n.choose (k + s + 1) : ℝ) ≤ (n : ℝ) ^ (k + s + 1) / (k + s + 1).factorial :=
    Nat.choose_le_pow_div (k + s + 1) n
  have e1 : (k : ℝ) ^ k / k.factorial ≤ Real.exp k := Real.pow_div_factorial_le_exp (k : ℝ) hK0 k
  have e2 : (k : ℝ) ^ (k + s + 1) / (k + s + 1).factorial ≤ Real.exp k :=
    Real.pow_div_factorial_le_exp (k : ℝ) hK0 _
  have e3 : (k : ℝ) ^ (s + 1) ≤ (s + 1).factorial * 2 ^ (s + 1) * Real.exp ((k : ℝ) / 2) := by
    have := Real.pow_div_factorial_le_exp ((k : ℝ) / 2) (by positivity) (s + 1)
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at this
    linarith
  have hMpow : ((16 : ℝ) * n) ^ (k + 2 * (s + 1)) ≤ (m : ℝ) ^ (k + 2 * (s + 1)) :=
    pow_le_pow_left₀ (by positivity) hM _
  have hcm : (0 : ℝ) ≤ m.choose k := Nat.cast_nonneg _
  have hcn : (0 : ℝ) ≤ n.choose (k + s + 1) := Nat.cast_nonneg _
  calc (m.choose k : ℝ) * (n.choose (k + s + 1)) * ((k : ℝ) / m) ^ (2 * (k + s + 1))
      ≤ ((m : ℝ) ^ k / k.factorial) * ((n : ℝ) ^ (k + s + 1) / (k + s + 1).factorial)
          * ((k : ℝ) / m) ^ (2 * (k + s + 1)) := by gcongr
    _ = ((k : ℝ) ^ k / k.factorial) * ((k : ℝ) ^ (k + s + 1) / (k + s + 1).factorial)
          * (k : ℝ) ^ (s + 1) * ((n : ℝ) ^ (k + s + 1) / (m : ℝ) ^ (k + 2 * (s + 1))) := by
        rw [div_pow, show 2 * (k + s + 1) = k + (k + s + 1) + (s + 1) by ring]
        have : (m : ℝ) ^ (k + (k + s + 1) + (s + 1)) = (m : ℝ) ^ k * (m : ℝ) ^ (k + 2 * (s + 1)) := by
          rw [← pow_add]; congr 1; ring
        rw [this]
        field_simp
        ring
    _ ≤ Real.exp k * Real.exp k * ((s + 1).factorial * 2 ^ (s + 1) * Real.exp ((k : ℝ) / 2))
          * ((n : ℝ) ^ (k + s + 1) / ((16 : ℝ) * n) ^ (k + 2 * (s + 1))) := by
        gcongr
    _ = ((s + 1).factorial : ℝ) * 2 ^ (s + 1) / ((16 : ℝ) ^ (s + 1) * 16 ^ (s + 1) * (n : ℝ) ^ (s + 1))
          * (Real.exp (5 / 2) / 16) ^ k := by
        have hexp : Real.exp k * Real.exp k * Real.exp ((k : ℝ) / 2) = Real.exp (5 / 2) ^ k := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
        rw [div_pow, show (k + s + 1) = k + (s + 1) by ring]
        field_simp
        rw [← hexp]
        ring
lemma sum_bound {n m s : ℕ} (hn : 0 < n) (hm : 16 * n ≤ m) :
    ∑ k ∈ Icc 1 n, (m.choose k : ℝ) * (n.choose (k + s + 1)) * ((k : ℝ) / m) ^ (2 * (k + s + 1))
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  set C := ((s + 1).factorial : ℝ) * 2 ^ (s + 1) /
    ((16 : ℝ) ^ (s + 1) * 16 ^ (s + 1) * (n : ℝ) ^ (s + 1)) with hC
  set q := Real.exp (5 / 2) / 16 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 4 / 5 := q_le
  have hC0 : 0 ≤ C := by positivity
  calc _ ≤ ∑ k ∈ Icc 1 n, C * q ^ k := Finset.sum_le_sum fun k _ => term_bound hn hm
    _ = C * ∑ k ∈ Ico 1 (n + 1), q ^ k := by rw [← Finset.mul_sum]; rfl
    _ ≤ C * (q ^ 1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq0 (by linarith)) hC0
    _ ≤ C * 4 := by
        apply mul_le_mul_of_nonneg_left _ hC0
        rw [pow_one, div_le_iff₀ (by linarith)]
        linarith
    _ ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
        rw [hC, mul_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h64 : (2 : ℝ) ^ (s + 1) * 32 ^ (s + 1) ≤ 16 ^ (s + 1) * 16 ^ (s + 1) := by
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have hf : (0 : ℝ) ≤ (s + 1).factorial := Nat.cast_nonneg _
        have hn' : (0 : ℝ) ≤ (n : ℝ) ^ (s + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h64 (mul_nonneg hf hn')]
theorem cuckoo_real (n m s : ℕ) (hn : 0 < n) (hm : 16 * n ≤ m) :
    uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ¬ ValidCuckoo uv.1 uv.2 s)
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  have hm0 : 0 < m := by omega
  refine le_trans ?_ (sum_bound (s := s) hn hm)
  refine le_trans (uprob_mono fun uv h => exists_box_of_not_valid uv.1 uv.2 h) ?_
  refine le_trans (uprob_bex_le _ _) (Finset.sum_le_sum fun k _ => ?_)
  refine le_trans (uprob_bex_le _ _) ?_
  have : ∀ K ∈ powersetCard k (univ : Finset (Fin m)),
      uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) =>
        ∃ T ∈ powersetCard (k + s + 1) (univ : Finset (Fin n)), ∀ i ∈ T, uv.1 i ∈ K ∧ uv.2 i ∈ K)
      ≤ (n.choose (k + s + 1) : ℝ) * ((k : ℝ) / m) ^ (2 * (k + s + 1)) := by
    intro K hK
    rw [mem_powersetCard] at hK
    refine le_trans (uprob_bex_le _ _) ?_
    rw [Finset.sum_congr rfl fun T hT => box_prob hm0 T K]
    rw [Finset.sum_congr rfl fun T hT => by rw [(mem_powersetCard.mp hT).2, hK.2]]
    rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine le_trans (Finset.sum_le_sum this) ?_
  rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
end OptBinsSol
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
theorem uprob_nonneg {α : Type*} [Fintype α] (P : α → Prop) : 0 ≤ uprob P := by
  unfold uprob; positivity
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
theorem validCuckoo_restrict {n k m s : ℕ} (u v : Fin (n + k) → Fin m)
    (h : ValidCuckoo u v s) :
    ValidCuckoo (fun i => u (Fin.castAdd k i)) (fun i => v (Fin.castAdd k i)) s := by
  classical
  obtain ⟨a, h1, h2, h3⟩ := h
  refine ⟨fun i => a (Fin.castAdd k i), fun i => h1 _, fun i j hi hij => ?_, ?_⟩
  · exact Fin.castAdd_injective _ _ (h2 _ _ hi hij)
  · refine le_trans ?_ h3
    refine Finset.card_le_card_of_injOn (Fin.castAdd k) (fun i hi => by simpa using hi) ?_
    intro i _ j _ hij; exact Fin.castAdd_injective _ _ hij
theorem cuckoo_fail_le (n k m s : ℕ) (hn : 0 < n + k) (hm : 16 * (n + k) ≤ m) :
    uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ¬ ValidCuckoo uv.1 uv.2 s)
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * ((n + k : ℕ) : ℝ)) ^ (s + 1) := by
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  let e : (Fin (n + k) → Fin m) ≃ (Fin n → Fin m) × (Fin k → Fin m) :=
    (finSumFinEquiv.arrowCongr (Equiv.refl (Fin m))).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  let E2 : (Fin (n + k) → Fin m) × (Fin (n + k) → Fin m) ≃
      ((Fin n → Fin m) × (Fin n → Fin m)) × ((Fin k → Fin m) × (Fin k → Fin m)) :=
    (e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)
  have hE : ∀ y, (E2 y).1 = ((fun i => y.1 (Fin.castAdd k i)), (fun i => y.2 (Fin.castAdd k i))) := by
    intro y; rfl
  rw [← uprob_fst (β := (Fin k → Fin m) × (Fin k → Fin m))
    (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ¬ ValidCuckoo uv.1 uv.2 s)]
  rw [← uprob_equiv E2]
  refine le_trans (uprob_mono (Q := fun y : (Fin (n + k) → Fin m) × (Fin (n + k) → Fin m) =>
    ¬ ValidCuckoo y.1 y.2 s) ?_) (OptBinsSol.cuckoo_real (n + k) m s hn hm)
  intro y hy hv
  rw [hE] at hy
  exact hy (validCuckoo_restrict _ _ hv)
theorem oracle_cuckoo_fail_le {w j n k s : ℕ} (hj : j ≤ w) (hn : 0 < n + k)
    (hm : 16 * (n + k) ≤ 2 ^ j) (p0 p1 : Fin n → (Fin 3 → Word w))
    (hp : Function.Injective (Sum.elim p0 p1)) :
    uprob (fun O : Oracle w => ¬ ValidCuckoo (fun i => red w j (O (p0 i)))
        (fun i => red w j (O (p1 i))) s)
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * ((n + k : ℕ) : ℝ)) ^ (s + 1) := by
  classical
  have h1 := uprob_restrict (X := Word w) (Sum.elim p0 p1) hp
    (fun y => ¬ ValidCuckoo (fun i => red w j (y (Sum.inl i))) (fun i => red w j (y (Sum.inr i))) s)
  simp only [Sum.elim_inl, Sum.elim_inr] at h1
  rw [h1]
  have h2 := uprob_red (ι := Fin n ⊕ Fin n) hj
    (fun y => ¬ ValidCuckoo (fun i => y (Sum.inl i)) (fun i => y (Sum.inr i)) s)
  simp only at h2
  rw [h2]
  rw [← uprob_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (Fin (2 ^ j))).symm] at *
  exact le_trans (le_of_eq (by rfl)) (cuckoo_fail_le n k (2 ^ j) s hn hm)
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
variable {D X Hst : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]
end OblivRAMLib
end
section
namespace OblivRAMLib.TwoChoice
open OblivRAM OblivHT OblivRAMLib.ScanHT
open OblivCircuit (uprob)
variable {w n K : ℕ}
theorem hsh_uniform {j : ℕ} (hw : 1 ≤ w) (hj : j ≤ w) :
    (PMF.uniformOfFintype (Oracle w)).map (hsh j) =
      PMF.uniformOfFintype (Word w → Fin (2 ^ j) × Fin (2 ^ j)) := by
  classical
  apply close_zero_eq
  intro E
  rw [PMF.toOuterMeasure_map_apply]
  have h1 := uniform_prob_eq (α := Oracle w) (fun O => hsh j O ∈ E)
  have h2 := uniform_prob_eq (α := Word w → Fin (2 ^ j) × Fin (2 ^ j)) (fun F => F ∈ E)
  simp only [Set.ofPred_mem_eq] at h2
  have h1' : ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure (hsh j ⁻¹' E)).toReal =
      uprob (fun O => hsh j O ∈ E) := h1
  rw [h1', h2]
  have hz : Word.zero w ≠ Word.ofNat w 1 := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
    exact absurd this (by norm_num)
  have hinj : Function.Injective (Sum.elim hp0 hp1 : Word w ⊕ Word w → (Fin 3 → Word w)) := by
    rintro (x | x) (y | y) hxy
    · have := congrFun hxy 0; simp [hp0] at this; rw [this]
    · have := congrFun hxy 1; simp [hp0, hp1] at this; exact absurd this hz
    · have := congrFun hxy 1; simp [hp0, hp1] at this; exact absurd this.symm hz
    · have := congrFun hxy 0; simp [hp1] at this; rw [this]
  have k1 := uprob_restrict (X := Word w) _ hinj
    (fun y => (fun k => (red w j (y (Sum.inl k)), red w j (y (Sum.inr k)))) ∈ E)
  have k2 := uprob_red (ι := Word w ⊕ Word w) hj
    (fun z => (fun k => (z (Sum.inl k), z (Sum.inr k))) ∈ E)
  let e : (Word w ⊕ Word w → Fin (2 ^ j)) ≃ (Word w → Fin (2 ^ j) × Fin (2 ^ j)) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm
  have k3 := uprob_equiv e (fun F => F ∈ E)
  have : uprob (fun O => hsh j O ∈ E) = uprob (fun F : Word w → Fin (2 ^ j) × Fin (2 ^ j) => F ∈ E) := by
    rw [← k3]
    exact k1.trans k2
  rw [this]; simp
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
theorem BinSpec.stash_cells {M : Machine w K} {fuel j m s L : ℕ}
    {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ] {act : Equiv.Perm (Fin n) → Equiv.Perm Λ}
    {lay : (Fin n → Option (OblivHTSpec.Bins j)) → Λ → Fin L → Option (Fin n)}
    {stp : (Fin n → Option (OblivHTSpec.Bins j)) → Λ → Fin m → Option (Fin n)}
    {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
    {θ' : (Fin L → Bool) → Z → Fin n → Option (Fin L)}
    {Rep : Oracle w → (Fin L → Option (Fin n)) → (Fin n → Elem w) → Regs w K → Mem w → Prop}
    {te : Trace} {LT : OblivHTSpec.Bins j → Trace}
    (S : OblivHTSpec.BinSpec M Hk fuel j m s L Λ act lay stp ν Z κE θ' Rep te LT)
    (O : Oracle w) (I : Fin n → Elem w) (hD : DistinctKeys I) (hG : OblivHTSpec.GoodC j s (Hk O) I)
    {μ : PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w K × Mem w)}
    (hrun : (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π =>
        M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))) =
        μ.map (fun x => some (x.2.2.1, x.2.2.2, x.2.1)))
    (hst : ∀ x ∈ μ.support, readArrAt (3 * n) m x.2.2.2 =
      placeArr I (stp (OblivHTSpec.hvec (OblivHTSpec.hsh j (Hk O)) I) x.1.1 ∘ ⇑x.1.2))
    (x : (Λ × Equiv.Perm (Fin m)) × Trace × Regs w K × Mem w) (hx : x ∈ μ.support)
    (i : Fin m) (c : Fin 3) :
    x.2.2.2 (3 * n + 3 * i.val + c.val) =
      encElem (placeArr I (stp (OblivHTSpec.hvec (OblivHTSpec.hsh j (Hk O)) I) x.1.1 ∘ ⇑x.1.2) i) c := by
  have h1 : some (x.2.2.1, x.2.2.2, x.2.1) ∈
      (μ.map (fun x => some (x.2.2.1, x.2.2.2, x.2.1))).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨x, hx, rfl⟩
  rw [← hrun] at h1
  obtain ⟨π, -, hπ⟩ := (PMF.mem_support_bind_iff _ _ _).1 h1
  rw [S.stashEnc O I hD hG π _ _ _ hπ i c, hst x hx]
end CombX
end
section
set_option autoImplicit false
namespace CombX.SetCall
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl OblivRAMLib2.SecX SmallX
variable {w : ℕ}
def retS (c : CallS w) (s : Regs w 990) (ri : Regs w 960) (k : ℕ) : Regs w 990 :=
  c.ret (setCnt (ext s ri) k)
theorem post_setCnt (c : CallS w) (s : Regs w 990) (x : ℕ) (hx : x < 2 ^ w * 2 ^ w)
    (ri : Regs w 960) (k : ℕ) : post c (setCnt s x) ri k = retS c s ri (x + k) := by
  unfold post retS
  rw [cnt_setCnt _ _ hx, setCnt_ext_congr (hiEq_setCnt s x)]
theorem rd_update_hi (r : Regs w 990) (j : Fin (990 + 3)) (hj : 963 ≤ j.val) (v : Word w) :
    rd h960 (Function.update r j v) = rd h960 r := by
  funext i
  simp only [rd]
  rw [Function.update_of_ne]
  intro e
  have := congrArg Fin.val e
  simp at this
  omega
theorem rd_ext' (r : Regs w 990) (x : Regs w 960) : rd h960 (ext r x) = x := rd_ext h960 r x
section gen
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w)
theorem run_enter (f : ℕ) (r : Regs w 990) (mem : Mem w) (s : Regs w 990) (hPr : P r = none)
    (hc : ctl0 r = .sample 1 Nat.one_pos (fun _ => s)) (hD : D s = false) :
    (gM P D Cm Sm ctl0).run O (1 + f) r mem = (gM P D Cm Sm ctl0).run O f (setCnt s (cnt r)) mem := by
  have hdet := det_skip (D := D) (Cm := Cm) (Sm := Sm) O r mem (fun _ => s) hPr hc
  rw [run_det hdet f]
  have hfix : fixS D s (cnt r) = setCnt s (cnt r) := by simp [fixS, hD]
  rw [hfix, appendOut_nil, PMF.map_id]
theorem setcall_map {α : Type*} (hP : CtlDep P) (c : CallS w) (hC : c.C < 2 ^ w * 2 ^ w)
    (f f2 : ℕ) (r : Regs w 990) (mem : Mem w) (s : Regs w 990) (hPr : P r = none)
    (hc : ctl0 r = .sample 1 Nat.one_pos (fun _ => s)) (hD : D s = false) (hPs : P s = some c)
    (ri0 : Regs w 960) (hs : rd h960 s = ri0) (μ : PMF α) (g : α → Regs w 960 × Mem w × Trace)
    (he : c.M.run O f ri0 (view c.base c.Sp mem) = μ.map (fun x => some (g x)))
    (hg : ∀ x ∈ μ.support, (∀ e ∈ (g x).2.2, e.2 < c.Sp) ∧ cnt r + (g x).2.2.length ≤ c.C ∧
      none ∉ ((gM P D Cm Sm ctl0).run O f2 (retS c s (g x).1 (cnt r + (g x).2.2.length))
        (merge c.base c.Sp mem (g x).2.1)).support) :
    (gM P D Cm Sm ctl0).run O (1 + (f + 1 + f2)) r mem =
      μ.bind fun x => ((gM P D Cm Sm ctl0).run O f2 (retS c s (g x).1 (cnt r + (g x).2.2.length))
        (merge c.base c.Sp mem (g x).2.1)).map (Machine.appendOut (relT c.base (g x).2.2)) := by
  have hcl := cnt_lt r
  rw [run_enter O _ r mem s hPr hc hD]
  have hP1 : P (setCnt s (cnt r)) = some c := (hP _ _ (hiEq_setCnt s _)).trans hPs
  have hrd : rd h960 (setCnt s (cnt r)) = ri0 := by rw [rd_setCnt, hs]
  have := run_call_map P (fun r => guardOp D Cm Sm r (ctl0 r)) O hP c hC f f2 (setCnt s (cnt r))
    mem hP1 μ g (by rw [hrd]; exact he) (fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hg x hx
      exact ⟨h1, by rw [cnt_setCnt _ _ hcl]; exact h2, by rw [post_setCnt c s _ hcl]; exact h3⟩)
  simp only [post_setCnt c s _ hcl] at this
  exact this
end gen
end CombX.SetCall
end
section
set_option autoImplicit false
namespace CombX.Look
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall OblivRAMLib2.SecX SmallX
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
theorem pcv_setPc (r : Regs w 990) {k : ℕ} (hk : k < 65536) : pcv (setPc r k) = k := by
  unfold pcv setPc; rw [Function.update_self]; exact wd_val hw hk
end regs
theorem wd_zero' : wd w 0 = Word.zero w := by ext; simp [wd, Word.ofNat, Word.zero]
theorem ext_hi (r : Regs w 990) (x : Regs w 960) (i : Fin (990 + 3)) (hi : 963 ≤ i.val) :
    ext r x i = r i := by
  simp only [ext]; rw [dif_neg (by omega)]
theorem ext_lo (r : Regs w 990) (x : Regs w 960) (i : Fin (990 + 3)) (hi : i.val < 963) :
    ext r x i = x ⟨i.val, hi⟩ := by
  simp only [ext]; rw [dif_pos hi]
theorem setCnt_hi (r : Regs w 990) (k : ℕ) (i : Fin (990 + 3)) (hi : 965 ≤ i.val) :
    setCnt r k i = r i := hiEq_setCnt r k i hi
theorem setCnt_lo (r : Regs w 990) (k : ℕ) (i : Fin (990 + 3)) (hi : i.val < 963) :
    setCnt r k i = r i := by
  unfold setCnt
  rw [Function.update_of_ne, Function.update_of_ne]
  · intro e; subst e; simp [iLo] at hi
  · intro e; subst e; simp [iHi] at hi
theorem pcv_ext (r : Regs w 990) (x : Regs w 960) : pcv (ext r x) = pcv r := by
  unfold pcv; rw [ext_hi r x pcR (by simp [pcR])]
theorem pcv_setCnt (r : Regs w 990) (k : ℕ) : pcv (setCnt r k) = pcv r := by
  unfold pcv; rw [setCnt_hi r k pcR (by simp [pcR])]
theorem cnt_update (r : Regs w 990) (i : Fin (990 + 3)) (hi : i.val < 963 ∨ 965 ≤ i.val)
    (v : Word w) : cnt (Function.update r i v) = cnt r := by
  unfold cnt
  rw [Function.update_of_ne, Function.update_of_ne]
  · intro e; subst e; simp [iLo] at hi
  · intro e; subst e; simp [iHi] at hi
theorem cnt_setPc (r : Regs w 990) (k : ℕ) : cnt (setPc r k) = cnt r :=
  cnt_update r pcR (Or.inr (by simp [pcR])) _
theorem gstep {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
    {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (r : Regs w 990) (h : P r = none) :
    (gM P D Cm Sm ctl0).step r = guardOp D Cm Sm r (ctl0 r) := by
  unfold gM; exact callM_step_ctl _ _ r h
section calls
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w)
theorem some_mem_uniform_map {α β : Type} [Fintype α] [Nonempty α] (g : α → β) (a : α) :
    g a ∈ ((PMF.uniformOfFintype α).map g).support := by
  rw [PMF.support_map]; exact ⟨a, PMF.mem_support_uniformOfFintype a, rfl⟩
theorem callX (c : CallS w) {n j f : ℕ} {H : Oracle w → Word w → Fin (2 ^ j) × Fin (2 ^ j)}
    {Rep : Oracle w → (Fin n → Elem w) → Regs w 960 → Mem w → Prop}
    {te : Trace} {LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace}
    (S : LkX c.M f j H Rep te LT) (hP : CtlDep P) (hC : c.C < 2 ^ w * 2 ^ w)
    (f2 : ℕ) (y : Regs w 990) (mem : Mem w) (hy : P y = some c) (fl : Bool) (kk cw : Word w)
    (hcw : cw = Word.ofNat w 1 ∨ cw = Word.ofNat w 2)
    (hcmd : rd h960 y = setIn (fun _ => Word.zero w)
      (if fl then lookupCmd none else ![Word.ofNat w 1, kk, cw]))
    (X : Fin n → Elem w) (hR : Rep O X (fun _ => Word.zero w) (view c.base c.Sp mem))
    (ha : ∀ b, ∀ e ∈ LT b, e.2 < c.Sp) (hb : ∀ b, cnt y + (LT b).length ≤ c.C)
    (hn : ∀ b r' m', Rep O (if fl then X else unvisited X [some kk]) r' m' →
      none ∉ ((gM P D Cm Sm ctl0).run O f2 (post c y r' (LT b).length)
        (merge c.base c.Sp mem m')).support) :
    ∃ G : Fin (2 ^ j) × Fin (2 ^ j) → Regs w 960 × Mem w,
      (∀ b, answer (G b).1 = (if fl then none else idealAnswer X (some kk)) ∧
        Rep O (if fl then X else unvisited X [some kk]) (G b).1 (G b).2 ∧
        view c.base c.Sp (merge c.base c.Sp mem (G b).2) = (G b).2) ∧
      (gM P D Cm Sm ctl0).run O (f + 1 + f2) y mem =
        (lawU fl (H O kk)).bind fun b =>
          ((gM P D Cm Sm ctl0).run O f2 (post c y (G b).1 (LT b).length)
            (merge c.base c.Sp mem (G b).2)).map (Machine.appendOut (relT c.base (LT b))) := by
  cases fl with
  | false =>
    simp only [Bool.false_eq_true, if_false] at hcmd hn ⊢
    obtain ⟨r', m', hrun, hans, hR'⟩ := S.lookup O X _ _ kk cw hcw hR
    refine ⟨fun _ => (r', m'), fun _ => ⟨hans, hR', ?_⟩, ?_⟩
    · exact view_merge_run c.M O f c.base c.Sp mem (rd h960 y) r' m' (LT (H O kk))
        (by rw [hcmd, hrun]; simp) (ha _)
    · have := run_call_pure P (fun r => guardOp D Cm Sm r (ctl0 r)) O hP c hC f f2 y mem hy r' m'
        (LT (H O kk)) (by rw [hcmd]; exact hrun) (ha _) (hb _) (hn _ r' m' hR')
      rw [lawU, if_neg (by simp), PMF.pure_bind]
      exact this
  | true =>
    simp only [if_true] at hcmd hn ⊢
    obtain ⟨g, hrun, hg⟩ := S.lookupNone O X _ _ hR
    refine ⟨g, fun b => ⟨(hg b).1, (hg b).2, ?_⟩, ?_⟩
    · exact view_merge_run c.M O f c.base c.Sp mem (rd h960 y) (g b).1 (g b).2 (LT b)
        (by rw [hcmd, hrun]; exact some_mem_uniform_map _ b) (ha b)
    · have := run_call_map P (fun r => guardOp D Cm Sm r (ctl0 r)) O hP c hC f f2 y mem hy
        (PMF.uniformOfFintype _) (fun b => ((g b).1, (g b).2, LT b)) (by rw [hcmd]; exact hrun)
        (fun b _ => ⟨ha b, hb b, hn b _ _ (hg b).2⟩)
      rw [lawU, if_pos rfl]
      exact this
theorem callB2 (c : CallS w) {n f j m₁ L : ℕ} {H : Oracle w → Word w → Bins j}
    {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁] {act : Equiv.Perm (Fin n) → Equiv.Perm Λ₁}
    {lay : (Fin n → Option (Bins j)) → Λ₁ → Fin L → Option (Fin n)}
    {stp : (Fin n → Option (Bins j)) → Λ₁ → Fin m₁ → Option (Fin n)}
    {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
    {θ' : (Fin L → Bool) → Z → Fin n → Option (Fin L)}
    {Rep : Oracle w → (Fin L → Option (Fin n)) → (Fin n → Elem w) → Regs w 960 → Mem w → Prop}
    {Good : Oracle w → (Fin n → Elem w) → Prop} {te : Trace} {LT : Bins j → Trace}
    (S : CombX.SpecB2 c.M f j m₁ L H Λ₁ act lay stp ν Z κE θ' Rep Good te LT)
    (hP : CtlDep P) (hC : c.C < 2 ^ w * 2 ^ w)
    (f2 : ℕ) (y : Regs w 990) (mem : Mem w) (hy : P y = some c) (fl : Bool) (kk : Word w)
    (hcmd : rd h960 y = setIn (fun _ => Word.zero w)
      (if fl then lookupCmd none else lookupCmd (some kk)))
    (ℓ : Fin L → Option (Fin n)) (X : Fin n → Elem w)
    (hR : Rep O ℓ X (fun _ => Word.zero w) (view c.base c.Sp mem))
    (ha : ∀ b, ∀ e ∈ LT b, e.2 < c.Sp) (hb : ∀ b, cnt y + (LT b).length ≤ c.C)
    (hn : ∀ b r' m', Rep O ℓ (if fl then X else unvisited X [some kk]) r' m' →
      none ∉ ((gM P D Cm Sm ctl0).run O f2 (post c y r' (LT b).length)
        (merge c.base c.Sp mem m')).support) :
    ∃ G : Bins j → Regs w 960 × Mem w,
      (∀ b, answer (G b).1 = (if fl then none else idealAnswer X (some kk)) ∧
        Rep O ℓ (if fl then X else unvisited X [some kk]) (G b).1 (G b).2 ∧
        view c.base c.Sp (merge c.base c.Sp mem (G b).2) = (G b).2) ∧
      (gM P D Cm Sm ctl0).run O (f + 1 + f2) y mem =
        (lawU fl (H O kk)).bind fun b =>
          ((gM P D Cm Sm ctl0).run O f2 (post c y (G b).1 (LT b).length)
            (merge c.base c.Sp mem (G b).2)).map (Machine.appendOut (relT c.base (LT b))) := by
  cases fl with
  | false =>
    simp only [Bool.false_eq_true, if_false] at hcmd hn ⊢
    obtain ⟨r', m', hrun, hans, hR'⟩ := S.lookup O ℓ X _ _ kk hR
    refine ⟨fun _ => (r', m'), fun _ => ⟨hans, hR', ?_⟩, ?_⟩
    · exact view_merge_run c.M O f c.base c.Sp mem (rd h960 y) r' m' (LT (H O kk))
        (by rw [hcmd, hrun]; simp) (ha _)
    · have := run_call_pure P (fun r => guardOp D Cm Sm r (ctl0 r)) O hP c hC f f2 y mem hy r' m'
        (LT (H O kk)) (by rw [hcmd]; exact hrun) (ha _) (hb _) (hn _ r' m' hR')
      rw [lawU, if_neg (by simp), PMF.pure_bind]
      exact this
  | true =>
    simp only [if_true] at hcmd hn ⊢
    obtain ⟨g, hrun, hg⟩ := S.lookupNone O ℓ X _ _ hR
    refine ⟨g, fun b => ⟨(hg b).1, (hg b).2, ?_⟩, ?_⟩
    · exact view_merge_run c.M O f c.base c.Sp mem (rd h960 y) (g b).1 (g b).2 (LT b)
        (by rw [hcmd, hrun]; exact some_mem_uniform_map _ b) (ha b)
    · have := run_call_map P (fun r => guardOp D Cm Sm r (ctl0 r)) O hP c hC f f2 y mem hy
        (PMF.uniformOfFintype _) (fun b => ((g b).1, (g b).2, LT b)) (by rw [hcmd]; exact hrun)
        (fun b _ => ⟨ha b, hb b, hn b _ _ (hg b).2⟩)
      rw [lawU, if_pos rfl]
      exact this
end calls
theorem dn_fin (hw : 16 ≤ w) (x : Regs w 990) : dn (fin x) = true := by
  simp only [dn, decide_eq_true_eq]
  constructor
  · exact pcv_setPc hw _ (by norm_num)
  · unfold fin setPc; rw [Function.update_of_ne (by decide), Function.update_self]
theorem dn_setCnt (x : Regs w 990) (k : ℕ) : dn (setCnt x k) = dn x := by
  simp only [dn, pcv_setCnt, setCnt_lo x k 2 (by decide)]
section phases
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0)
include h
theorem ph15 (x : Regs w 990) (mem : Mem w) (hx : pcv x = 15) :
    (gM P dn Cm Sm ctl0).run O 2 x mem = PMF.pure (some (setCnt (fin x) 0, mem, [])) := by
  have hw := h.hw
  have hPx : P x = none := by rw [h.pSel x (Or.inr (by omega)) (fun h12 => by omega)]; simp [lookP, hx]
  have hc : ctl0 x = .sample 1 Nat.one_pos (fun _ => fin x) := by
    rw [h.ctl x (by omega)]; simp [lookCtl, hx]
  have hst : (gM P dn Cm Sm ctl0).step x = .sample 1 Nat.one_pos (fun _ => setCnt (fin x) 0) := by
    rw [gstep x hPx, hc]; simp [guardOp, fixS, dn_fin h.hw]
  rw [show 2 = 1 + 1 from rfl, run_succ_skip _ _ _ _ _ hst]
  have hz : dn (setCnt (fin x) 0) = true := by rw [dn_setCnt, dn_fin h.hw]
  have hPz : P (setCnt (fin x) 0) = none := by
    have h0 : pcv (setCnt (fin x) 0) = 0 := by
      rw [pcv_setCnt]; exact pcv_setPc hw _ (by norm_num)
    rw [h.pSel _ (Or.inl h0) (fun h12 => by omega)]; simp [lookP, h0]
  rw [run_succ_halt _ _ _ _ _ (by rw [gstep _ hPz, h.halt _ hz]; rfl)]
end phases
def finC (p : LkP w) (x : Regs w 990) (rC : Regs w 960) (k : ℕ) : Regs w 990 :=
  setCnt (fin (post (combC p) (setCnt (s14 x) (cnt x)) rC k)) 0
theorem pcv_post_ret (hw : 16 ≤ w) (y : Regs w 990) (ri : Regs w 960) (k : ℕ) (j : ℕ)
    (hj : j < 65536) : pcv (setPc (setCnt (ext y ri) k) j) = j := pcv_setPc hw _ hj
theorem rd_s14 (x : Regs w 990) :
    rd h960 (setCnt (s14 x) (cnt x)) =
      setIn (fun _ => Word.zero w) (combCmd (x kR) (x cR) (x pFR)) := by
  rw [rd_setCnt]
  unfold s14 setPc
  rw [rd_update_hi _ _ (by simp [pcR]), win, rd_ext']
theorem combCmd_eq (k c pf : Word w) :
    combCmd k c pf = (if decide (freshT c pf) then lookupCmd none
      else ![Word.ofNat w 1, k, if c = wd w 3 then wd w 2 else wd w 1]) := by
  unfold combCmd
  by_cases h1 : freshT c pf
  · simp [h1]
  · simp only [h1, if_false, decide_false, Bool.false_eq_true]
    by_cases h2 : c = wd w 3
    · rw [if_pos h2, if_pos h2]; rfl
    · rw [if_neg h2, if_neg h2]; rfl
section phases2
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0)
include h
theorem stepCtl (x : Regs w 990) (hx : pcv x = 11 ∨ pcv x = 13 ∨ pcv x = 15) :
    P x = none ∧ ctl0 x = lookCtl p x := by
  refine ⟨?_, h.ctl x (by omega)⟩
  rw [h.pSel x (Or.inr (by omega)) (fun h12 => by omega)]
  rcases hx with hx | hx | hx <;> simp [lookP, hx]
theorem phC {nC jC fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
    {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
    {teC : Trace}
    {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (x : Regs w 990) (mem : Mem w) (hx : pcv x = 13) (XC : Fin nC → Elem w)
    (hR : RepC O XC (fun _ => Word.zero w) (view p.bC p.SpC mem))
    (ha : ∀ b, ∀ e ∈ LTC b, e.2 < p.SpC) (hb : ∀ b, cnt x + (LTC b).length ≤ p.Cl) :
    ∃ G : Fin (2 ^ jC) × Fin (2 ^ jC) → Regs w 960 × Mem w,
      (∀ b, answer (G b).1 = (if decide (freshT (x cR) (x pFR)) then none
          else idealAnswer XC (some (x kR))) ∧
        RepC O (if decide (freshT (x cR) (x pFR)) then XC else unvisited XC [some (x kR)])
          (G b).1 (G b).2 ∧
        view p.bC p.SpC (merge p.bC p.SpC mem (G b).2) = (G b).2) ∧
      (gM P dn Cm Sm ctl0).run O (1 + (fC + 1 + 2)) x mem =
        (lawU (decide (freshT (x cR) (x pFR))) (HC O (x kR))).bind fun b =>
          PMF.pure (some (finC p x (G b).1 (LTC b).length, merge p.bC p.SpC mem (G b).2,
            relT p.bC (LTC b))) := by
  have hw := h.hw
  obtain ⟨hPx, hc0⟩ := stepCtl h x (Or.inr (Or.inl hx))
  have hc : ctl0 x = .sample 1 Nat.one_pos (fun _ => s14 x) := by rw [hc0]; simp [lookCtl, hx]
  have h14 : pcv (s14 x) = 14 := pcv_setPc hw _ (by norm_num)
  have hD : dn (s14 x) = false := by simp [dn, h14]
  rw [run_enter O _ x mem (s14 x) hPx hc hD]
  set y := setCnt (s14 x) (cnt x) with hy_def
  have hpy : pcv y = 14 := by rw [hy_def, pcv_setCnt, h14]
  have hPy : P y = some (combC p) := by rw [h.pSel y (Or.inr (by omega)) (fun h12 => by omega)]; simp [lookP, hpy]
  have hcy : cnt y = cnt x := cnt_setCnt _ _ (cnt_lt x)
  have hcmd := rd_s14 x
  rw [combCmd_eq] at hcmd
  have hcw : (if x cR = wd w 3 then wd w 2 else wd w 1) = Word.ofNat w 1 ∨
      (if x cR = wd w 3 then wd w 2 else wd w 1) = Word.ofNat w 2 := by
    split_ifs
    · right; rfl
    · left; rfl
  have hfin : ∀ (r' : Regs w 960) (k : ℕ) (m' : Mem w),
      (gM P dn Cm Sm ctl0).run O 2 (post (combC p) y r' k) m' =
        PMF.pure (some (setCnt (fin (post (combC p) y r' k)) 0, m', [])) := fun r' k m' =>
    ph15 O h _ m' (pcv_post_ret hw _ _ _ 15 (by norm_num))
  obtain ⟨G, hG, hrun⟩ := callX O (combC p) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) SC
    h.ctlDep h.clw 2 y mem hPy (decide (freshT (x cR) (x pFR))) (x kR) _ hcw hcmd XC hR ha
    (fun b => by rw [hcy]; exact hb b)
    (fun b r' m' _ => by rw [hfin]; simp)
  refine ⟨G, hG, ?_⟩
  rw [hrun]
  congr 1
  funext b
  rw [hfin, PMF.pure_map]
  simp [Machine.appendOut, finC, y]; rfl
end phases2
theorem none_not_mem_bind_pure {α β : Type} (μ : PMF α) (f : α → β) :
    none ∉ (μ.bind fun a => PMF.pure (some (f a))).support := by
  simp [PMF.support_bind]
theorem ctlReg_post (y : Regs w 990) (ri : Regs w 960) (k j : ℕ) (i : Fin (990 + 3))
    (hi : 965 ≤ i.val) (hpc : i ≠ pcR) : setPc (setCnt (ext y ri) k) j i = y i := by
  unfold setPc
  rw [Function.update_of_ne hpc, setCnt_hi _ _ _ hi, ext_hi _ _ _ (by omega)]
theorem cnt_post_ret (y : Regs w 990) (ri : Regs w 960) (k j : ℕ) (hk : k < 2 ^ w * 2 ^ w) :
    cnt (setPc (setCnt (ext y ri) k) j) = k := by rw [cnt_setPc, cnt_setCnt _ _ hk]
theorem s12_reg (x : Regs w 990) (u : ℕ) (cmd : Fin 3 → Word w) :
    s12 x u cmd cR = x cR ∧ s12 x u cmd pFR = x 0 ∧ s12 x u cmd kR = x kR ∧
      s12 x u cmd uR = wd w u := by
  unfold s12 setPc rec11 win
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [pcR, cR, pFR, kR, uR, pVR, ext]
theorem rd_s12 (x : Regs w 990) (u : ℕ) (cmd : Fin 3 → Word w) (k : ℕ) :
    rd h960 (setCnt (s12 x u cmd) k) = setIn (fun _ => Word.zero w) cmd := by
  rw [rd_setCnt]
  unfold s12 setPc
  rw [rd_update_hi _ _ (by simp [pcR]), rd_update_hi _ _ (by simp [uR]), win, rd_ext']
section phases3
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0)
variable {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC m₁C fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodC : Oracle w → (Fin nC → Elem w) → Prop}
  {StC : Oracle w → (Fin nC → Elem w) → Finset (Fin nC)} {tbC teC : Trace}
  {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
def x13 (p : LkP w) (x : Regs w 990) (u : ℕ) (cmd : Fin 3 → Word w) (rB : Regs w 960) (k : ℕ) :
    Regs w 990 :=
  post (binC p u) (setCnt (s12 x u cmd) (cnt x)) rB k
include h
theorem phB_at (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (x : Regs w 990) (mem : Mem w) (hx : pcv x = 11) (u : Fin p.B) (fl : Bool)
    (hfl : fl = decide (freshT (x cR) (x 0)))
    (ℓ : Fin LB → Option (Fin nB)) (X : Fin nB → Elem w) (XC : Fin nC → Elem w)
    (hRB : RepB O ℓ X (fun _ => Word.zero w) (view (p.bB + u * p.SpB) p.SpB mem))
    (hRC : RepC O XC (fun _ => Word.zero w) (view p.bC p.SpC mem))
    (hlay : p.bB + p.B * p.SpB ≤ p.bC)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ b c, cnt x + (LTB b).length + (LTC c).length ≤ p.Cl) :
    ∃ (GB : Bins jB → Regs w 960 × Mem w)
      (GC : Bins jB → Fin (2 ^ jC) × Fin (2 ^ jC) → Regs w 960 × Mem w),
      (∀ b, answer (GB b).1 = (if fl then none else idealAnswer X (some (x kR))) ∧
        RepB O ℓ (if fl then X else unvisited X [some (x kR)]) (fun _ => Word.zero w) (GB b).2 ∧
        view (p.bB + u * p.SpB) p.SpB (merge (p.bB + u * p.SpB) p.SpB mem (GB b).2) = (GB b).2) ∧
      (∀ b c, answer (GC b c).1 = (if fl then none else idealAnswer XC (some (x kR))) ∧
        RepC O (if fl then XC else unvisited XC [some (x kR)]) (GC b c).1 (GC b c).2 ∧
        view p.bC p.SpC (merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB mem (GB b).2)
          (GC b c).2) = (GC b c).2) ∧
      (gM P dn Cm Sm ctl0).run O (fB + 1 + (1 + (fC + 1 + 2)))
          (setCnt (s12 x u (if fl then lookupCmd none else lookupCmd (some (x kR)))) (cnt x)) mem =
        (lawU fl (HB O (x kR))).bind fun b => (lawU fl (HC O (x kR))).bind fun c =>
          PMF.pure (some (finC p (x13 p x u (if fl then lookupCmd none else lookupCmd (some (x kR)))
              (GB b).1 (LTB b).length) (GC b c).1 (LTC c).length,
            merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB mem (GB b).2) (GC b c).2,
            relT (p.bB + u * p.SpB) (LTB b) ++ relT p.bC (LTC c))) := by
  have hw := h.hw
  set cmd := (if fl then lookupCmd none else lookupCmd (some (x kR))) with hcmd_def
  set y := setCnt (s12 x u cmd) (cnt x) with hy_def
  have hpy : pcv y = 12 := by rw [hy_def, pcv_setCnt]; exact pcv_setPc hw _ (by norm_num)
  obtain ⟨r1, r2, r3, r4⟩ := s12_reg x u cmd
  have huv : (y uR).val = u.val := by
    rw [hy_def, setCnt_hi _ _ _ (by simp [uR]), r4]
    exact Nat.mod_eq_of_lt (lt_trans u.isLt h.hBw)
  have hPy : P y = some (binC p u) := by
    rw [h.pSel y (Or.inr (by omega)) (fun _ => by rw [huv]; exact u.isLt)]; simp [lookP, hpy, huv]
  have hcy : cnt y = cnt x := cnt_setCnt _ _ (cnt_lt x)
  have hcmd : rd h960 y = setIn (fun _ => Word.zero w)
      (if fl then lookupCmd none else lookupCmd (some (x kR))) := rd_s12 x u cmd _
  have hdisj : p.bB + u * p.SpB + p.SpB ≤ p.bC := by
    have : (u.val + 1) * p.SpB ≤ p.B * p.SpB := Nat.mul_le_mul_right _ u.isLt
    rw [Nat.add_mul, one_mul] at this; omega
  have hC13 : ∀ (r' : Regs w 960) (b : Bins jB) (m' : Mem w),
      ∃ GCb : Fin (2 ^ jC) × Fin (2 ^ jC) → Regs w 960 × Mem w,
        (∀ c, answer (GCb c).1 = (if fl then none else idealAnswer XC (some (x kR))) ∧
          RepC O (if fl then XC else unvisited XC [some (x kR)]) (GCb c).1 (GCb c).2 ∧
          view p.bC p.SpC (merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB mem m') (GCb c).2) =
            (GCb c).2) ∧
        (gM P dn Cm Sm ctl0).run O (1 + (fC + 1 + 2)) (x13 p x u cmd r' (LTB b).length)
            (merge (p.bB + u * p.SpB) p.SpB mem m') =
          (lawU fl (HC O (x kR))).bind fun c =>
            PMF.pure (some (finC p (x13 p x u cmd r' (LTB b).length) (GCb c).1 (LTC c).length,
              merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB mem m') (GCb c).2,
              relT p.bC (LTC c))) := by
    intro r' b m'
    set z := x13 p x u cmd r' (LTB b).length with hz
    have hKb : cnt y + (LTB b).length < 2 ^ w * 2 ^ w := by
      rw [hcy]; exact lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (hb b (Classical.arbitrary _)))
        h.clw
    have hzp : pcv z = 13 := by
      rw [hz]; exact pcv_setPc hw _ (by norm_num)
    have hzc : cnt z = cnt x + (LTB b).length := by
      rw [hz, x13, ← hy_def]; unfold post binC; dsimp only
      rw [cnt_post_ret _ _ _ _ hKb, hcy]
    have hzR : ∀ i : Fin (990 + 3), 965 ≤ i.val → i ≠ pcR → z i = y i := fun i hi hpc => by
      rw [hz, x13, ← hy_def]; unfold post binC; dsimp only; exact ctlReg_post _ _ _ _ i hi hpc
    have zc : z cR = x cR := by rw [hzR cR (by simp [cR]) (by decide), hy_def,
      setCnt_hi _ _ _ (by simp [cR]), r1]
    have zp : z pFR = x 0 := by rw [hzR pFR (by simp [pFR]) (by decide), hy_def,
      setCnt_hi _ _ _ (by simp [pFR]), r2]
    have zk : z kR = x kR := by rw [hzR kR (by simp [kR]) (by decide), hy_def,
      setCnt_hi _ _ _ (by simp [kR]), r3]
    have hRC' : RepC O XC (fun _ => Word.zero w)
        (view p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB mem m')) := by
      rw [view_merge_disj _ _ _ _ (Or.inr hdisj)]; exact hRC
    obtain ⟨G, hG, hrun⟩ := phC O h SC z _ hzp XC hRC' haC (fun c => by
      rw [hzc]; exact hb b c)
    rw [zc, zp, zk, ← hfl] at hG hrun
    exact ⟨G, hG, hrun⟩
  choose GC hGC hrunC using hC13
  obtain ⟨GB, hGB, hrunB⟩ := callB2 O (binC p u) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) SB
    h.ctlDep h.clw (1 + (fC + 1 + 2)) y mem hPy fl (x kR) hcmd ℓ X hRB haB
    (fun b => by rw [hcy]; exact le_trans (Nat.le_add_right _ _) (hb b (Classical.arbitrary _)))
    (fun b r' m' _ => by
      have := hrunC r' b m'
      simp only [x13, ← hy_def] at this
      simp only [binC] at this ⊢
      rw [this]; exact none_not_mem_bind_pure _ _)
  refine ⟨GB, fun b => GC (GB b).1 b (GB b).2, fun b => ⟨(hGB b).1, hB0 _ _ _ _ (hGB b).2.1,
    (hGB b).2.2⟩, fun b c => hGC (GB b).1 b (GB b).2 c, ?_⟩
  rw [hrunB]
  congr 1
  funext b
  have := hrunC (GB b).1 b (GB b).2
  simp only [x13, ← hy_def] at this
  simp only [binC] at this ⊢
  rw [this, PMF.map_bind]
  congr 1
  funext c
  rw [PMF.pure_map]
  simp [Machine.appendOut, x13, ← hy_def, binC]
theorem phB (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (x : Regs w 990) (mem : Mem w) (hx : pcv x = 11)
    (ℓ : Fin p.B → Fin LB → Option (Fin nB)) (X : Fin p.B → Fin nB → Elem w) (XC : Fin nC → Elem w)
    (hRB : ∀ u : Fin p.B, RepB O (ℓ u) (X u) (fun _ => Word.zero w)
      (view (p.bB + u * p.SpB) p.SpB mem))
    (hRC : RepC O XC (fun _ => Word.zero w) (view p.bC p.SpC mem))
    (hlay : p.bB + p.B * p.SpB ≤ p.bC)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ b c, cnt x + (LTB b).length + (LTC c).length ≤ p.Cl) :
    ∃ (GB : Fin p.B → Bins jB → Regs w 960 × Mem w)
      (GC : Fin p.B → Bins jB → Fin (2 ^ jC) × Fin (2 ^ jC) → Regs w 960 × Mem w),
      (∀ u b, answer (GB u b).1 = (if decide (freshT (x cR) (x 0)) then none
          else idealAnswer (X u) (some (x kR))) ∧
        RepB O (ℓ u) (if decide (freshT (x cR) (x 0)) then X u else unvisited (X u) [some (x kR)])
          (fun _ => Word.zero w) (GB u b).2 ∧
        view (p.bB + u * p.SpB) p.SpB (merge (p.bB + u * p.SpB) p.SpB mem (GB u b).2) =
          (GB u b).2) ∧
      (∀ u b c, answer (GC u b c).1 = (if decide (freshT (x cR) (x 0)) then none
          else idealAnswer XC (some (x kR))) ∧
        RepC O (if decide (freshT (x cR) (x 0)) then XC else unvisited XC [some (x kR)])
          (GC u b c).1 (GC u b c).2 ∧
        view p.bC p.SpC (merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB mem (GB u b).2)
          (GC u b c).2) = (GC u b c).2) ∧
      (gM P dn Cm Sm ctl0).run O (1 + (fB + 1 + (1 + (fC + 1 + 2)))) x mem =
        (lawU (decide (freshT (x cR) (x 0))) (ukey p O (x kR))).bind fun u =>
        (lawU (decide (freshT (x cR) (x 0))) (HB O (x kR))).bind fun b =>
        (lawU (decide (freshT (x cR) (x 0))) (HC O (x kR))).bind fun c =>
          PMF.pure (some (finC p (x13 p x u (if decide (freshT (x cR) (x 0)) then lookupCmd none
                else lookupCmd (some (x kR))) (GB u b).1 (LTB b).length) (GC u b c).1 (LTC c).length,
            merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB mem (GB u b).2) (GC u b c).2,
            relT (p.bB + u * p.SpB) (LTB b) ++ relT p.bC (LTC c))) := by
  have hw := h.hw
  set fl := decide (freshT (x cR) (x 0)) with hfl
  have hat := fun u => phB_at (Cm := Cm) (Sm := Sm) O h SB SC hB0 x mem hx u fl hfl (ℓ u) (X u) XC (hRB u) hRC hlay haB
    haC hb
  choose GB GC hGB hGC hrun using hat
  refine ⟨GB, GC, hGB, hGC, ?_⟩
  obtain ⟨hPx, hc0⟩ := stepCtl h x (Or.inl hx)
  have h12 : ∀ u cmd, dn (s12 x u cmd) = false := fun u cmd => by
    simp [dn, s12, pcv_setPc hw _ (show 12 < 65536 by norm_num)]
  rw [Nat.add_comm 1]
  cases hf : fl with
  | true =>
    have hft : freshT (x cR) (x 0) := by rw [hfl] at hf; simpa using hf
    have hc : ctl0 x = .sample p.B p.hB (fun u => s12 x u.val (lookupCmd none)) := by
      rw [hc0]; simp [lookCtl, hx, hft]
    have hst : (gM P dn Cm Sm ctl0).step x =
        .sample p.B p.hB (fun u => setCnt (s12 x u.val (lookupCmd none)) (cnt x)) := by
      rw [gstep x hPx, hc]; simp [guardOp, fixS, h12]
    rw [run_succ_sample _ _ _ _ _ hst, lawU, if_pos rfl]
    congr 1
    funext u
    have := hrun u
    rw [hf] at this
    simp only [if_true] at this
    exact this
  | false =>
    have hft : ¬ freshT (x cR) (x 0) := by rw [hfl] at hf; simpa using hf
    have hc : ctl0 x = .query ![x kR, wd w p.dom, wd w p.tau]
        (fun v => s12 x (v.val % p.B) (lookupCmd (some (x kR)))) := by
      rw [hc0]; simp [lookCtl, hx, hft]
    have hst : (gM P dn Cm Sm ctl0).step x = .query ![x kR, wd w p.dom, wd w p.tau]
        (fun v => setCnt (s12 x (v.val % p.B) (lookupCmd (some (x kR)))) (cnt x)) := by
      rw [gstep x hPx, hc]; simp [guardOp, fixS, h12]
    rw [run_succ_query _ _ _ _ _ hst, lawU, if_neg (by simp), PMF.pure_bind]
    have := hrun (ukey p O (x kR))
    rw [hf] at this
    simp only [Bool.false_eq_true, if_false] at this
    exact this
end phases3
theorem post_lo (c : CallS w) (y : Regs w 990) (ri : Regs w 960) (k : ℕ) (j : ℕ)
    (hc : c.ret = fun r => setPc r j) (i : Fin (990 + 3)) (hi : i.val < 963) :
    post c y ri k i = ri ⟨i.val, hi⟩ := by
  unfold post; rw [hc]; dsimp only; unfold setPc
  rw [Function.update_of_ne (by intro e; subst e; simp [pcR] at hi), setCnt_lo _ _ _ hi,
    ext_lo _ _ _ hi]
theorem post_hi (c : CallS w) (y : Regs w 990) (ri : Regs w 960) (k : ℕ) (j : ℕ)
    (hc : c.ret = fun r => setPc r j) (i : Fin (990 + 3)) (hi : 965 ≤ i.val) (hpc : i ≠ pcR) :
    post c y ri k i = y i := by
  unfold post; rw [hc]; exact ctlReg_post _ _ _ _ i hi hpc
theorem answer_finC (p : LkP w) (x : Regs w 990) (rC : Regs w 960) (k : ℕ) :
    answer (finC p x rC k) = ansL (if x pFR = wd w 1 then some (x pVR) else none)
      (if x 0 = wd w 1 then some (x 1) else none) (answer rC) := by
  set z := post (combC p) (setCnt (s14 x) (cnt x)) rC k with hz
  have zr : ∀ i : Fin (990 + 3), 965 ≤ i.val → i ≠ pcR → z i = (rec13 x) i := fun i hi hpc => by
    rw [hz, post_hi _ _ _ _ 15 rfl i hi hpc, setCnt_hi _ _ _ hi]
    unfold s14 setPc win
    rw [Function.update_of_ne hpc, ext_hi _ _ _ (by omega)]
  have z0 : z 0 = rC 0 := by rw [hz, post_lo _ _ _ _ 15 rfl 0 (by decide)]; rfl
  have z1 : z 1 = rC 1 := by rw [hz, post_lo _ _ _ _ 15 rfl 1 (by decide)]; rfl
  have zpF : z pFR = x pFR := by
    rw [zr pFR (by simp [pFR]) (by decide)]; unfold rec13; simp [Function.update_apply, pFR, bFR, bVR]
  have zpV : z pVR = x pVR := by
    rw [zr pVR (by simp [pVR]) (by decide)]; unfold rec13; simp [Function.update_apply, pVR, bFR, bVR]
  have zbF : z bFR = x 0 := by
    rw [zr bFR (by simp [bFR]) (by decide)]; unfold rec13; simp [Function.update_apply, bFR, bVR]
  have zbV : z bVR = x 1 := by
    rw [zr bVR (by simp [bVR]) (by decide)]; unfold rec13; simp [Function.update_apply, bVR]
  have f0 : finC p x rC k 0 = ans0 z := by
    unfold finC; rw [setCnt_lo _ _ _ (by decide), ← hz]; unfold fin setPc
    simp [Function.update_apply, pcR]
  have f1 : finC p x rC k 1 = ans1 z := by
    unfold finC; rw [setCnt_lo _ _ _ (by decide), ← hz]; unfold fin setPc
    simp [Function.update_apply, pcR]
  unfold answer
  rw [f0, f1]
  unfold ans0 ans1
  rw [zpF, zpV, zbF, zbV, z0, z1]
  by_cases h1 : x pFR = wd w 1
  · simp only [wd] at h1 ⊢; simp [h1, ansL]
  · by_cases h2 : x 0 = wd w 1
    · simp only [wd] at h1 h2 ⊢; simp [h1, h2, ansL]
    · simp only [wd] at h1 h2 ⊢; simp [h1, h2, ansL]
theorem finC_state (hw : 16 ≤ w) (p : LkP w) (x : Regs w 990) (rC : Regs w 960) (k : ℕ) :
    pcv (finC p x rC k) = 0 ∧ cnt (finC p x rC k) = 0 ∧ dn (finC p x rC k) = true := by
  unfold finC
  refine ⟨?_, cnt_setCnt _ _ (Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w)), ?_⟩
  · rw [pcv_setCnt]; exact pcv_setPc hw _ (by norm_num)
  · rw [dn_setCnt, dn_fin hw]
theorem x13_reg (p : LkP w) (x : Regs w 990) (u : ℕ) (cmd : Fin 3 → Word w) (rB : Regs w 960)
    (k : ℕ) : x13 p x u cmd rB k pFR = x 0 ∧ x13 p x u cmd rB k pVR = x 1 ∧
      x13 p x u cmd rB k 0 = rB 0 ∧ x13 p x u cmd rB k 1 = rB 1 := by
  unfold x13
  refine ⟨?_, ?_, post_lo _ _ _ _ 13 rfl 0 (by decide), post_lo _ _ _ _ 13 rfl 1 (by decide)⟩
  · rw [post_hi _ _ _ _ 13 rfl pFR (by simp [pFR]) (by decide), setCnt_hi _ _ _ (by simp [pFR])]
    unfold s12 setPc win rec11
    simp [Function.update_apply, pFR, pcR, uR, pVR, ext]
  · rw [post_hi _ _ _ _ 13 rfl pVR (by simp [pVR]) (by decide), setCnt_hi _ _ _ (by simp [pVR])]
    unfold s12 setPc win rec11
    simp [Function.update_apply, pFR, pcR, uR, pVR, ext]
theorem pileCmd_eq (k c : Word w) :
    pileCmd k c = (if decide (c = Word.zero w) then lookupCmd none
      else ![Word.ofNat w 1, k, if c = wd w 2 then wd w 2 else wd w 1]) := by
  unfold pileCmd
  by_cases h1 : c = Word.zero w
  · simp [h1]
  · simp only [h1, if_false, decide_false, Bool.false_eq_true]
    by_cases h2 : c = wd w 2
    · rw [if_pos h2, if_pos h2]; rfl
    · rw [if_neg h2, if_neg h2]; rfl
theorem rd_s1 (s : Regs w 990) (k : ℕ) :
    rd h960 (setCnt (s1 s) k) = setIn (fun _ => Word.zero w) (pileCmd (s 1) (s 2)) := by
  rw [rd_setCnt]
  unfold s1 setPc
  rw [rd_update_hi _ _ (by simp [pcR]), rd_update_hi _ _ (by simp [cR]),
    rd_update_hi _ _ (by simp [kR]), win, rd_ext']
theorem s1_reg (s : Regs w 990) : s1 s kR = s 1 ∧ s1 s cR = s 2 := by
  unfold s1 setPc
  constructor <;> simp [Function.update_apply, kR, cR, pcR]
def x11 (p : LkP w) (s : Regs w 990) (rP : Regs w 960) (k : ℕ) : Regs w 990 :=
  post (pileC p) (setCnt (s1 s) (cnt s)) rP k
theorem x11_reg (p : LkP w) (s : Regs w 990) (rP : Regs w 960) (k : ℕ) :
    x11 p s rP k cR = s 2 ∧ x11 p s rP k kR = s 1 ∧ x11 p s rP k 0 = rP 0 ∧
      x11 p s rP k 1 = rP 1 := by
  obtain ⟨e1, e2⟩ := s1_reg s
  unfold x11
  refine ⟨?_, ?_, post_lo _ _ _ _ 11 rfl 0 (by decide), post_lo _ _ _ _ 11 rfl 1 (by decide)⟩
  · rw [post_hi _ _ _ _ 11 rfl cR (by simp [cR]) (by decide), setCnt_hi _ _ _ (by simp [cR]), e2]
  · rw [post_hi _ _ _ _ 11 rfl kR (by simp [kR]) (by decide), setCnt_hi _ _ _ (by simp [kR]), e1]
theorem answer_isSome_iff (r : Regs w 960) : (answer r).isSome = true ↔ r 0 = wd w 1 := by
  unfold answer; split_ifs with h <;> simp [h, wd]
section phases4
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0)
variable {nP jP m₁P fP : ℕ} {HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)}
  {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodP : Oracle w → (Fin nP → Elem w) → Prop}
  {StP : Oracle w → (Fin nP → Elem w) → Finset (Fin nP)} {tbP teP : Trace}
  {LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC m₁C fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodC : Oracle w → (Fin nC → Elem w) → Prop}
  {StC : Oracle w → (Fin nC → Elem w) → Finset (Fin nC)} {tbC teC : Trace}
  {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
include h
theorem lookup_run (SP : LkX p.MP fP jP HP RepP teP LTP)
    (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (s : Regs w 990) (mem : Mem w) (hs0 : pcv s = 0) (hsd : dn s = false) (hs1 : s 0 = wd w 1)
    (XP : Fin nP → Elem w) (ℓ : Fin p.B → Fin LB → Option (Fin nB))
    (X : Fin p.B → Fin nB → Elem w) (XC : Fin nC → Elem w)
    (hRP : RepP O XP (fun _ => Word.zero w) (view p.bP p.SpP mem))
    (hRB : ∀ u : Fin p.B, RepB O (ℓ u) (X u) (fun _ => Word.zero w)
      (view (p.bB + u * p.SpB) p.SpB mem))
    (hRC : RepC O XC (fun _ => Word.zero w) (view p.bC p.SpC mem))
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ a b c, cnt s + (LTP a).length + (LTB b).length + (LTC c).length ≤ p.Cl) :
    let flP := decide (s 2 = Word.zero w)
    let aP := if flP then none else idealAnswer XP (some (s 1))
    let fl := decide (s 2 = Word.zero w ∨ s 2 = wd w 2 ∨ aP.isSome = true)
    ∃ (GP : Fin (2 ^ jP) × Fin (2 ^ jP) → Regs w 960 × Mem w)
      (GB : Fin (2 ^ jP) × Fin (2 ^ jP) → Fin p.B → Bins jB → Regs w 960 × Mem w)
      (GC : Fin (2 ^ jP) × Fin (2 ^ jP) → Fin p.B → Bins jB → Fin (2 ^ jC) × Fin (2 ^ jC) →
        Regs w 960 × Mem w)
      (F : Fin (2 ^ jP) × Fin (2 ^ jP) → Fin p.B → Bins jB → Fin (2 ^ jC) × Fin (2 ^ jC) →
        Regs w 990),
      (∀ a, answer (GP a).1 = aP ∧
        RepP O (if flP then XP else unvisited XP [some (s 1)]) (fun _ => Word.zero w) (GP a).2 ∧
        view p.bP p.SpP (merge p.bP p.SpP mem (GP a).2) = (GP a).2) ∧
      (∀ a u b, answer (GB a u b).1 = (if fl then none else idealAnswer (X u) (some (s 1))) ∧
        RepB O (ℓ u) (if fl then X u else unvisited (X u) [some (s 1)])
          (fun _ => Word.zero w) (GB a u b).2 ∧
        view (p.bB + u * p.SpB) p.SpB (merge (p.bB + u * p.SpB) p.SpB
          (merge p.bP p.SpP mem (GP a).2) (GB a u b).2) = (GB a u b).2) ∧
      (∀ a u b c, answer (GC a u b c).1 = (if fl then none else idealAnswer XC (some (s 1))) ∧
        RepC O (if fl then XC else unvisited XC [some (s 1)]) (GC a u b c).1 (GC a u b c).2 ∧
        view p.bC p.SpC (merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB
          (merge p.bP p.SpP mem (GP a).2) (GB a u b).2) (GC a u b c).2) = (GC a u b c).2) ∧
      (∀ a u b c, pcv (F a u b c) = 0 ∧ cnt (F a u b c) = 0 ∧ dn (F a u b c) = true ∧
        answer (F a u b c) = ansL (answer (GP a).1) (answer (GB a u b).1) (answer (GC a u b c).1)) ∧
      (gM P dn Cm Sm ctl0).run O (1 + (fP + 1 + (1 + (fB + 1 + (1 + (fC + 1 + 2)))))) s mem =
        (lawU flP (HP O (s 1))).bind fun a =>
        (lawU fl (ukey p O (s 1))).bind fun u =>
        (lawU fl (HB O (s 1))).bind fun b =>
        (lawU fl (HC O (s 1))).bind fun c =>
          PMF.pure (some (F a u b c,
            merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB
              (merge p.bP p.SpP mem (GP a).2) (GB a u b).2) (GC a u b c).2,
            relT p.bP (LTP a) ++ (relT (p.bB + u * p.SpB) (LTB b) ++ relT p.bC (LTC c)))) := by
  intro flP aP fl
  have hw := h.hw
  have hPs : P s = none := by rw [h.pSel s (Or.inl hs0) (fun h12 => by omega)]; simp [lookP, hs0]
  have hc : ctl0 s = .sample 1 Nat.one_pos (fun _ => s1 s) := by
    rw [h.ctl s (Or.inr (Or.inr (Or.inr ⟨hs0, hsd, hs1⟩)))]; simp [lookCtl, hs0]
  have h10 : pcv (s1 s) = 10 := pcv_setPc hw _ (by norm_num)
  have hD : dn (s1 s) = false := by simp [dn, h10]
  rw [run_enter O _ s mem (s1 s) hPs hc hD]
  set y := setCnt (s1 s) (cnt s) with hy_def
  have hpy : pcv y = 10 := by rw [hy_def, pcv_setCnt, h10]
  have hPy : P y = some (pileC p) := by rw [h.pSel y (Or.inr (by omega)) (fun h12 => by omega)]; simp [lookP, hpy]
  have hcy : cnt y = cnt s := cnt_setCnt _ _ (cnt_lt s)
  have hcmd := rd_s1 s (cnt s)
  rw [pileCmd_eq] at hcmd
  have hcw : (if s 2 = wd w 2 then wd w 2 else wd w 1) = Word.ofNat w 1 ∨
      (if s 2 = wd w 2 then wd w 2 else wd w 1) = Word.ofNat w 2 := by
    split_ifs
    · right; rfl
    · left; rfl
  have hBC : p.bB + p.B * p.SpB ≤ p.bC := by have := hlay.1; have := hlay.2; omega
  have hK : ∀ (r' : Regs w 960) (a : Fin (2 ^ jP) × Fin (2 ^ jP)) (m' : Mem w), _ := fun r' a m' =>
    phB (Cm := Cm) (Sm := Sm) O h SB SC hB0 (x11 p s r' (LTP a).length)
      (merge p.bP p.SpP mem m') (pcv_setPc hw _ (by norm_num)) ℓ X XC
      (fun u => by
        have hu : (u.val + 1) * p.SpB ≤ p.B * p.SpB := Nat.mul_le_mul_right _ u.isLt
        rw [Nat.add_mul, one_mul] at hu
        rw [view_merge_disj _ _ _ _ (Or.inl (by have := hlay.1; omega))]; exact hRB u)
      (by
        rw [view_merge_disj _ _ _ _ (Or.inr hlay.2)]; exact hRC)
      hBC haB haC (fun b c => by
        have hk : cnt y + (LTP a).length < 2 ^ w * 2 ^ w := lt_of_le_of_lt (by
          rw [hcy]; have := hb a b c; omega) h.clw
        unfold x11; unfold post pileC; dsimp only
        rw [← hy_def, cnt_post_ret _ _ _ _ hk, hcy]; have := hb a b c; omega)
  choose GBf GCf hGBf hGCf hrunf using hK
  obtain ⟨GP, hGP, hrunP⟩ := callX O (pileC p) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) SP
    h.ctlDep h.clw _ y mem hPy flP (s 1) _ hcw hcmd XP hRP haP
    (fun a => by
      show cnt y + (LTP a).length ≤ p.Cl
      rw [hcy]; have := hb a (Classical.arbitrary _) (Classical.arbitrary _); omega)
    (fun a r' m' _ => by
      have := hrunf r' a m'
      simp only [x11, ← hy_def, pileC] at this ⊢
      rw [this]
      simp [PMF.support_bind])
  have hfl : ∀ a, decide (freshT (x11 p s (GP a).1 (LTP a).length cR)
      (x11 p s (GP a).1 (LTP a).length 0)) = fl := by
    intro a
    obtain ⟨e1, -, e3, -⟩ := x11_reg p s (GP a).1 (LTP a).length
    rw [e1, e3]
    unfold freshT
    have := answer_isSome_iff (GP a).1
    rw [(hGP a).1] at this
    simp only [fl, ← this]
    rfl
  have hk1 : ∀ a, x11 p s (GP a).1 (LTP a).length kR = s 1 := fun a =>
    (x11_reg p s (GP a).1 (LTP a).length).2.1
  refine ⟨GP, fun a => GBf (GP a).1 a (GP a).2, fun a => GCf (GP a).1 a (GP a).2,
    fun a u b c => finC p (x13 p (x11 p s (GP a).1 (LTP a).length) u
      (if fl then lookupCmd none else lookupCmd (some (s 1)))
      (GBf (GP a).1 a (GP a).2 u b).1 (LTB b).length) (GCf (GP a).1 a (GP a).2 u b c).1
      (LTC c).length,
    fun a => ⟨(hGP a).1, hP0 _ _ _ (hGP a).2.1, (hGP a).2.2⟩, ?_, ?_, ?_, ?_⟩
  · intro a u b
    have := hGBf (GP a).1 a (GP a).2 u b
    rw [hfl a, hk1 a] at this
    exact this
  · intro a u b c
    have := hGCf (GP a).1 a (GP a).2 u b c
    rw [hfl a, hk1 a] at this
    exact this
  · intro a u b c
    obtain ⟨p1, p2, p3⟩ := finC_state hw p (x13 p (x11 p s (GP a).1 (LTP a).length) u
      (if fl then lookupCmd none else lookupCmd (some (s 1)))
      (GBf (GP a).1 a (GP a).2 u b).1 (LTB b).length) (GCf (GP a).1 a (GP a).2 u b c).1
      (LTC c).length
    refine ⟨p1, p2, p3, ?_⟩
    rw [answer_finC]
    obtain ⟨q1, q2, q3, q4⟩ := x13_reg p (x11 p s (GP a).1 (LTP a).length) u
      (if fl then lookupCmd none else lookupCmd (some (s 1)))
      (GBf (GP a).1 a (GP a).2 u b).1 (LTB b).length
    obtain ⟨-, -, e3, e4⟩ := x11_reg p s (GP a).1 (LTP a).length
    rw [q1, q2, q3, q4, e3, e4]
    rfl
  · rw [hrunP]
    congr 1
    funext a
    have := hrunf (GP a).1 a (GP a).2
    rw [hfl a, hk1 a] at this
    simp only [x11, ← hy_def, pileC] at this ⊢
    rw [this]
    simp only [PMF.map_bind, PMF.pure_map, Machine.appendOut, Option.map_some]
end phases4
theorem bins_disj (p : LkP w) (hlay : p.bB + p.B * p.SpB ≤ p.bC) (u v : Fin p.B) (h : u ≠ v) :
    p.bB + u * p.SpB + p.SpB ≤ p.bB + v * p.SpB ∨ p.bB + v * p.SpB + p.SpB ≤ p.bB + u * p.SpB := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h1 | h1
  · left
    have : (u.val + 1) * p.SpB ≤ v.val * p.SpB := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, one_mul] at this; omega
  · right
    have : (v.val + 1) * p.SpB ≤ u.val * p.SpB := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, one_mul] at this; omega
theorem bin_lt (p : LkP w) (hlay : p.bB + p.B * p.SpB ≤ p.bC) (u : Fin p.B) :
    p.bB + u * p.SpB + p.SpB ≤ p.bC := by
  have : (u.val + 1) * p.SpB ≤ p.B * p.SpB := Nat.mul_le_mul_right _ u.isLt
  rw [Nat.add_mul, one_mul] at this; omega
theorem lkInv_after (p : LkP w) {nP nB LB nC : ℕ}
    {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
    {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
    {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop} (O : Oracle w)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (ℓ : Fin p.B → Fin LB → Option (Fin nB)) (X : Fin p.B → Fin nB → Elem w)
    (mem : Mem w) (hRB : ∀ u : Fin p.B, RepB O (ℓ u) (X u) (fun _ => Word.zero w)
      (view (p.bB + u * p.SpB) p.SpB mem))
    (XP' : Fin nP → Elem w) (Xu' : Fin nB → Elem w) (XC' : Fin nC → Elem w) (u : Fin p.B)
    (mP mB : Mem w) (rC : Regs w 960) (mC : Mem w)
    (hP : RepP O XP' (fun _ => Word.zero w) mP ∧ view p.bP p.SpP (merge p.bP p.SpP mem mP) = mP)
    (hB : RepB O (ℓ u) Xu' (fun _ => Word.zero w) mB ∧ view (p.bB + u * p.SpB) p.SpB
      (merge (p.bB + u * p.SpB) p.SpB (merge p.bP p.SpP mem mP) mB) = mB)
    (hC : RepC O XC' rC mC ∧ view p.bC p.SpC (merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB
      (merge p.bP p.SpP mem mP) mB) mC) = mC) :
    LkInv p RepP RepB RepC O XP' ℓ (Function.update X u Xu') XC'
      (merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB (merge p.bP p.SpP mem mP) mB) mC) := by
  obtain ⟨h1, h2⟩ := hlay
  have h2' : p.bB + p.B * p.SpB ≤ p.bC := by omega
  have hbu : ∀ v : Fin p.B, p.bB + v * p.SpB + p.SpB ≤ p.bP := fun v => by
    have hv : (v.val + 1) * p.SpB ≤ p.B * p.SpB := Nat.mul_le_mul_right _ v.isLt
    rw [Nat.add_mul, one_mul] at hv; omega
  refine ⟨?_, fun v => ?_, ?_⟩
  · rw [view_merge_disj _ _ _ _ (Or.inl h2),
      view_merge_disj _ _ _ _ (Or.inr (hbu u)), hP.2]
    exact hP.1
  · have hv := bin_lt p h2' v
    rw [view_merge_disj _ _ _ _ (Or.inl hv)]
    by_cases huv : v = u
    · subst huv; rw [hB.2, Function.update_self]; exact hB.1
    · rw [view_merge_disj _ _ _ _ (bins_disj p h2' v u huv),
        view_merge_disj _ _ _ _ (Or.inl (hbu v)),
        Function.update_of_ne huv]
      exact hRB v
  · rw [hC.2]; exact hC0 _ _ _ hC.1
theorem lookupCmdX_eq {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
    (q : Option (Word w)) : lookupCmdX S₁ S₂ q = ![wd w 1, cmdK q, cmdC S₁ S₂ q] := by
  cases q with
  | none => rfl
  | some k =>
    simp only [lookupCmdX, cmdC, cmdK]
    split_ifs <;> rfl
theorem start_state (hw : 16 ≤ w) {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
    (q : Option (Word w)) (r : Regs w 990) (hr : pcv r = 0) :
    let s := setIn r (lookupCmdX S₁ S₂ q)
    pcv s = 0 ∧ dn s = false ∧ s 0 = wd w 1 ∧ s 1 = cmdK q ∧ s 2 = cmdC S₁ S₂ q ∧ cnt s = cnt r ∧
      (s 2 = Word.zero w ↔ q = none) ∧
      (∀ k, q = some k → (s 2 = wd w 2 ↔ (findKey S₁ k).isSome = true)) := by
  intro s
  have e : ∀ i : Fin (990 + 3), 3 ≤ i.val → s i = r i := fun i hi => by
    simp only [s, setIn]; rw [dif_neg (by omega)]
  have s0 : s 0 = wd w 1 := by simp only [s, setIn, lookupCmdX_eq]; rfl
  have s1' : s 1 = cmdK q := by simp only [s, setIn, lookupCmdX_eq]; rfl
  have s2 : s 2 = cmdC S₁ S₂ q := by simp only [s, setIn, lookupCmdX_eq]; rfl
  have hp : pcv s = 0 := by unfold pcv; rw [e pcR (by simp [pcR])]; exact hr
  have n4 : ∀ c : ℕ, c < 4 → wd w c ≠ wd w 4 := fun c hc => wd_ne hw (by omega) (by norm_num)
    (by omega)
  have z4 : Word.zero w ≠ wd w 4 := by rw [← wd_zero']; exact n4 0 (by norm_num)
  have c4 : cmdC S₁ S₂ q ≠ wd w 4 := by
    cases q with
    | none => exact z4
    | some k =>
      simp only [cmdC]
      split_ifs
      · exact n4 2 (by norm_num)
      · exact n4 3 (by norm_num)
      · exact n4 1 (by norm_num)
  refine ⟨hp, ?_, s0, s1', s2, ?_, ?_, ?_⟩
  · simp [dn, hp, s2, c4]
  · unfold cnt; rw [e iHi (by simp [iHi]), e iLo (by simp [iLo])]
  · rw [s2]
    cases q with
    | none => simp [cmdC]
    | some k =>
      simp only [cmdC, reduceCtorEq, iff_false]
      rw [← wd_zero']
      split_ifs
      · exact wd_ne (a := 2) (b := 0) hw (by norm_num) (by norm_num) (by norm_num)
      · exact wd_ne (a := 3) (b := 0) hw (by norm_num) (by norm_num) (by norm_num)
      · exact wd_ne (a := 1) (b := 0) hw (by norm_num) (by norm_num) (by norm_num)
  · intro k hk
    subst hk
    rw [s2]
    simp only [cmdC]
    split_ifs with h1 h2
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, iff_false]
      exact wd_ne (a := 3) (b := 2) hw (by norm_num) (by norm_num) (by norm_num)
    · simp only [h1, Bool.false_eq_true, iff_false]
      exact wd_ne (a := 1) (b := 2) hw (by norm_num) (by norm_num) (by norm_num)
end CombX.Look
end
section
set_option autoImplicit false
namespace CombX.RouteA
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.Look
variable {w : ℕ}
theorem setT_setCnt (r0 : Regs w 990) (pc q pc' q' : ℕ) (f k b c f' k' b' c' : Word w) (cn : ℕ) :
    setT (aS r0 pc q f k b c cn) pc' q' f' k' b' c' = aS r0 pc' q' f' k' b' c' cn := by
  funext i
  unfold aS setT setCnt
  simp only [Function.update_apply]
  by_cases h1 : i = iHi
  · subst h1; simp [pcR, iR, tF, tK, tB, tC, iHi]
  · by_cases h2 : i = iLo
    · subst h2; simp [pcR, iR, tF, tK, tB, tC, iLo]
    · simp only [h1, h2, if_false]
      split_ifs <;> first | rfl | simp_all
theorem aS_get (r0 : Regs w 990) (pc q : ℕ) (f k b c : Word w) (cn : ℕ) :
    aS r0 pc q f k b c cn pcR = wd w pc ∧ aS r0 pc q f k b c cn iR = wd w q ∧
    aS r0 pc q f k b c cn tF = f ∧ aS r0 pc q f k b c cn tK = k ∧
    aS r0 pc q f k b c cn tB = b ∧ aS r0 pc q f k b c cn tC = c := by
  have hh : ∀ i : Fin (990 + 3), 965 ≤ i.val → aS r0 pc q f k b c cn i = setT r0 pc q f k b c i :=
    fun i hi => setCnt_hi _ _ i hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hh _ (by simp [pcR, iR, tF, tK, tB, tC])]; simp [setT, pcR, iR, tF, tK, tB, tC])
theorem aS_cnt (r0 : Regs w 990) (pc q : ℕ) (f k b c : Word w) (cn : ℕ)
    (hcn : cn < 2 ^ w * 2 ^ w) : cnt (aS r0 pc q f k b c cn) = cn := cnt_setCnt _ _ hcn
theorem aS_pcv (hw : 16 ≤ w) (r0 : Regs w 990) (pc q : ℕ) (f k b c : Word w) (cn : ℕ)
    (hpc : pc < 65536) : pcv (aS r0 pc q f k b c cn) = pc := by
  unfold pcv; rw [(aS_get r0 pc q f k b c cn).1]; exact wd_val hw hpc
def βf (q : RA) (O : Oracle w) (mem0 : Mem w) (p : ℕ) : ℕ :=
  (O (if mem0 (3 * p) = Word.zero w then ![wd w p, wd w q.domD, wd w q.tau]
      else ![mem0 (3 * p + 1), wd w q.dom, wd w q.tau])).val % q.B
theorem cntL_le (β : ℕ → ℕ) (p j : ℕ) : cntL β p j ≤ p := by
  unfold cntL; simpa using Finset.card_filter_le (Finset.range p) _
theorem cntL_succ (β : ℕ → ℕ) (p j : ℕ) :
    cntL β (p + 1) j = cntL β p j + (if β p = j then 1 else 0) := by
  unfold cntL
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl
theorem mA_zero (q : RA) (β : ℕ → ℕ) (mem0 : Mem w)
    (h0 : ∀ a, q.cntA ≤ a → a < q.cntA + q.B → mem0 a = Word.zero w) :
    mA q β mem0 0 = mem0 := by
  funext a
  unfold mA
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs with h
  · rw [h0 a h.1 h.2]; simp [cntL, wd, Word.ofNat, Word.zero]
  · rfl
theorem mA_succ (q : RA) (β : ℕ → ℕ) (mem0 : Mem w) (p : ℕ) (hp : p < q.n) (hβ : β p < q.B)
    (hl2 : q.βA + q.n ≤ q.rkA) (hl3 : q.rkA + q.n ≤ q.cntA) :
    Function.update (Function.update (Function.update (mA q β mem0 p) (q.βA + p) (wd w (β p)))
      (q.cntA + β p) (wd w (cntL β p (β p) + 1))) (q.rkA + p) (wd w (cntL β p (β p))) =
      mA q β mem0 (p + 1) := by
  funext a
  simp only [Function.update_apply]
  by_cases h3 : a = q.rkA + p
  · subst h3; rw [if_pos rfl]; unfold mA
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  rw [if_neg h3]
  by_cases h2 : a = q.cntA + β p
  · subst h2; rw [if_pos rfl]; unfold mA
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
      cntL_succ, if_pos rfl]
  rw [if_neg h2]
  by_cases h1 : a = q.βA + p
  · subst h1; rw [if_pos rfl]; unfold mA
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  rw [if_neg h1]
  have hcs : ∀ j, j ≠ β p → cntL β (p + 1) j = cntL β p j := fun j hj => by
    rw [cntL_succ, if_neg (fun e => hj e.symm), Nat.add_zero]
  unfold mA
  split_ifs <;> first | rfl | (exfalso; omega) | (rw [hcs _ (by omega)])
section steps
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (hw : 16 ≤ w)
  (hD : ∀ s, pcv s ≠ 0 → D s = false)
include hw hD
theorem fixS_aS (r0 : Regs w 990) (pc q' : ℕ) (f k b c : Word w) (cn cn' : ℕ) (hpc : pc < 65536)
    (hpc0 : pc ≠ 0) :
    fixS D (aS r0 pc q' f k b c cn) cn' = aS r0 pc q' f k b c cn' := by
  unfold fixS
  rw [hD _ (by rw [aS_pcv hw _ _ _ _ _ _ _ _ hpc]; exact hpc0), if_neg (by simp)]
  unfold aS; rw [setCnt_setCnt]
variable (r0 : Regs w 990) (pc q : ℕ) (f k b c : Word w) (cn : ℕ) (mem : Mem w)
  (pc' q' : ℕ) (hpc' : pc' < 65536) (hpc0 : pc' ≠ 0)
  (hP : P (aS r0 pc q f k b c cn) = none) (hcw : cn + 1 < 2 ^ w * 2 ^ w)
include hpc' hpc0 hP hcw
theorem stepR (a : ℕ) (f' k' b' c' : Word w → Word w)
    (hc : ctl0 (aS r0 pc q f k b c cn) =
      .read a (fun v => setT (aS r0 pc q f k b c cn) pc' q' (f' v) (k' v) (b' v) (c' v)))
    (ha : a < Sm) (hC : cn < Cm (aS r0 pc q f k b c cn)) :
    DetExec (gM P D Cm Sm ctl0) O (aS r0 pc q f k b c cn) mem
      (aS r0 pc' q' (f' (mem a)) (k' (mem a)) (b' (mem a)) (c' (mem a)) (cn + 1)) mem
      [(false, a)] 1 := by
  have h := det_read (D := D) O _ mem a _ hP hc ha (by rw [aS_cnt _ _ _ _ _ _ _ _ (by omega)]; exact hC)
  rwa [setT_setCnt, aS_cnt _ _ _ _ _ _ _ _ (by omega), fixS_aS hw hD _ _ _ _ _ _ _ _ _ hpc' hpc0]
    at h
theorem stepW (a : ℕ) (v : Word w) (f' k' b' c' : Word w)
    (hc : ctl0 (aS r0 pc q f k b c cn) =
      .write a v (setT (aS r0 pc q f k b c cn) pc' q' f' k' b' c'))
    (ha : a < Sm) (hC : cn < Cm (aS r0 pc q f k b c cn)) :
    DetExec (gM P D Cm Sm ctl0) O (aS r0 pc q f k b c cn) mem
      (aS r0 pc' q' f' k' b' c' (cn + 1)) (Function.update mem a v) [(true, a)] 1 := by
  have h := det_write (D := D) O _ mem a v _ hP hc ha (by rw [aS_cnt _ _ _ _ _ _ _ _ (by omega)]; exact hC)
  rwa [setT_setCnt, aS_cnt _ _ _ _ _ _ _ _ (by omega), fixS_aS hw hD _ _ _ _ _ _ _ _ _ hpc' hpc0]
    at h
theorem stepQ (x : Fin 3 → Word w) (f' k' b' c' : Word w → Word w)
    (hc : ctl0 (aS r0 pc q f k b c cn) =
      .query x (fun v => setT (aS r0 pc q f k b c cn) pc' q' (f' v) (k' v) (b' v) (c' v))) :
    DetExec (gM P D Cm Sm ctl0) O (aS r0 pc q f k b c cn) mem
      (aS r0 pc' q' (f' (O x)) (k' (O x)) (b' (O x)) (c' (O x)) cn) mem [] 1 := by
  have h := det_query (D := D) (Cm := Cm) (Sm := Sm) O _ mem x _ hP hc
  rwa [setT_setCnt, aS_cnt _ _ _ _ _ _ _ _ (by omega), fixS_aS hw hD _ _ _ _ _ _ _ _ _ hpc' hpc0]
    at h
theorem stepS (f' k' b' c' : Word w)
    (hc : ctl0 (aS r0 pc q f k b c cn) =
      .sample 1 Nat.one_pos (fun _ => setT (aS r0 pc q f k b c cn) pc' q' f' k' b' c')) :
    DetExec (gM P D Cm Sm ctl0) O (aS r0 pc q f k b c cn) mem
      (aS r0 pc' q' f' k' b' c' cn) mem [] 1 := by
  have h := det_skip (D := D) (Cm := Cm) (Sm := Sm) O _ mem _ hP hc
  rwa [setT_setCnt, aS_cnt _ _ _ _ _ _ _ _ (by omega), fixS_aS hw hD _ _ _ _ _ _ _ _ _ hpc' hpc0]
    at h
end steps
section pass
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (q : RA) (hw : 16 ≤ w)
  (hD : ∀ s, pcv s ≠ 0 → D s = false)
  (hph : ∀ s, 100 ≤ pcv s → pcv s ≤ 106 → P s = none ∧ ctl0 s = ctlA q s)
  (hnw : q.n < 2 ^ w) (hBw : q.B < 2 ^ w)
  (hl1 : 3 * q.n ≤ q.βA) (hl2 : q.βA + q.n ≤ q.rkA) (hl3 : q.rkA + q.n ≤ q.cntA)
  (hl4 : q.cntA + q.B ≤ Sm)
include hw hD hph hnw hBw hl1 hl2 hl3 hl4
theorem iterA (r0 : Regs w 990) (mem0 : Mem w) (c0 p : ℕ) (hp : p < q.n)
    (hcw : c0 + 6 * q.n < 2 ^ w * 2 ^ w)
    (hCm : ∀ s, 100 ≤ pcv s → pcv s ≤ 106 → c0 + 6 * q.n ≤ Cm s) :
    DetExec (gM P D Cm Sm ctl0) O
      (aS r0 100 p (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) (c0 + 6 * p))
      (mA q (βf q O mem0) mem0 p)
      (aS r0 100 (p + 1) (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) (c0 + 6 * (p + 1)))
      (mA q (βf q O mem0) mem0 (p + 1)) (trA q (βf q O mem0) p) 7 := by
  set β := βf q O mem0 with hβ
  set z := Word.zero w with hz
  set C := c0 + 6 * p with hC
  have hpw : p < 2 ^ w := by omega
  have hpv : (wd w p).val = p := Nat.mod_eq_of_lt hpw
  have hβB : β p < q.B := Nat.mod_lt _ q.hB
  have hβv : (wd w (β p)).val = β p := Nat.mod_eq_of_lt (by omega)
  have hcl := cntL_le β p (β p)
  have hcv : (wd w (cntL β p (β p))).val = cntL β p (β p) := Nat.mod_eq_of_lt (by omega)
  have hpc : ∀ pc : ℕ, pc < 65536 → ∀ (q' : ℕ) (f k b c : Word w) (cn : ℕ),
      pcv (aS r0 pc q' f k b c cn) = pc := fun pc h q' f k b c cn => aS_pcv hw _ _ _ _ _ _ _ _ h
  have hP : ∀ (pc q' : ℕ) (f k b c : Word w) (cn : ℕ), 100 ≤ pc → pc ≤ 106 →
      P (aS r0 pc q' f k b c cn) = none ∧
        ctl0 (aS r0 pc q' f k b c cn) = ctlA q (aS r0 pc q' f k b c cn) :=
    fun pc q' f k b c cn h1 h2 =>
      hph _ (by rw [hpc pc (by omega)]; exact h1) (by rw [hpc pc (by omega)]; exact h2)
  have hCm' : ∀ (pc q' : ℕ) (f k b c : Word w) (cn : ℕ), 100 ≤ pc → pc ≤ 106 →
      c0 + 6 * q.n ≤ Cm (aS r0 pc q' f k b c cn) := fun pc q' f k b c cn h1 h2 =>
    hCm _ (by rw [hpc pc (by omega)]; exact h1) (by rw [hpc pc (by omega)]; exact h2)
  have g := aS_get (w := w) r0
  set m := mA q β mem0 p with hm
  have hm0 : m (3 * p) = mem0 (3 * p) := by
    rw [hm]; unfold mA; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hm1 : m (3 * p + 1) = mem0 (3 * p + 1) := by
    rw [hm]; unfold mA; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  set F := mem0 (3 * p) with hF
  set K := mem0 (3 * p + 1) with hK
  have hCi : ∀ i, i ≤ 6 → C + i < 2 ^ w * 2 ^ w := by
    intro i hi
    have h6 : 6 * p + 6 ≤ 6 * q.n := by omega
    have : C + i ≤ c0 + 6 * q.n := by rw [hC]; omega
    exact lt_of_le_of_lt this hcw
  have hA : ∀ a, a < q.cntA + q.B → a < Sm := fun a ha => lt_of_lt_of_le ha hl4
  have hCC : ∀ i, i ≤ 5 → ∀ (pc q' : ℕ) (f k b c : Word w) (cn : ℕ), 100 ≤ pc → pc ≤ 106 →
      C + i < Cm (aS r0 pc q' f k b c cn) := by
    intro i hi pc q' f k b c cn h1 h2
    refine lt_of_lt_of_le ?_ (hCm' pc q' f k b c cn h1 h2)
    rw [hC]; omega
  have e1 : ctl0 (aS r0 100 p z z z z C) = .read (3 * p) (fun v => setT (aS r0 100 p z z z z C)
      101 p (id v) ((fun _ => z) v) ((fun _ => z) v) ((fun _ => z) v)) := by
    rw [(hP 100 p z z z z C le_rfl (by norm_num)).2]
    simp only [ctlA, hpc 100 (by norm_num), (g 100 p z z z z C).2.1, hpv, if_pos hp,
      (g 100 p z z z z C).2.2.2.1, (g 100 p z z z z C).2.2.2.2.1, (g 100 p z z z z C).2.2.2.2.2,
      ↓reduceIte, Nat.reduceEqDiff, id]
  have d1 := stepR O hw hD r0 100 p z z z z C m 101 p (by norm_num) (by norm_num)
    (hP 100 p z z z z C le_rfl (by norm_num)).1 (hCi 1 (by norm_num)) (3 * p) id (fun _ => z)
    (fun _ => z) (fun _ => z) e1 (hA _ (by omega))
    (hCC 0 (by norm_num) _ _ _ _ _ _ _ le_rfl (by norm_num))
  simp only [id, hm0] at d1
  have e2 : ctl0 (aS r0 101 p F z z z (C + 1)) = .read (3 * p + 1)
      (fun v => setT (aS r0 101 p F z z z (C + 1)) 102 p ((fun _ => F) v) (id v) ((fun _ => z) v)
        ((fun _ => z) v)) := by
    rw [(hP 101 p F z z z _ (by norm_num) (by norm_num)).2]
    simp only [ctlA, hpc 101 (by norm_num), (g 101 p F z z z _).2.1, hpv,
      (g 101 p F z z z _).2.2.1, (g 101 p F z z z _).2.2.2.2.1, (g 101 p F z z z _).2.2.2.2.2,
      ↓reduceIte, Nat.reduceEqDiff, id]
  have d2 := stepR O hw hD r0 101 p F z z z (C + 1) m 102 p (by norm_num) (by norm_num)
    (hP 101 p F z z z _ (by norm_num) (by norm_num)).1 (by have := hCi 2 (by norm_num); omega)
    (3 * p + 1) (fun _ => F) id (fun _ => z) (fun _ => z) e2 (hA _ (by omega))
    (hCC 1 (by norm_num) _ _ _ _ _ _ _ (by norm_num) (by norm_num))
  simp only [id, hm1] at d2
  set x : Fin 3 → Word w := if F = z then ![wd w p, wd w q.domD, wd w q.tau]
    else ![K, wd w q.dom, wd w q.tau] with hx
  have e3 : ctl0 (aS r0 102 p F K z z (C + 1 + 1)) = .query x
      (fun v => setT (aS r0 102 p F K z z (C + 1 + 1)) 103 p ((fun _ => F) v) ((fun _ => K) v)
        ((fun v : Word w => wd w (v.val % q.B)) v) ((fun _ => z) v)) := by
    rw [(hP 102 p F K z z _ (by norm_num) (by norm_num)).2]
    simp only [ctlA, hpc 102 (by norm_num), (g 102 p F K z z _).2.1, hpv,
      (g 102 p F K z z _).2.2.1, (g 102 p F K z z _).2.2.2.1, (g 102 p F K z z _).2.2.2.2.2,
      ↓reduceIte, Nat.reduceEqDiff, x]
    rfl
  have d3 := stepQ (Cm := Cm) (Sm := Sm) O hw hD r0 102 p F K z z (C + 1 + 1) m 103 p (by norm_num) (by norm_num)
    (hP 102 p F K z z _ (by norm_num) (by norm_num)).1 (by have := hCi 3 (by norm_num); omega)
    x (fun _ => F) (fun _ => K) (fun v : Word w => wd w (v.val % q.B)) (fun _ => z) e3
  have hxβ : (O x).val % q.B = β p := rfl
  simp only [hxβ] at d3
  set Bw := wd w (β p) with hBw
  have e4 : ctl0 (aS r0 103 p F K Bw z (C + 1 + 1)) = .write (q.βA + p) Bw
      (setT (aS r0 103 p F K Bw z (C + 1 + 1)) 104 p F K Bw z) := by
    rw [(hP 103 p F K Bw z _ (by norm_num) (by norm_num)).2]
    simp only [ctlA, hpc 103 (by norm_num), (g 103 p F K Bw z _).2.1, hpv,
      (g 103 p F K Bw z _).2.2.1, (g 103 p F K Bw z _).2.2.2.1, (g 103 p F K Bw z _).2.2.2.2.1,
      (g 103 p F K Bw z _).2.2.2.2.2, ↓reduceIte, Nat.reduceEqDiff]
  have d4 := stepW O hw hD r0 103 p F K Bw z (C + 1 + 1) m 104 p (by norm_num) (by norm_num)
    (hP 103 p F K Bw z _ (by norm_num) (by norm_num)).1 (by have := hCi 3 (by norm_num); omega)
    (q.βA + p) Bw F K Bw z e4 (hA _ (by omega))
    (hCC 2 (by norm_num) _ _ _ _ _ _ _ (by norm_num) (by norm_num))
  set m1 := Function.update m (q.βA + p) Bw with hm1d
  have hm2 : m1 (q.cntA + β p) = wd w (cntL β p (β p)) := by
    rw [hm1d, Function.update_of_ne (by omega), hm]
    unfold mA
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have e5 : ctl0 (aS r0 104 p F K Bw z (C + 1 + 1 + 1)) = .read (q.cntA + β p)
      (fun v => setT (aS r0 104 p F K Bw z (C + 1 + 1 + 1)) 105 p ((fun _ => F) v)
        ((fun _ => K) v) ((fun _ => Bw) v) (id v)) := by
    rw [(hP 104 p F K Bw z _ (by norm_num) (by norm_num)).2]
    simp only [ctlA, hpc 104 (by norm_num), (g 104 p F K Bw z _).2.1, hpv,
      (g 104 p F K Bw z _).2.2.1, (g 104 p F K Bw z _).2.2.2.1, (g 104 p F K Bw z _).2.2.2.2.1,
      ↓reduceIte, Nat.reduceEqDiff, hβv, id]
    try rfl
  have d5 := stepR O hw hD r0 104 p F K Bw z (C + 1 + 1 + 1) m1 105 p (by norm_num) (by norm_num)
    (hP 104 p F K Bw z _ (by norm_num) (by norm_num)).1 (by have := hCi 4 (by norm_num); omega)
    (q.cntA + β p) (fun _ => F) (fun _ => K) (fun _ => Bw) id e5 (hA _ (by omega))
    (hCC 3 (by norm_num) _ _ _ _ _ _ _ (by norm_num) (by norm_num))
  simp only [id, hm2] at d5
  set Cw := wd w (cntL β p (β p)) with hCw
  have e6 : ctl0 (aS r0 105 p F K Bw Cw (C + 1 + 1 + 1 + 1)) = .write (q.cntA + β p)
      (wd w (cntL β p (β p) + 1)) (setT (aS r0 105 p F K Bw Cw (C + 1 + 1 + 1 + 1)) 106 p F K Bw Cw) := by
    rw [(hP 105 p F K Bw Cw _ (by norm_num) (by norm_num)).2]
    simp only [ctlA, hpc 105 (by norm_num), (g 105 p F K Bw Cw _).2.1, hpv,
      (g 105 p F K Bw Cw _).2.2.1, (g 105 p F K Bw Cw _).2.2.2.1, (g 105 p F K Bw Cw _).2.2.2.2.1,
      (g 105 p F K Bw Cw _).2.2.2.2.2, ↓reduceIte, Nat.reduceEqDiff, hβv, hcv]
    try rfl
  have d6 := stepW O hw hD r0 105 p F K Bw Cw (C + 1 + 1 + 1 + 1) m1 106 p (by norm_num)
    (by norm_num) (hP 105 p F K Bw Cw _ (by norm_num) (by norm_num)).1
    (by have := hCi 5 (by norm_num); omega) (q.cntA + β p) (wd w (cntL β p (β p) + 1)) F K Bw Cw
    e6 (hA _ (by omega)) (hCC 4 (by norm_num) _ _ _ _ _ _ _ (by norm_num) (by norm_num))
  have e7 : ctl0 (aS r0 106 p F K Bw Cw (C + 1 + 1 + 1 + 1 + 1)) = .write (q.rkA + p) Cw
      (setT (aS r0 106 p F K Bw Cw (C + 1 + 1 + 1 + 1 + 1)) 100 (p + 1) z z z z) := by
    rw [(hP 106 p F K Bw Cw _ (by norm_num) (by norm_num)).2]
    simp only [ctlA, hpc 106 (by norm_num), (g 106 p F K Bw Cw _).2.1, hpv,
      (g 106 p F K Bw Cw _).2.2.2.2.2, ↓reduceIte, Nat.reduceEqDiff]
    try rfl
  have d7 := stepW O hw hD r0 106 p F K Bw Cw (C + 1 + 1 + 1 + 1 + 1)
    (Function.update m1 (q.cntA + β p) (wd w (cntL β p (β p) + 1))) 100 (p + 1) (by norm_num)
    (by norm_num) (hP 106 p F K Bw Cw _ (by norm_num) (by norm_num)).1
    (by have := hCi 6 (by norm_num); omega) (q.rkA + p) Cw z z z z
    e7 (hA _ (by omega)) (hCC 5 (by norm_num) _ _ _ _ _ _ _ (by norm_num) (by norm_num))
  rw [hCw, hm1d, mA_succ q β mem0 p hp hβB hl2 hl3,
    show C + 1 + 1 + 1 + 1 + 1 + 1 = c0 + 6 * (p + 1) by rw [hC]; ring] at d7
  have := d1.trans (d2.trans (d3.trans (d4.trans (d5.trans (d6.trans d7)))))
  exact this.cast (by simp [trA]) rfl
theorem passA (r0 : Regs w 990) (mem0 : Mem w) (c0 : ℕ)
    (h0 : ∀ a, q.cntA ≤ a → a < q.cntA + q.B → mem0 a = Word.zero w)
    (hcw : c0 + 6 * q.n + 1 < 2 ^ w * 2 ^ w)
    (hCm : ∀ s, 100 ≤ pcv s → pcv s ≤ 106 → c0 + 6 * q.n ≤ Cm s) :
    DetExec (gM P D Cm Sm ctl0) O
      (aS r0 100 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) c0) mem0
      (aS r0 110 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) (c0 + 6 * q.n))
      (mA q (βf q O mem0) mem0 q.n) ((List.range q.n).flatMap (trA q (βf q O mem0)))
      (q.n * 7 + 1) := by
  set z := Word.zero w with hz
  have hit := DetExec.iter (M := gM P D Cm Sm ctl0) (O := O)
    (fun j => aS r0 100 j z z z z (c0 + 6 * j)) (fun j => mA q (βf q O mem0) mem0 j)
    (trA q (βf q O mem0)) 7 q.n
    (fun j hj => iterA O q hw hD hph hnw hBw hl1 hl2 hl3 hl4 r0 mem0 c0 j hj (by omega) hCm)
  simp only [Nat.mul_zero, Nat.add_zero, mA_zero q _ mem0 h0] at hit
  have hpv : (wd w q.n).val = q.n := Nat.mod_eq_of_lt hnw
  have hpc := aS_pcv hw r0 100 q.n z z z z (c0 + 6 * q.n) (by norm_num)
  have hP := hph _ (by rw [hpc]) (by rw [hpc]; norm_num)
  have e : ctl0 (aS r0 100 q.n z z z z (c0 + 6 * q.n)) = .sample 1 Nat.one_pos
      (fun _ => setT (aS r0 100 q.n z z z z (c0 + 6 * q.n)) 110 0 z z z z) := by
    rw [hP.2]
    simp only [ctlA, hpc, (aS_get r0 100 q.n z z z z _).2.1, hpv, lt_irrefl, ↓reduceIte]
    rfl
  have d := stepS (Cm := Cm) (Sm := Sm) O hw hD r0 100 q.n z z z z (c0 + 6 * q.n) (mA q (βf q O mem0) mem0 q.n) 110 0
    (by norm_num) (by norm_num) hP.1 (by omega) z z z z e
  exact (hit.trans d).cast (by simp) rfl
end pass
end CombX.RouteA
end
section
set_option autoImplicit false
namespace CombX.RouteB
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA
variable {w : ℕ}
section data
variable (q : RB) (m : Mem w)
def trW (p i : ℕ) : Trace :=
  [(false, 3 * p + i), (true, bAd q (bv q m p) (rv q m p) + i), (true, q.ovA + 3 * p + i)]
def trB (p : ℕ) : Trace :=
  [(false, q.βA + p), (false, q.rkA + p), (false, q.LA + bv q m p)] ++ trW q m p 0 ++
    trW q m p 1 ++ trW q m p 2
theorem bAd_ge (b r : ℕ) (h : q.binA ≤ q.scr) : q.binA ≤ bAd q b r := by
  unfold bAd; split_ifs <;> omega
theorem wrW_frame (p i : ℕ) (mm : Mem w) (a : ℕ) (ha : a < q.binA) (h1 : q.binA ≤ q.scr)
    (h2 : q.binA ≤ q.ovA) : wrW q m p i mm a = mm a := by
  have := bAd_ge q (bv q m p) (rv q m p) h1
  unfold wrW
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
theorem mB_frame (a : ℕ) (ha : a < q.binA) (h1 : q.binA ≤ q.scr) (h2 : q.binA ≤ q.ovA) :
    ∀ p, mB q m p a = m a := by
  intro p
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [mB]
    rw [wrW_frame q m _ _ _ a ha h1 h2, wrW_frame q m _ _ _ a ha h1 h2,
      wrW_frame q m _ _ _ a ha h1 h2, ih]
end data
theorem kw_eq (hw : 16 ≤ w) (μ r L : ℕ) :
    (kw (w := w) μ r L = wd w 1) ↔ (r < L ∧ r < μ) := by
  unfold kw
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    exact wd_ne hw (by norm_num) (by norm_num) (by norm_num)
section pass
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (q : RB) (hw : 16 ≤ w)
  (hD : ∀ s, pcv s ≠ 0 → D s = false)
  (hph : ∀ s, 120 ≤ pcv s → pcv s ≤ 131 → P s = none ∧ ctl0 s = ctlB q s)
  (hnw : q.n < 2 ^ w) (m : Mem w) (r0 : Regs w 990) (c0 : ℕ)
  (hcw : c0 + 12 * q.n + 1 < 2 ^ w * 2 ^ w)
  (hCm : ∀ s, 120 ≤ pcv s → pcv s ≤ 131 → c0 + 12 * q.n ≤ Cm s)
  (hSm : ∀ p < q.n, ∀ i < 3, bAd q (bv q m p) (rv q m p) + i < Sm ∧ q.ovA + 3 * p + i < Sm)
  (hl0 : 3 * q.n ≤ q.βA) (hl1 : q.βA + q.n ≤ q.rkA) (hl2 : q.rkA + q.n ≤ q.LA)
  (hl3 : q.LA + q.B ≤ q.binA) (hl4 : q.binA ≤ q.scr) (hl5 : q.binA ≤ q.ovA)
  (hβB : ∀ p < q.n, bv q m p < q.B)
include hw hD hph hnw hcw hCm hSm hl0 hl1 hl2 hl3 hl4 hl5 hβB
theorem wordB (p i : ℕ) (hp : p < q.n) (hi : i < 3) (K Bw Rw : Word w)
    (hK : K = wd w 1 ↔ keep q m p) (hB : Bw.val = bv q m p) (hR : Rw.val = rv q m p)
    (M : Mem w) (hM : M (3 * p + i) = m (3 * p + i)) :
    DetExec (gM P D Cm Sm ctl0) O
      (aS r0 (123 + 3 * i) p (Word.zero w) K Bw Rw (c0 + 12 * p + 3 + 3 * i)) M
      (if i < 2 then aS r0 (126 + 3 * i) p (Word.zero w) K Bw Rw (c0 + 12 * p + 3 + 3 * (i + 1))
        else aS r0 120 (p + 1) (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w)
          (c0 + 12 * p + 3 + 3 * (i + 1)))
      (wrW q m p i M) (trW q m p i) 3 := by
  set z := Word.zero w with hz
  set C := c0 + 12 * p + 3 + 3 * i with hC
  have hpv : (wd w p).val = p := Nat.mod_eq_of_lt (by omega)
  have hpc : ∀ pc : ℕ, pc < 65536 → ∀ (q' : ℕ) (f k b c : Word w) (cn : ℕ),
      pcv (aS r0 pc q' f k b c cn) = pc := fun pc h q' f k b c cn => aS_pcv hw _ _ _ _ _ _ _ _ h
  have hP : ∀ (pc q' : ℕ) (f k b c : Word w) (cn : ℕ), 120 ≤ pc → pc ≤ 131 →
      P (aS r0 pc q' f k b c cn) = none ∧
        ctl0 (aS r0 pc q' f k b c cn) = ctlB q (aS r0 pc q' f k b c cn) :=
    fun pc q' f k b c cn h1 h2 =>
      hph _ (by rw [hpc pc (by omega)]; exact h1) (by rw [hpc pc (by omega)]; exact h2)
  have hCC : ∀ j, j ≤ 2 → ∀ (pc q' : ℕ) (f k b c : Word w) (cn : ℕ), 120 ≤ pc → pc ≤ 131 →
      C + j < Cm (aS r0 pc q' f k b c cn) := by
    intro j hj pc q' f k b c cn h1 h2
    refine lt_of_lt_of_le ?_ (hCm _ (by rw [hpc pc (by omega)]; exact h1)
      (by rw [hpc pc (by omega)]; exact h2))
    rw [hC]; omega
  have hCw : ∀ j, j ≤ 3 → C + j < 2 ^ w * 2 ^ w := fun j hj => by
    have : C + j ≤ c0 + 12 * q.n := by rw [hC]; omega
    omega
  have g := aS_get (w := w) r0
  have hi1 : (123 + 3 * i - 123) / 3 = i := by omega
  have hi2 : (123 + 3 * i + 1 - 123) / 3 = i := by omega
  have hi3 : (123 + 3 * i + 1 + 1 - 123) / 3 = i := by omega
  have hp1 : (123 + 3 * i - 123) % 3 = 0 := by omega
  have hp2 : (123 + 3 * i + 1 - 123) % 3 = 1 := by omega
  have hp3 : (123 + 3 * i + 1 + 1 - 123) % 3 = 2 := by omega
  have hbg := bAd_ge q (bv q m p) (rv q m p) hl4
  have hS1 := (hSm p hp i hi).1
  have hA0 : 3 * p + i < Sm := by omega
  set V := m (3 * p + i) with hV
  have ea : ctl0 (aS r0 (123 + 3 * i) p z K Bw Rw C) = .read (3 * p + i)
      (fun v => setT (aS r0 (123 + 3 * i) p z K Bw Rw C) (123 + 3 * i + 1) p (id v)
        ((fun _ => K) v) ((fun _ => Bw) v) ((fun _ => Rw) v)) := by
    rw [(hP _ p z K Bw Rw C (by omega) (by omega)).2]
    simp only [ctlB, hpc (123 + 3 * i) (by omega), (g _ p z K Bw Rw C).2.1, hpv,
      (g _ p z K Bw Rw C).2.2.2.1, (g _ p z K Bw Rw C).2.2.2.2.1, (g _ p z K Bw Rw C).2.2.2.2.2]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), hi1, hp1,
      if_pos rfl]
    rfl
  have da := stepR O hw hD r0 (123 + 3 * i) p z K Bw Rw C M (123 + 3 * i + 1) p (by omega)
    (by omega) (hP _ p z K Bw Rw C (by omega) (by omega)).1 (hCw 1 (by omega)) (3 * p + i) id
    (fun _ => K) (fun _ => Bw) (fun _ => Rw) ea hA0
    (by have := hCC 0 (by omega) (123 + 3 * i) p z K Bw Rw C (by omega) (by omega); simpa using this)
  simp only [id, hM] at da
  set vb : Word w := if K = wd w 1 then V else z with hvb
  have eb : ctl0 (aS r0 (123 + 3 * i + 1) p V K Bw Rw (C + 1)) =
      .write (bAd q (bv q m p) (rv q m p) + i) vb
        (setT (aS r0 (123 + 3 * i + 1) p V K Bw Rw (C + 1)) (123 + 3 * i + 1 + 1) p V K Bw Rw) := by
    rw [(hP _ p V K Bw Rw _ (by omega) (by omega)).2]
    simp only [ctlB, hpc (123 + 3 * i + 1) (by omega), (g _ p V K Bw Rw _).2.1, hpv,
      (g _ p V K Bw Rw _).2.2.1, (g _ p V K Bw Rw _).2.2.2.1, (g _ p V K Bw Rw _).2.2.2.2.1,
      (g _ p V K Bw Rw _).2.2.2.2.2, hB, hR]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), hi2, hp2,
      if_neg (by norm_num), if_pos rfl]
  have db := stepW O hw hD r0 (123 + 3 * i + 1) p V K Bw Rw (C + 1) M (123 + 3 * i + 1 + 1) p
    (by omega) (by omega) (hP _ p V K Bw Rw _ (by omega) (by omega)).1 (hCw 2 (by omega))
    (bAd q (bv q m p) (rv q m p) + i) vb V K Bw Rw eb (hSm p hp i hi).1
    (hCC 1 (by omega) _ _ _ _ _ _ _ (by omega) (by omega))
  set vo : Word w := if K = wd w 1 then z else V with hvo
  have ec : ctl0 (aS r0 (123 + 3 * i + 1 + 1) p V K Bw Rw (C + 1 + 1)) =
      .write (q.ovA + 3 * p + i) vo
        (if i < 2 then setT (aS r0 (123 + 3 * i + 1 + 1) p V K Bw Rw (C + 1 + 1))
            (123 + 3 * i + 1 + 1 + 1) p z K Bw Rw
          else setT (aS r0 (123 + 3 * i + 1 + 1) p V K Bw Rw (C + 1 + 1)) 120 (p + 1) z z z z) := by
    rw [(hP _ p V K Bw Rw _ (by omega) (by omega)).2]
    simp only [ctlB, hpc (123 + 3 * i + 1 + 1) (by omega), (g _ p V K Bw Rw _).2.1, hpv,
      (g _ p V K Bw Rw _).2.2.1, (g _ p V K Bw Rw _).2.2.2.1, (g _ p V K Bw Rw _).2.2.2.2.1,
      (g _ p V K Bw Rw _).2.2.2.2.2]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), hi3, hp3,
      if_neg (by norm_num), if_neg (by norm_num)]
  have hmem : Function.update (Function.update M (bAd q (bv q m p) (rv q m p) + i) vb)
      (q.ovA + 3 * p + i) vo = wrW q m p i M := by
    unfold wrW
    by_cases hk : keep q m p
    · have : K = wd w 1 := hK.2 hk
      simp only [hvb, hvo, this, if_true, if_pos hk, hV]
      rfl
    · have : ¬ K = wd w 1 := fun e => hk (hK.1 e)
      simp only [hvb, hvo, if_neg this, if_neg hk, hV]
      rfl
  have hcn : C + 1 + 1 + 1 = c0 + 12 * p + 3 + 3 * (i + 1) := by rw [hC]; ring
  have htr : [(false, 3 * p + i)] ++ ([(true, bAd q (bv q m p) (rv q m p) + i)] ++
      [(true, q.ovA + 3 * p + i)]) = trW q m p i := rfl
  by_cases hi2 : i < 2
  · rw [if_pos hi2] at ec
    rw [if_pos hi2]
    have dc := stepW O hw hD r0 (123 + 3 * i + 1 + 1) p V K Bw Rw (C + 1 + 1)
      (Function.update M (bAd q (bv q m p) (rv q m p) + i) vb) (123 + 3 * i + 1 + 1 + 1) p
      (by omega) (by omega) (hP _ p V K Bw Rw _ (by omega) (by omega)).1 (hCw 3 (by omega))
      (q.ovA + 3 * p + i) vo z K Bw Rw ec (hSm p hp i hi).2
      (hCC 2 (by omega) _ _ _ _ _ _ _ (by omega) (by omega))
    rw [hmem, hcn, show 123 + 3 * i + 1 + 1 + 1 = 126 + 3 * i by omega] at dc
    exact ((da.trans (db.trans dc)).cast htr rfl)
  · rw [if_neg hi2] at ec
    rw [if_neg hi2]
    have dc := stepW O hw hD r0 (123 + 3 * i + 1 + 1) p V K Bw Rw (C + 1 + 1)
      (Function.update M (bAd q (bv q m p) (rv q m p) + i) vb) 120 (p + 1)
      (by omega) (by omega) (hP _ p V K Bw Rw _ (by omega) (by omega)).1 (hCw 3 (by omega))
      (q.ovA + 3 * p + i) vo z z z z ec (hSm p hp i hi).2
      (hCC 2 (by omega) _ _ _ _ _ _ _ (by omega) (by omega))
    rw [hmem, hcn] at dc
    exact ((da.trans (db.trans dc)).cast htr rfl)
theorem iterB (p : ℕ) (hp : p < q.n) :
    DetExec (gM P D Cm Sm ctl0) O
      (aS r0 120 p (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) (c0 + 12 * p))
      (mB q m p)
      (aS r0 120 (p + 1) (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w)
        (c0 + 12 * (p + 1)))
      (mB q m (p + 1)) (trB q m p) 12 := by
  set z := Word.zero w with hz
  set C := c0 + 12 * p with hC
  have hpv : (wd w p).val = p := Nat.mod_eq_of_lt (by omega)
  have hpc : ∀ pc : ℕ, pc < 65536 → ∀ (q' : ℕ) (f k b c : Word w) (cn : ℕ),
      pcv (aS r0 pc q' f k b c cn) = pc := fun pc h q' f k b c cn => aS_pcv hw _ _ _ _ _ _ _ _ h
  have hP : ∀ (pc q' : ℕ) (f k b c : Word w) (cn : ℕ), 120 ≤ pc → pc ≤ 131 →
      P (aS r0 pc q' f k b c cn) = none ∧
        ctl0 (aS r0 pc q' f k b c cn) = ctlB q (aS r0 pc q' f k b c cn) :=
    fun pc q' f k b c cn h1 h2 =>
      hph _ (by rw [hpc pc (by omega)]; exact h1) (by rw [hpc pc (by omega)]; exact h2)
  have hCC : ∀ j, j ≤ 2 → ∀ (pc q' : ℕ) (f k b c : Word w) (cn : ℕ), 120 ≤ pc → pc ≤ 131 →
      C + j < Cm (aS r0 pc q' f k b c cn) := by
    intro j hj pc q' f k b c cn h1 h2
    refine lt_of_lt_of_le ?_ (hCm _ (by rw [hpc pc (by omega)]; exact h1)
      (by rw [hpc pc (by omega)]; exact h2))
    rw [hC]; omega
  have hCw : ∀ j, j ≤ 3 → C + j < 2 ^ w * 2 ^ w := fun j hj => by
    have : C + j ≤ c0 + 12 * q.n := by rw [hC]; omega
    omega
  have g := aS_get (w := w) r0
  have hbg := bAd_ge q (bv q m p) (rv q m p) hl4
  have hS1 := (hSm p hp 0 (by norm_num)).1
  have hβp := hβB p hp
  have fr : ∀ a, a < q.binA → mB q m p a = m a := fun a ha => mB_frame q m a ha hl4 hl5 p
  have hAll : ∀ a, a < q.binA → a < Sm := fun a ha => by
    have h1 : bAd q (bv q m p) (rv q m p) < Sm := by simpa using hS1
    exact lt_of_lt_of_le ha (le_trans hbg h1.le)
  have e1 : ctl0 (aS r0 120 p z z z z C) = .read (q.βA + p)
      (fun v => setT (aS r0 120 p z z z z C) 121 p ((fun _ => z) v) ((fun _ => z) v) (id v)
        ((fun _ => z) v)) := by
    rw [(hP 120 p z z z z C le_rfl (by norm_num)).2]
    simp only [ctlB, hpc 120 (by norm_num), (g 120 p z z z z C).2.1, hpv, if_pos hp, ↓reduceIte, id]
    rfl
  have d1 := stepR O hw hD r0 120 p z z z z C (mB q m p) 121 p (by norm_num) (by norm_num)
    (hP 120 p z z z z C le_rfl (by norm_num)).1 (hCw 1 (by omega)) (q.βA + p) (fun _ => z)
    (fun _ => z) id (fun _ => z) e1 (hAll _ (by omega))
    (by have := hCC 0 (by omega) 120 p z z z z C le_rfl (by norm_num); simpa using this)
  simp only [id, fr (q.βA + p) (by omega)] at d1
  set Bw := m (q.βA + p) with hBw
  have e2 : ctl0 (aS r0 121 p z z Bw z (C + 1)) = .read (q.rkA + p)
      (fun v => setT (aS r0 121 p z z Bw z (C + 1)) 122 p ((fun _ => z) v) ((fun _ => z) v)
        ((fun _ => Bw) v) (id v)) := by
    rw [(hP 121 p z z Bw z _ (by norm_num) (by norm_num)).2]
    simp only [ctlB, hpc 121 (by norm_num), (g 121 p z z Bw z _).2.1, hpv,
      (g 121 p z z Bw z _).2.2.2.2.1, ↓reduceIte, Nat.reduceEqDiff, id]
    rfl
  have d2 := stepR O hw hD r0 121 p z z Bw z (C + 1) (mB q m p) 122 p (by norm_num) (by norm_num)
    (hP 121 p z z Bw z _ (by norm_num) (by norm_num)).1 (hCw 2 (by omega)) (q.rkA + p) (fun _ => z)
    (fun _ => z) (fun _ => Bw) id e2 (hAll _ (by omega))
    (hCC 1 (by omega) _ _ _ _ _ _ _ (by norm_num) (by norm_num))
  simp only [id, fr (q.rkA + p) (by omega)] at d2
  set Rw := m (q.rkA + p) with hRw
  have hbv : Bw.val = bv q m p := rfl
  have e3 : ctl0 (aS r0 122 p z z Bw Rw (C + 1 + 1)) = .read (q.LA + bv q m p)
      (fun v => setT (aS r0 122 p z z Bw Rw (C + 1 + 1)) 123 p ((fun _ => z) v)
        ((fun v : Word w => kw q.μ Rw.val v.val) v) ((fun _ => Bw) v) ((fun _ => Rw) v)) := by
    rw [(hP 122 p z z Bw Rw _ (by norm_num) (by norm_num)).2]
    simp only [ctlB, hpc 122 (by norm_num), (g 122 p z z Bw Rw _).2.1, hpv,
      (g 122 p z z Bw Rw _).2.2.2.2.1, (g 122 p z z Bw Rw _).2.2.2.2.2, ↓reduceIte,
      Nat.reduceEqDiff, hbv]
    rfl
  have d3 := stepR O hw hD r0 122 p z z Bw Rw (C + 1 + 1) (mB q m p) 123 p (by norm_num)
    (by norm_num) (hP 122 p z z Bw Rw _ (by norm_num) (by norm_num)).1 (hCw 3 (by omega))
    (q.LA + bv q m p) (fun _ => z) (fun v : Word w => kw q.μ Rw.val v.val) (fun _ => Bw)
    (fun _ => Rw) e3 (hAll _ (by omega)) (hCC 2 (by omega) _ _ _ _ _ _ _ (by norm_num) (by norm_num))
  simp only [fr (q.LA + bv q m p) (by omega)] at d3
  set Kw : Word w := kw q.μ Rw.val (m (q.LA + bv q m p)).val with hKw
  have hK : Kw = wd w 1 ↔ keep q m p := kw_eq hw _ _ _
  have w0 := wordB O q hw hD hph hnw m r0 c0 hcw hCm hSm hl0 hl1 hl2 hl3 hl4 hl5 hβB p 0 hp
    (by norm_num) Kw Bw Rw hK rfl rfl (mB q m p) (fr _ (by omega))
  have w1 := wordB O q hw hD hph hnw m r0 c0 hcw hCm hSm hl0 hl1 hl2 hl3 hl4 hl5 hβB p 1 hp
    (by norm_num) Kw Bw Rw hK rfl rfl (wrW q m p 0 (mB q m p))
    (by rw [wrW_frame q m _ _ _ _ (by omega) hl4 hl5, fr _ (by omega)])
  have w2 := wordB O q hw hD hph hnw m r0 c0 hcw hCm hSm hl0 hl1 hl2 hl3 hl4 hl5 hβB p 2 hp
    (by norm_num) Kw Bw Rw hK rfl rfl (wrW q m p 1 (wrW q m p 0 (mB q m p)))
    (by rw [wrW_frame q m _ _ _ _ (by omega) hl4 hl5, wrW_frame q m _ _ _ _ (by omega) hl4 hl5,
      fr _ (by omega)])
  simp only [show (0 : ℕ) < 2 by norm_num, show (1 : ℕ) < 2 by norm_num,
    show ¬ (2 : ℕ) < 2 by norm_num, if_true, if_false] at w0 w1 w2
  have e01 : c0 + 12 * p + 3 + 3 * 0 = C + 1 + 1 + 1 := by rw [hC]
  have e02 : c0 + 12 * p + 3 + 3 * (0 + 1) = c0 + 12 * p + 3 + 3 * 1 := rfl
  have e12 : c0 + 12 * p + 3 + 3 * (1 + 1) = c0 + 12 * p + 3 + 3 * 2 := rfl
  have e3' : c0 + 12 * p + 3 + 3 * (2 + 1) = c0 + 12 * (p + 1) := by ring
  rw [e01] at w0
  rw [e02] at w0
  rw [e12] at w1
  rw [e3'] at w2
  have := d1.trans (d2.trans (d3.trans (w0.trans (w1.trans w2))))
  exact this.cast (by simp [trB]) rfl
theorem passB :
    DetExec (gM P D Cm Sm ctl0) O
      (aS r0 120 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) c0) m
      (aS r0 140 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) (c0 + 12 * q.n))
      (mB q m q.n) ((List.range q.n).flatMap (trB q m)) (q.n * 12 + 1) := by
  set z := Word.zero w with hz
  have hit := DetExec.iter (M := gM P D Cm Sm ctl0) (O := O)
    (fun j => aS r0 120 j z z z z (c0 + 12 * j)) (fun j => mB q m j) (trB q m) 12 q.n
    (fun j hj => iterB O q hw hD hph hnw m r0 c0 hcw hCm hSm hl0 hl1 hl2 hl3 hl4 hl5 hβB j hj)
  simp only [Nat.mul_zero, Nat.add_zero] at hit
  have hpv : (wd w q.n).val = q.n := Nat.mod_eq_of_lt hnw
  have hpc := aS_pcv hw r0 120 q.n z z z z (c0 + 12 * q.n) (by norm_num)
  have hP := hph _ (by rw [hpc]) (by rw [hpc]; norm_num)
  have e : ctl0 (aS r0 120 q.n z z z z (c0 + 12 * q.n)) = .sample 1 Nat.one_pos
      (fun _ => setT (aS r0 120 q.n z z z z (c0 + 12 * q.n)) 140 0 z z z z) := by
    rw [hP.2]
    simp only [ctlB, hpc, (aS_get r0 120 q.n z z z z _).2.1, hpv, lt_irrefl, ↓reduceIte]
    rfl
  have d := stepS (Cm := Cm) (Sm := Sm) O hw hD r0 120 q.n z z z z (c0 + 12 * q.n) (mB q m q.n)
    140 0 (by norm_num) (by norm_num) hP.1 (by omega) z z z z e
  have h0 : mB q m 0 = m := rfl
  rw [h0] at hit
  exact (hit.trans d).cast (by simp) rfl
end pass
end CombX.RouteB
end
section
set_option autoImplicit false
namespace CombX.Mult
open OptBins OblivCircuit
theorem dec_le (N b : ℕ) (x : Fin ((b + 1) ^ N)) : dec N b x ≤ N := by
  unfold dec; have := ((finSigmaFinEquiv (n := blk N b)).symm (Fin.cast (blk_sum N b).symm x)).1.2
  omega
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
namespace CombX.Loop
open OblivRAM OblivRAMLib OblivRAMLib.Machine
variable {w K : ℕ}
theorem loopLaw_length {α : Type} (κ : List α → PMF α) (τ : List α → α → Trace) :
    ∀ k h p, p ∈ (loopLaw κ τ k h).support → p.1.length = h.length + k := by
  intro k
  induction k with
  | zero => intro h p hp; simp [loopLaw] at hp; subst hp; rfl
  | succ k ih =>
    intro h p hp
    simp only [loopLaw, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hp
    obtain ⟨x, -, q, hq, rfl⟩ := hp
    rw [ih _ _ hq]; simp; omega
end CombX.Loop
end
section
set_option autoImplicit false
namespace CombX.Samp
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.Mult CombX.Loop
variable {w : ℕ}
theorem dec'_val (N b : ℕ) (x : Fin ((b + 1) ^ N)) : dec' N b x.val = dec N b x := by
  unfold dec'; rw [dif_pos x.2]
theorem op_sample_eq {m m' : ℕ} (h : m = m') (hm : 0 < m) (hm' : 0 < m')
    (nx : Fin m → Regs w 990) (nx' : Fin m' → Regs w 990)
    (hn : ∀ i : Fin m, nx i = nx' (Fin.cast h i)) : Op.sample m hm nx = Op.sample m' hm' nx' := by
  subst h; congr; funext i; exact hn i
theorem memL_snoc (q : RS) (mem : Mem w) (h : List ℕ) (l : ℕ) :
    Function.update (memL q mem h) (q.LA + h.length) (wd w l) = memL q mem (h ++ [l]) := by
  funext a
  simp only [Function.update_apply, memL, List.length_append, List.length_singleton]
  by_cases ha : a = q.LA + h.length
  · subst ha
    rw [if_pos rfl, if_pos (by omega), Nat.add_sub_cancel_left, List.getD_append_right _ _ _ _ le_rfl,
      Nat.sub_self]
    rfl
  · rw [if_neg ha]
    by_cases h1 : q.LA ≤ a ∧ a < q.LA + h.length
    · rw [if_pos h1, if_pos (by omega), List.getD_append _ _ _ _ (by omega)]
    · rw [if_neg h1, if_neg (by omega)]
theorem memL_nil (q : RS) (mem : Mem w) : memL q mem [] = mem := by
  funext a; simp only [memL, List.length_nil, Nat.add_zero]; rw [if_neg (by omega)]
theorem memL_frame (q : RS) (mem : Mem w) (h : List ℕ) (a : ℕ)
    (ha : a < q.LA ∨ q.LA + h.length ≤ a) : memL q mem h a = mem a := by
  unfold memL; rw [if_neg (by omega)]
theorem run_loop_lt {K' : ℕ} {α : Type} (N : Machine w K') (O : Oracle w)
    (st : List α → Regs w K' × Mem w) (κ : List α → PMF α) (τ : List α → α → Trace) (c K : ℕ)
    (hstep : ∀ h F, h.length < K → N.run O (c + F) (st h).1 (st h).2 =
      (κ h).bind fun x => (N.run O F (st (h ++ [x])).1 (st (h ++ [x])).2).map
        (Machine.appendOut (τ h x))) :
    ∀ k h F, h.length + k ≤ K → N.run O (k * c + F) (st h).1 (st h).2 =
      (loopLaw κ τ k h).bind fun p => (N.run O F (st p.1).1 (st p.1).2).map
        (Machine.appendOut p.2) := by
  intro k
  induction k with
  | zero =>
    intro h F _
    simp only [Nat.zero_mul, Nat.zero_add, loopLaw, PMF.pure_bind]
    conv_lhs => rw [← PMF.map_id (N.run O F (st h).1 (st h).2)]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
  | succ k ih =>
    intro h F hk
    rw [show (k + 1) * c + F = c + (k * c + F) by ring, hstep h _ (by omega), loopLaw,
      PMF.bind_bind]
    congr 1; funext x
    rw [ih _ _ (by simp; omega), PMF.map_bind, PMF.bind_map]
    congr 1; funext p
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
theorem loopLaw_samp (q : RS) :
    ∀ k (h : List ℕ), h.length + k = q.B →
      loopLaw (fun h => kd (q.nK - h.sum) (q.B - h.length - 1))
        (fun h _ => [(true, q.LA + h.length)]) k h =
      (seqL k (q.nK - h.sum)).map fun t =>
        (h ++ t, (List.range k).map fun i => (true, q.LA + h.length + i)) := by
  intro k
  induction k with
  | zero =>
    intro h _
    simp only [loopLaw, seqL, PMF.pure_map, List.append_nil, List.range_zero, List.map_nil]
  | succ k ih =>
    intro h hk
    rw [loopLaw, seqL, PMF.map_bind, show q.B - h.length - 1 = k by omega]
    congr 1; funext x
    have hs : q.nK - (h ++ [x]).sum = q.nK - h.sum - x := by simp [Nat.sub_sub]
    rw [ih _ (by simp; omega), hs, PMF.map_comp, PMF.map_comp]
    congr 1; funext t
    simp only [Function.comp_apply, List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append, Prod.mk.injEq, true_and]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    omega
theorem bcs {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha]; simp
theorem seqL_len : ∀ (B N : ℕ) (t : List ℕ), t ∈ (seqL B N).support → t.length = B := by
  intro B
  induction B with
  | zero => intro N t ht; simp [seqL] at ht; simp [ht]
  | succ B ih =>
    intro N t ht
    simp only [seqL, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ht
    obtain ⟨l, -, t', ht', rfl⟩ := ht
    simp [ih _ _ ht']
section phase
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (q : RS) (hw : 16 ≤ w)
  (hD : ∀ s, pcv s ≠ 0 → D s = false)
  (hph : ∀ s, 110 ≤ pcv s → pcv s ≤ 113 → P s = none ∧ ctl0 s = ctlS q s)
  (hnK : q.nK < 2 ^ w) (hBw : q.B < 2 ^ w) (hLA : q.LA + q.B ≤ Sm)
  (r0 : Regs w 990) (c0 : ℕ) (hcw : c0 + q.B + 1 < 2 ^ w * 2 ^ w)
  (hCm : ∀ s, 110 ≤ pcv s → pcv s ≤ 113 → c0 + q.B ≤ Cm s)
include hw hD hph hnK hBw hLA hcw hCm
def stS (h : List ℕ) : Regs w 990 :=
  aS r0 112 h.length (wd w (q.nK - h.sum)) (Word.zero w) (Word.zero w) (Word.zero w)
    (c0 + h.length)
omit hw hD hph hnK hBw hLA hcw hCm in
theorem stS_def (h : List ℕ) : stS q r0 c0 h = aS r0 112 h.length (wd w (q.nK - h.sum))
    (Word.zero w) (Word.zero w) (Word.zero w) (c0 + h.length) := rfl
theorem iterS (mem : Mem w) (h : List ℕ) (hh : h.length < q.B) (F : ℕ) :
    (gM P D Cm Sm ctl0).run O (2 + F) (stS q r0 c0 h) (memL q mem h) =
      (kd (q.nK - h.sum) (q.B - h.length - 1)).bind fun l =>
        ((gM P D Cm Sm ctl0).run O F (stS q r0 c0 (h ++ [l])) (memL q mem (h ++ [l]))).map
          (Machine.appendOut [(true, q.LA + h.length)]) := by
  have hNK : q.nK - h.sum ≤ q.nK := Nat.sub_le _ _
  have e2 : ∀ l, stS q r0 c0 (h ++ [l]) = aS r0 112 (h.length + 1) (wd w (q.nK - h.sum - l))
      (Word.zero w) (Word.zero w) (Word.zero w) (c0 + h.length + 1) := by
    intro l; rw [stS_def]
    simp only [List.length_append, List.length_singleton, List.sum_append, List.sum_cons,
      List.sum_nil, Nat.add_zero, Nat.sub_sub, Nat.add_assoc]
  simp only [e2, ← memL_snoc]
  rw [stS_def]
  generalize h.length = j at hh ⊢
  generalize q.nK - h.sum = N at hNK ⊢
  have hNv : (wd w N).val = N := Nat.mod_eq_of_lt (by omega)
  have hjv : (wd w j).val = j := Nat.mod_eq_of_lt (by omega)
  have g := aS_get (w := w) r0
  have hpc : ∀ pc : ℕ, pc < 65536 → ∀ (q' : ℕ) (f k b c : Word w) (cn : ℕ),
      pcv (aS r0 pc q' f k b c cn) = pc := fun pc h q' f k b c cn => aS_pcv hw _ _ _ _ _ _ _ _ h
  have hP : ∀ (pc q' : ℕ) (f k b c : Word w) (cn : ℕ), 110 ≤ pc → pc ≤ 113 →
      P (aS r0 pc q' f k b c cn) = none ∧
        ctl0 (aS r0 pc q' f k b c cn) = ctlS q (aS r0 pc q' f k b c cn) :=
    fun pc q' f k b c cn h1 h2 =>
      hph _ (by rw [hpc pc (by omega)]; exact h1) (by rw [hpc pc (by omega)]; exact h2)
  have hcn : cnt (aS r0 112 j (wd w N) (Word.zero w) (Word.zero w) (Word.zero w) (c0 + j)) =
      c0 + j := aS_cnt _ _ _ _ _ _ _ _ (by omega)
  have e : ctlS q (aS r0 112 j (wd w N) (Word.zero w) (Word.zero w) (Word.zero w) (c0 + j)) =
      .sample ((q.B - j - 1 + 1) ^ N) (by positivity)
        (fun x => setT (aS r0 112 j (wd w N) (Word.zero w) (Word.zero w) (Word.zero w) (c0 + j))
          113 j (wd w N) (wd w (dec' N (q.B - j - 1) x.val)) (Word.zero w) (Word.zero w)) := by
    unfold ctlS
    simp only [hpc 112 (by norm_num), (g _ _ _ _ _ _ _).2.1, hjv,
      show (112 : ℕ) ≠ 110 by norm_num, if_false, if_true, if_pos hh]
    refine op_sample_eq (by simp only [(g _ _ _ _ _ _ _).2.1, (g _ _ _ _ _ _ _).2.2.1, hjv, hNv])
      _ _ _ _ fun i => ?_
    simp only [(g _ _ _ _ _ _ _).2.1, (g _ _ _ _ _ _ _).2.2.1, hjv, hNv, Fin.val_cast]
  have hst : (gM P D Cm Sm ctl0).step
      (aS r0 112 j (wd w N) (Word.zero w) (Word.zero w) (Word.zero w) (c0 + j)) =
      .sample ((q.B - j - 1 + 1) ^ N) (by positivity)
        (fun x => fixS D (aS r0 113 j (wd w N) (wd w (dec' N (q.B - j - 1) x.val)) (Word.zero w)
          (Word.zero w) (c0 + j)) (c0 + j)) := by
    simp only [gM]
    rw [callM_step_ctl _ _ _ (hP 112 _ _ _ _ _ _ (by norm_num) (by norm_num)).1,
      (hP 112 _ _ _ _ _ _ (by norm_num) (by norm_num)).2, e]
    simp only [guardOp, hcn, setT_setCnt]
  rw [show 2 + F = (1 + F) + 1 by omega, run_succ_sample _ O _ _ _ hst]
  conv_rhs => rw [kd, PMF.bind_map]
  congr 1; funext x
  simp only [Function.comp_apply, dec'_val]
  have hlN : dec N (q.B - j - 1) x ≤ N := dec_le _ _ _
  generalize dec N (q.B - j - 1) x = l at hlN ⊢
  have hlv : (wd w l).val = l := Nat.mod_eq_of_lt (by omega)
  rw [fixS_aS hw hD _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num)]
  have ew : ctl0 (aS r0 113 j (wd w N) (wd w l) (Word.zero w) (Word.zero w) (c0 + j)) =
      .write (q.LA + j) (wd w l) (setT (aS r0 113 j (wd w N) (wd w l) (Word.zero w) (Word.zero w)
        (c0 + j)) 112 (j + 1) (wd w (N - l)) (Word.zero w) (Word.zero w) (Word.zero w)) := by
    rw [(hP 113 _ _ _ _ _ _ (by norm_num) (by norm_num)).2]
    unfold ctlS
    simp only [hpc 113 (by norm_num), (g _ _ _ _ _ _ _).2.1, (g _ _ _ _ _ _ _).2.2.1,
      (g _ _ _ _ _ _ _).2.2.2.1, hjv, hNv, hlv, show (113 : ℕ) ≠ 110 by norm_num,
      show (113 : ℕ) ≠ 112 by norm_num, if_false, if_true]
  have dw := stepW O hw hD r0 113 j (wd w N) (wd w l) (Word.zero w) (Word.zero w) (c0 + j)
    (memL q mem h) 112 (j + 1) (by norm_num) (by norm_num)
    (hP 113 _ _ _ _ _ _ (by norm_num) (by norm_num)).1 (by omega)
    (q.LA + j) (wd w l) (wd w (N - l)) (Word.zero w) (Word.zero w) (Word.zero w) ew (show q.LA + j < Sm by omega)
    (show c0 + j < Cm (aS r0 113 j (wd w N) (wd w l) (Word.zero w) (Word.zero w) (c0 + j)) by
      have := hCm (aS r0 113 j (wd w N) (wd w l) (Word.zero w) (Word.zero w) (c0 + j))
          (by rw [hpc 113 (by norm_num)]; norm_num) (by rw [hpc 113 (by norm_num)]);
      omega)
  rw [run_det dw F]
theorem sampPhase (mem : Mem w) (F : ℕ) :
    (gM P D Cm Sm ctl0).run O (1 + (q.B * 2 + (1 + F)))
        (aS r0 110 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) c0) mem =
      (seqL q.B q.nK).bind fun t =>
        ((gM P D Cm Sm ctl0).run O F
          (aS r0 120 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) (c0 + q.B))
          (memL q mem t)).map (Machine.appendOut (trS q)) := by
  have hpc : ∀ pc : ℕ, pc < 65536 → ∀ (q' : ℕ) (f k b c : Word w) (cn : ℕ),
      pcv (aS r0 pc q' f k b c cn) = pc := fun pc h q' f k b c cn => aS_pcv hw _ _ _ _ _ _ _ _ h
  have hP : ∀ (pc q' : ℕ) (f k b c : Word w) (cn : ℕ), 110 ≤ pc → pc ≤ 113 →
      P (aS r0 pc q' f k b c cn) = none ∧
        ctl0 (aS r0 pc q' f k b c cn) = ctlS q (aS r0 pc q' f k b c cn) :=
    fun pc q' f k b c cn h1 h2 =>
      hph _ (by rw [hpc pc (by omega)]; exact h1) (by rw [hpc pc (by omega)]; exact h2)
  have g := aS_get (w := w) r0
  have e0 : ctl0 (aS r0 110 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) c0) =
      .sample 1 Nat.one_pos (fun _ => setT (aS r0 110 0 (Word.zero w) (Word.zero w) (Word.zero w)
        (Word.zero w) c0) 112 0 (wd w q.nK) (Word.zero w) (Word.zero w) (Word.zero w)) := by
    rw [(hP 110 _ _ _ _ _ _ le_rfl (by norm_num)).2]
    unfold ctlS; rw [hpc 110 (by norm_num)]; rfl
  have d0 := stepS (Cm := Cm) (Sm := Sm) O hw hD r0 110 0 (Word.zero w) (Word.zero w)
    (Word.zero w) (Word.zero w) c0 mem 112 0 (by norm_num)
    (by norm_num) (hP 110 _ _ _ _ _ _ le_rfl (by norm_num)).1 (by omega) (wd w q.nK)
    (Word.zero w) (Word.zero w) (Word.zero w) e0
  rw [show 1 + (q.B * 2 + (1 + F)) = 1 + (q.B * 2 + (1 + F)) from rfl, run_det d0]
  have h0 : aS r0 112 0 (wd w q.nK) (Word.zero w) (Word.zero w) (Word.zero w) c0 =
      stS q r0 c0 [] := by rw [stS_def]; simp
  rw [h0]
  conv_lhs => rw [← memL_nil q mem]
  have hl := run_loop_lt (gM P D Cm Sm ctl0) O (fun h => (stS q r0 c0 h, memL q mem h))
    (fun h => kd (q.nK - h.sum) (q.B - h.length - 1)) (fun h _ => [(true, q.LA + h.length)]) 2 q.B
    (fun h F hh => iterS O q hw hD hph hnK hBw hLA r0 c0 hcw hCm mem h hh F) q.B [] (1 + F)
    (by simp)
  simp only at hl
  rw [hl, loopLaw_samp q q.B [] (by simp), PMF.bind_map, PMF.map_bind]
  simp only [List.sum_nil, Nat.sub_zero]
  refine bcs _ _ _ fun t ht => ?_
  have htl := seqL_len _ _ _ ht
  simp only [Function.comp_apply, List.nil_append, List.length_nil, Nat.add_zero]
  have hBv : (wd w q.B).val = q.B := Nat.mod_eq_of_lt hBw
  rw [stS_def, htl]
  have e1 : ctl0 (aS r0 112 q.B (wd w (q.nK - t.sum)) (Word.zero w) (Word.zero w) (Word.zero w)
      (c0 + q.B)) = .sample 1 Nat.one_pos (fun _ => setT (aS r0 112 q.B (wd w (q.nK - t.sum))
      (Word.zero w) (Word.zero w) (Word.zero w) (c0 + q.B)) 120 0 (Word.zero w) (Word.zero w)
      (Word.zero w) (Word.zero w)) := by
    rw [(hP 112 _ _ _ _ _ _ (by norm_num) (by norm_num)).2]
    unfold ctlS
    simp only [hpc 112 (by norm_num), (g _ _ _ _ _ _ _).2.1, hBv, lt_irrefl]
    rfl
  have d1 := stepS (Cm := Cm) (Sm := Sm) O hw hD r0 112 q.B (wd w (q.nK - t.sum)) (Word.zero w)
    (Word.zero w) (Word.zero w) (c0 + q.B) (memL q mem t) 120 0 (by norm_num) (by norm_num)
    (hP 112 _ _ _ _ _ _ (by norm_num) (by norm_num)).1 (by omega) (Word.zero w) (Word.zero w)
    (Word.zero w) (Word.zero w) e1
  rw [run_det d1, appendOut_nil]; simp only [PMF.map_id]
  rfl
end phase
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
def Mset (n B μ : ℕ) (L : ℕ → ℕ) : Set (Role n B μ) := fun r =>
  match r with
  | Sum.inl (j, t) => t.val < L j.val
  | Sum.inr q => q.val + ∑ j ∈ Finset.range B, L j < n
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
theorem range_rho (hβ : ∀ p < n, β p < B) (hG : ∀ j < B, L j ≤ cntL β n j ∧ L j ≤ μ) :
    Set.range (rho L β hβ (μ := μ)) = Mset n B μ L := by
  ext r
  constructor
  · rintro ⟨p, rfl⟩
    unfold rho
    split_ifs with h
    · exact h.1
    · show ovr μ L β p + ∑ j ∈ Finset.range B, L j < n
      have h1 := ovr_total L β hβ hG
      have h2 : ovr μ L β p < ovr μ L β n := cntP_lt _ p.2 h
      omega
  · intro hr
    rcases r with ⟨j, t⟩ | q
    · have ht : t.val < L j.val := hr
      have hj := hG j.val j.2
      obtain ⟨p, hpn, hpj, hpt⟩ := cntP_surj (fun x => β x = j.val) n t.val (by
        show t.val < cntL β n j.val; omega)
      have e : rk β p = t.val := by rw [rk_eq, hpj]; exact hpt
      have hk : kp μ L β p := ⟨by rw [e, hpj]; exact ht, by rw [e]; exact t.2⟩
      refine ⟨⟨p, hpn⟩, ?_⟩
      unfold rho
      rw [dif_pos hk]
      congr 1
      exact Prod.ext (Fin.ext hpj) (Fin.ext e)
    · have hq : q.val + ∑ j ∈ Finset.range B, L j < n := hr
      have h1 := ovr_total L β hβ hG
      obtain ⟨p, hpn, hpk, hpq⟩ := cntP_surj (fun x => ¬ kp μ L β x) n q.val (by
        show q.val < ovr μ L β n; omega)
      refine ⟨⟨p, hpn⟩, ?_⟩
      unfold rho
      rw [dif_neg hpk]
      exact congrArg Sum.inr (Fin.ext hpq)
theorem perm_of_range {N : ℕ} {R : Type*} (f g : Fin N → R) (hf : Function.Injective f)
    (hg : Function.Injective g) (h : Set.range f = Set.range g) :
    ∃ τ : Equiv.Perm (Fin N), f = g ∘ ⇑τ := by
  refine ⟨(Equiv.ofInjective f hf).trans ((Equiv.setCongr h).trans (Equiv.ofInjective g hg).symm),
    funext fun x => ?_⟩
  simp only [Function.comp_apply, Equiv.trans_apply]
  have := Equiv.apply_ofInjective_symm hg ((Equiv.setCongr h) ((Equiv.ofInjective f hf) x))
  rw [this]
  simp
theorem range_comp_eq {N : ℕ} {R : Type*} [Finite R] (r₀ : Fin N → R) (a : R ≃ R)
    (ha : ∀ k, ∃ k', a (r₀ k) = r₀ k') : Set.range (⇑a ∘ r₀) = Set.range r₀ := by
  classical
  have hsub : Set.range (⇑a ∘ r₀) ⊆ Set.range r₀ := by
    rintro _ ⟨k, rfl⟩; obtain ⟨k', hk'⟩ := ha k; exact ⟨k', hk'.symm⟩
  have hfin : (Set.range r₀).Finite := Set.finite_range r₀
  refine Set.eq_of_subset_of_ncard_le hsub ?_ hfin
  rw [Set.range_comp, Set.ncard_image_of_injective _ a.injective]
theorem role_inv {N : ℕ} {R : Type} [Finite R] (r₀ : Fin N → R) (hr : Function.Injective r₀)
    (a : R ≃ R) (ha : ∀ k, ∃ k', a (r₀ k) = r₀ k') :
    (PMF.uniformOfFintype (Equiv.Perm (Fin N))).map (fun σ : Equiv.Perm (Fin N) => ⇑a ∘ r₀ ∘ ⇑σ) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin N))).map (fun σ : Equiv.Perm (Fin N) => r₀ ∘ ⇑σ) := by
  obtain ⟨κ, hκ⟩ := perm_of_range (⇑a ∘ r₀) r₀ (a.injective.comp hr) hr (range_comp_eq r₀ a ha)
  have e : (fun σ : Equiv.Perm (Fin N) => ⇑a ∘ r₀ ∘ ⇑σ) =
      (fun σ : Equiv.Perm (Fin N) => r₀ ∘ ⇑σ) ∘ ⇑(Equiv.mulLeft κ) := by
    funext σ
    simp only [Function.comp_apply, Equiv.coe_mulLeft, Equiv.Perm.coe_mul]
    rw [← Function.comp_assoc, hκ]; rfl
  rw [e, ← PMF.map_comp, OblivRAMLib.uniform_map_equiv]
theorem role_avg {N : ℕ} {R : Type} [Finite R] (r₀ : Fin N → R) (hr : Function.Injective r₀)
    (ν : PMF (R ≃ R)) (hν : ∀ a ∈ ν.support, ∀ k, ∃ k', a (r₀ k) = r₀ k') :
    (PMF.uniformOfFintype (Equiv.Perm (Fin N))).map (fun σ : Equiv.Perm (Fin N) => r₀ ∘ ⇑σ) =
      ν.bind fun a => (PMF.uniformOfFintype (Equiv.Perm (Fin N))).map (fun σ : Equiv.Perm (Fin N) => ⇑a ∘ r₀ ∘ ⇑σ) := by
  symm
  calc ν.bind (fun a => (PMF.uniformOfFintype (Equiv.Perm (Fin N))).map (fun σ : Equiv.Perm (Fin N) => ⇑a ∘ r₀ ∘ ⇑σ))
      = ν.bind (fun _ => (PMF.uniformOfFintype (Equiv.Perm (Fin N))).map (fun σ : Equiv.Perm (Fin N) => r₀ ∘ ⇑σ)) := by
        apply CombX.Samp.bcs
        intro a ha
        exact role_inv r₀ hr a (hν a ha)
    _ = _ := PMF.bind_const _ _
end CombX.Roles
end
section
set_option autoImplicit false
namespace CombX.RouteC
open OblivRAM OblivRAMLib CombX.RouteA CombX.RouteB
variable {w : ℕ}
theorem slot_lt (st B b x : ℕ) (hb : b < B) (hx : x < st) : st * b + x < st * B := by
  have : st * (b + 1) ≤ st * B := Nat.mul_le_mul_left _ hb
  rw [Nat.mul_add, Nat.mul_one] at this; omega
theorem slot_inj0 (st b x b' x' : ℕ) (hx : x < st) (hx' : x' < st)
    (h : st * b + x = st * b' + x') : b = b' ∧ x = x' := by
  have hμ : 0 < st := by omega
  have e1 : (st * b + x) / st = b := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hμ, Nat.div_eq_of_lt hx, Nat.zero_add]
  have e2 : (st * b' + x') / st = b' := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hμ, Nat.div_eq_of_lt hx', Nat.zero_add]
  have hb : b = b' := by rw [← e1, ← e2, h]
  subst hb
  exact ⟨rfl, by omega⟩
theorem slot_inj (μ st b r b' r' i i' : ℕ) (hst : 3 * μ ≤ st) (hr : r < μ) (hr' : r' < μ)
    (hi : i < 3) (hi' : i' < 3)
    (h : st * b + 3 * r + i = st * b' + 3 * r' + i') : b = b' ∧ r = r' ∧ i = i' := by
  have := slot_inj0 st b (3 * r + i) b' (3 * r' + i') (by omega) (by omega) (by omega)
  exact ⟨this.1, by omega, by omega⟩
section content
variable (q : RB) (m : Mem w)
  (hst : 3 * q.μ ≤ q.st) (hl1 : q.binA + q.st * q.B ≤ q.scr) (hl2 : q.scr + 3 ≤ q.ovA)
  (hβB : ∀ p < q.n, bv q m p < q.B)
theorem wrW_apply (p i : ℕ) (mm : Mem w) (a : ℕ) :
    wrW q m p i mm a =
      if a = q.ovA + 3 * p + i then (if keep q m p then Word.zero w else m (3 * p + i))
      else if a = bAd q (bv q m p) (rv q m p) + i then
        (if keep q m p then m (3 * p + i) else Word.zero w)
      else mm a := by
  unfold wrW; simp only [Function.update_apply]
include hst hl1 hl2 hβB
theorem bAd_lt (p : ℕ) (hp : p < q.n) : bAd q (bv q m p) (rv q m p) + 3 ≤ q.ovA := by
  unfold bAd
  split_ifs with h
  · have := slot_lt q.st q.B _ (3 * rv q m p + 2) (hβB p hp) (by omega); omega
  · omega
omit hst hl1 hl2 hβB in
theorem mB_stable (a p : ℕ) :
    ∀ P, p ≤ P → (∀ p', p ≤ p' → p' < P → ∀ i < 3,
      a ≠ q.ovA + 3 * p' + i ∧ a ≠ bAd q (bv q m p') (rv q m p') + i) →
      mB q m P a = mB q m p a := by
  intro P
  induction P with
  | zero => intro hp _; rw [Nat.le_zero.mp hp]
  | succ P ih =>
    intro hp hno
    by_cases hpP : p = P + 1
    · rw [hpP]
    have h0 := hno P (by omega) (by omega) 0 (by norm_num)
    have h1 := hno P (by omega) (by omega) 1 (by norm_num)
    have h2 := hno P (by omega) (by omega) 2 (by norm_num)
    simp only [mB]
    rw [wrW_apply, if_neg h2.1, if_neg h2.2, wrW_apply, if_neg h1.1, if_neg h1.2, wrW_apply,
      if_neg h0.1, if_neg h0.2]
    exact ih (by omega) fun p' h1 h2 i hi => hno p' h1 (by omega) i hi
theorem mB_own (p i : ℕ) (hp : p < q.n) (hi : i < 3) :
    mB q m (p + 1) (bAd q (bv q m p) (rv q m p) + i) =
        (if keep q m p then m (3 * p + i) else Word.zero w) ∧
      mB q m (p + 1) (q.ovA + 3 * p + i) = (if keep q m p then Word.zero w else m (3 * p + i)) := by
  have hlt := bAd_lt q m hst hl1 hl2 hβB p hp
  simp only [mB]
  constructor
  · interval_cases i <;> simp only [wrW_apply] <;>
      (repeat rw [if_neg (by omega)]) <;> (try rw [if_pos rfl]) <;> (try simp only [if_true])
  · have h3 : q.ovA ≤ q.ovA + 3 * p := Nat.le_add_right _ _
    interval_cases i <;> simp only [wrW_apply] <;>
      (repeat rw [if_neg (by omega)]) <;> (try rw [if_pos rfl]) <;> (try rfl) <;>
      (repeat rw [if_neg (by omega)]) <;> (try rw [if_pos rfl])
variable (hinj : ∀ p p', p < q.n → p' < q.n → bv q m p = bv q m p' → rv q m p = rv q m p' → p = p')
include hinj
theorem mB_slot (p i : ℕ) (hp : p < q.n) (hi : i < 3) (hr : rv q m p < q.μ) :
    mB q m q.n (q.binA + q.st * bv q m p + 3 * rv q m p + i) =
      if keep q m p then m (3 * p + i) else Word.zero w := by
  have ha : bAd q (bv q m p) (rv q m p) = q.binA + q.st * bv q m p + 3 * rv q m p := by
    unfold bAd; rw [if_pos hr]
  have hsl := slot_lt q.st q.B _ (3 * rv q m p + 2) (hβB p hp) (by omega)
  rw [mB_stable q m _ (p + 1) q.n (by omega), ← ha, (mB_own q m hst hl1 hl2 hβB p i hp hi).1]
  intro p' hp1 hp2 i' hi'
  have hlt := bAd_lt q m hst hl1 hl2 hβB p' (by omega)
  constructor
  · omega
  · intro e
    unfold bAd at e
    split_ifs at e with hr'
    · have := slot_inj q.μ q.st (bv q m p) (rv q m p) (bv q m p') (rv q m p') i i' hst hr hr' hi
        hi' (by omega)
      have := hinj p p' hp (by omega) this.1 this.2.1
      omega
    · omega
theorem mB_free (j t i : ℕ) (hj : j < q.B) (ht : t < q.μ) (hi : i < 3)
    (hno : ∀ p < q.n, ¬ (bv q m p = j ∧ rv q m p = t)) :
    mB q m q.n (q.binA + q.st * j + 3 * t + i) = m (q.binA + q.st * j + 3 * t + i) := by
  have hsl := slot_lt q.st q.B _ (3 * t + 2) hj (by omega)
  rw [mB_stable q m _ 0 q.n (by omega)]
  · rfl
  intro p' _ hp2 i' hi'
  have hlt := bAd_lt q m hst hl1 hl2 hβB p' hp2
  constructor
  · omega
  · intro e
    unfold bAd at e
    split_ifs at e with hr'
    · have := slot_inj q.μ q.st j t (bv q m p') (rv q m p') i i' hst ht hr' hi hi' (by omega)
      exact hno p' hp2 ⟨this.1.symm, this.2.1.symm⟩
    · omega
theorem mB_ov (p i : ℕ) (hp : p < q.n) (hi : i < 3) :
    mB q m q.n (q.ovA + 3 * p + i) = if keep q m p then Word.zero w else m (3 * p + i) := by
  rw [mB_stable q m _ (p + 1) q.n (by omega), (mB_own q m hst hl1 hl2 hβB p i hp hi).2]
  intro p' hp1 hp2 i' hi'
  have hlt := bAd_lt q m hst hl1 hl2 hβB p' (by omega)
  constructor
  · omega
  · omega
end content
theorem rank_inj (β : ℕ → ℕ) (p p' : ℕ) (hb : β p = β p')
    (hr : cntL β p (β p) = cntL β p' (β p')) : p = p' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : cntL β (p + 1) (β p) ≤ cntL β p' (β p) := by
      unfold cntL
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr h))
    rw [cntL_succ, if_pos rfl] at this
    rw [hb] at this hr; omega
  · have : cntL β (p' + 1) (β p') ≤ cntL β p (β p') := by
      unfold cntL
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr h))
    rw [cntL_succ, if_pos rfl] at this
    rw [hb] at hr; omega
end CombX.RouteC
end
section
set_option autoImplicit false
namespace CombX.RouteAll
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.RouteB CombX.RouteC CombX.Samp CombX.Mult
variable {w : ℕ}
theorem seqL_mem_le : ∀ (B N : ℕ) (t : List ℕ), t ∈ (seqL B N).support → ∀ x ∈ t, x ≤ N := by
  intro B
  induction B with
  | zero => intro N t ht; simp [seqL] at ht; simp [ht]
  | succ B ih =>
    intro N t ht
    simp only [seqL, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ht
    obtain ⟨l, hl, t', ht', rfl⟩ := ht
    have hlN : l ≤ N := by
      simp only [kd, PMF.support_map, Set.mem_image] at hl
      obtain ⟨x, -, rfl⟩ := hl
      exact dec_le _ _ _
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · omega
    · have := ih _ _ ht' x h; omega
section mem
variable (q : RL) (β : ℕ → ℕ) (mem0 : Mem w) (t : List ℕ)
  (hnw : q.n < 2 ^ w) (hβ : ∀ p, β p < q.B) (hBw : q.B < 2 ^ w)
include hnw hβ hBw
theorem bv_eq (p : ℕ) (hp : p < q.n) : bv q.qB (mR q β mem0 t) p = β p := by
  unfold bv mR
  rw [memL_frame _ _ _ _ (Or.inl (by simp [RL.qB, RL.qS, RL.βA, RL.LA]; omega))]
  unfold mA
  rw [if_pos (by simp [RL.qB, RL.qA]; omega)]
  simp only [RL.qB, RL.qA, Nat.add_sub_cancel_left]
  exact Nat.mod_eq_of_lt (by have := hβ p; omega)
theorem rv_eq (p : ℕ) (hp : p < q.n) : rv q.qB (mR q β mem0 t) p = cntL β p (β p) := by
  unfold rv mR
  rw [memL_frame _ _ _ _ (Or.inl (by simp [RL.qB, RL.qS, RL.rkA, RL.LA]; omega))]
  unfold mA
  rw [if_neg (by simp [RL.qB, RL.qA, RL.βA, RL.rkA]), if_pos (by simp [RL.qB, RL.qA]; omega)]
  simp only [RL.qB, RL.qA, Nat.add_sub_cancel_left]
  exact Nat.mod_eq_of_lt (by have := cntL_le β p (β p); omega)
theorem Lv_eq (p : ℕ) (hp : p < q.n) (ht : t.length = q.B) (hK : ∀ x ∈ t, x < 2 ^ w) :
    Lv q.qB (mR q β mem0 t) p = t.getD (β p) 0 := by
  unfold Lv
  rw [bv_eq q β mem0 t hnw hβ hBw p hp]
  unfold mR memL
  have := hβ p
  rw [if_pos (by simp [RL.qB, RL.qS, ht]; omega)]
  simp only [RL.qB, RL.qS, Nat.add_sub_cancel_left]
  have hlt : t.getD (β p) 0 < 2 ^ w := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hK _ (List.getElem_mem _)
  exact Nat.mod_eq_of_lt hlt
theorem hinj_route : ∀ p p', p < q.n → p' < q.n → bv q.qB (mR q β mem0 t) p =
    bv q.qB (mR q β mem0 t) p' → rv q.qB (mR q β mem0 t) p = rv q.qB (mR q β mem0 t) p' →
    p = p' := by
  intro p p' hp hp' h1 h2
  rw [bv_eq q β mem0 t hnw hβ hBw p hp, bv_eq q β mem0 t hnw hβ hBw p' hp'] at h1
  rw [rv_eq q β mem0 t hnw hβ hBw p hp, rv_eq q β mem0 t hnw hβ hBw p' hp'] at h2
  exact rank_inj β p p' h1 (by rw [h2])
theorem trB_indep (p : ℕ) (hp : p < q.n) :
    trB q.qB (mR q β mem0 t) p =
      [(false, q.βA + p), (false, q.rkA + p), (false, q.LA + β p)] ++
        (List.range 3).flatMap fun i =>
          [(false, 3 * p + i), (true, bAd q.qB (β p) (cntL β p (β p)) + i),
            (true, q.ovA + 3 * p + i)] := by
  unfold trB trW
  rw [bv_eq q β mem0 t hnw hβ hBw p hp, rv_eq q β mem0 t hnw hβ hBw p hp]
  simp [List.range_succ, RL.qB]
end mem
section run
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (q : RL) (hw : 16 ≤ w)
  (hD : ∀ s, pcv s ≠ 0 → D s = false)
  (hphA : ∀ s, 100 ≤ pcv s → pcv s ≤ 106 → P s = none ∧ ctl0 s = ctlA q.qA s)
  (hphS : ∀ s, 110 ≤ pcv s → pcv s ≤ 113 → P s = none ∧ ctl0 s = ctlS q.qS s)
  (hphB : ∀ s, 120 ≤ pcv s → pcv s ≤ 131 → P s = none ∧ ctl0 s = ctlB q.qB s)
  (hnw : q.n < 2 ^ w) (hBw : q.B < 2 ^ w) (hnK : q.nK < 2 ^ w) (hW0 : 3 * q.n ≤ q.W0)
  (hst : 3 * q.μ ≤ q.st)
  (hSm : q.top ≤ Sm) (r0 : Regs w 990) (c0 : ℕ)
  (hcw : c0 + 18 * q.n + q.B + 1 < 2 ^ w * 2 ^ w)
  (hCm : ∀ s, 100 ≤ pcv s → pcv s ≤ 131 → c0 + 18 * q.n + q.B ≤ Cm s)
  (mem0 : Mem w) (h0 : ∀ a, q.cntA ≤ a → a < q.cntA + q.B → mem0 a = Word.zero w)
include hw hD hphA hphS hphB hnw hBw hnK hW0 hst hSm hcw hCm h0
theorem routeRun (F : ℕ) :
    (gM P D Cm Sm ctl0).run O
        ((q.n * 7 + 1) + (1 + (q.B * 2 + (1 + ((q.n * 12 + 1) + F)))))
        (aS r0 100 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) c0) mem0 =
      (seqL q.B q.nK).bind fun t =>
        ((gM P D Cm Sm ctl0).run O F
          (aS r0 140 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w)
            (c0 + 6 * q.n + q.B + 12 * q.n))
          (mB q.qB (mR q (βf q.qA O mem0) mem0 t) q.n)).map
          (Machine.appendOut (trAll q (βf q.qA O mem0))) := by
  have hdA := passA (P := P) (D := D) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) O q.qA hw hD hphA hnw hBw
    (by simp [RL.qA, RL.βA]; omega) (by simp [RL.qA, RL.βA, RL.rkA])
    (by simp [RL.qA, RL.rkA, RL.cntA]; omega)
    (by simp [RL.qA, RL.cntA, RL.top, RL.ovA, RL.scr, RL.binA] at hSm ⊢; omega) r0 mem0 c0 h0
    (by simp only [RL.qA]; omega)
    (fun s h1 h2 => by have := hCm s (by omega) (by omega); simp [RL.qA]; omega)
  have hA : (RL.qA q).n = q.n := rfl
  rw [hA] at hdA
  rw [run_det hdA]
  set β := βf q.qA O mem0 with hβdef
  have hβ : ∀ p, β p < q.B := fun p => Nat.mod_lt _ q.hB
  have hS := sampPhase (P := P) (D := D) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) O q.qS hw hD hphS hnK
    hBw (by simp [RL.qS, RL.LA, RL.top, RL.ovA, RL.scr, RL.binA] at hSm ⊢; omega) r0
    (c0 + 6 * q.n) (by simp [RL.qS]; omega)
    (fun s h1 h2 => by have := hCm s (by omega) (by omega); simp [RL.qS]; omega)
    (mA q.qA β mem0 q.n) ((q.n * 12 + 1) + F)
  have hSB : (RL.qS q).B = q.B := rfl
  have hSK : (RL.qS q).nK = q.nK := rfl
  rw [hSB, hSK] at hS
  rw [hS, PMF.map_bind]
  refine bcs _ _ _ fun t ht => ?_
  have htl : t.length = q.B := seqL_len _ _ _ ht
  have hK : ∀ x ∈ t, x < 2 ^ w := by
    intro x hx
    have := seqL_mem_le _ _ _ ht x hx
    omega
  have hdB := passB (P := P) (D := D) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) O q.qB hw hD hphB hnw
    (mR q β mem0 t) r0 (c0 + 6 * q.n + q.B) (by simp [RL.qB]; omega)
    (fun s h1 h2 => by have := hCm s (by omega) (by omega); simp [RL.qB]; omega)
    (by
      intro p hp i hi
      have hb := bv_eq q β mem0 t hnw hβ hBw p hp
      simp only [RL.qB] at hp
      have hlt := bAd_lt q.qB (mR q β mem0 t) hst (by simp [RL.qB, RL.scr]) (by simp [RL.qB, RL.ovA])
        (fun p hp => by rw [bv_eq q β mem0 t hnw hβ hBw p hp]; exact hβ p) p hp
      simp [RL.qB, RL.top, RL.ovA] at hSm hlt ⊢
      omega)
    (by simp [RL.qB, RL.βA]; omega) (by simp [RL.qB, RL.βA, RL.rkA])
    (by simp [RL.qB, RL.rkA, RL.LA]; omega) (by simp [RL.qB, RL.LA, RL.binA]; omega)
    (by simp [RL.qB, RL.binA, RL.scr]) (by simp [RL.qB, RL.binA, RL.ovA, RL.scr]; omega)
    (fun p hp => by rw [bv_eq q β mem0 t hnw hβ hBw p hp]; exact hβ p)
  have hB' : (RL.qB q).n = q.n := rfl
  rw [hB'] at hdB
  rw [show (gM P D Cm Sm ctl0).run O ((q.n * 12 + 1) + F) = _ from rfl, mR] at *
  have hL : (List.range q.n).flatMap (trB q.qB (mR q β mem0 t)) =
      (List.range q.n).flatMap fun p =>
        [(false, q.βA + p), (false, q.rkA + p), (false, q.LA + β p)] ++
          (List.range 3).flatMap fun i =>
            [(false, 3 * p + i), (true, bAd q.qB (β p) (cntL β p (β p)) + i),
              (true, q.ovA + 3 * p + i)] :=
    List.flatMap_congr fun p hp => trB_indep q β mem0 t hnw hβ hBw p (List.mem_range.mp hp)
  rw [mR] at hL
  rw [run_det hdB, PMF.map_comp, PMF.map_comp, appendOut_appendOut, appendOut_appendOut, hL]
  unfold trAll
  simp only [List.append_assoc]
end run
end CombX.RouteAll
end
section
set_option autoImplicit false
namespace CombX.RoleMem
open OblivRAM CombX.RouteA CombX.RouteB CombX.RouteC CombX.RouteAll CombX.Roles
variable {w : ℕ}
section
variable (q : RL) (β : ℕ → ℕ) (mem0 : Mem w) (t : List ℕ)
  (hnw : q.n < 2 ^ w) (hβ : ∀ p, β p < q.B) (hBw : q.B < 2 ^ w)
  (ht : t.length = q.B) (hK : ∀ x ∈ t, x < 2 ^ w) (hst : 3 * q.μ ≤ q.st) (hW : 3 * q.n ≤ q.W0)
include ht in
theorem mR_hi (a : ℕ) (ha : q.binA ≤ a) : mR q β mem0 t a = mem0 a := by
  unfold mR
  simp only [RL.binA] at ha
  rw [CombX.Samp.memL_frame _ _ _ _ (Or.inr (by simp only [RL.qS, RL.LA]; rw [ht]; omega))]
  unfold mA
  rw [if_neg (by simp only [RL.qA, RL.βA]; omega), if_neg (by simp only [RL.qA, RL.rkA]; omega),
    if_neg (by simp only [RL.qA, RL.cntA]; omega)]
include hW in
theorem mR_rec (p i : ℕ) (hp : p < q.n) (hi : i < 3) : mR q β mem0 t (3 * p + i) = mem0 (3 * p + i) := by
  unfold mR
  rw [CombX.Samp.memL_frame _ _ _ _ (Or.inl (by simp only [RL.qS, RL.LA]; omega))]
  unfold mA
  rw [if_neg (by simp only [RL.qA, RL.βA]; omega), if_neg (by simp only [RL.qA, RL.rkA]; omega),
    if_neg (by simp only [RL.qA, RL.cntA]; omega)]
include hnw hβ hBw ht hK in
theorem keep_iff (p : ℕ) (hp : p < q.n) : keep q.qB (mR q β mem0 t) p ↔ kp q.μ (Lf t) β p := by
  unfold keep kp
  rw [rv_eq q β mem0 t hnw hβ hBw p hp, Lv_eq q β mem0 t hnw hβ hBw p hp ht hK]
  rfl
theorem layout1 : q.qB.binA + q.qB.st * q.qB.B ≤ q.qB.scr := by
  simp [RL.qB, RL.scr]
theorem layout2 : q.qB.scr + 3 ≤ q.qB.ovA := by
  simp [RL.qB, RL.ovA]
include hnw hβ hBw ht hK hst hW in
theorem mRt_kept (p i : ℕ) (hp : p < q.n) (hi : i < 3) (hk : kp q.μ (Lf t) β p) :
    mRt q β mem0 t (q.binA + q.st * β p + 3 * rk β p + i) = mem0 (3 * p + i) := by
  have hβB : ∀ p < q.qB.n, bv q.qB (mR q β mem0 t) p < q.qB.B := fun p hp => by
    rw [bv_eq q β mem0 t hnw hβ hBw p hp]; exact hβ p
  have e := mB_slot q.qB (mR q β mem0 t) hst (layout1 q) (layout2 q) hβB
    (hinj_route q β mem0 t hnw hβ hBw) p i hp hi (by
      rw [rv_eq q β mem0 t hnw hβ hBw p hp]; exact hk.2)
  rw [bv_eq q β mem0 t hnw hβ hBw p hp, rv_eq q β mem0 t hnw hβ hBw p hp,
    if_pos ((keep_iff q β mem0 t hnw hβ hBw ht hK p hp).mpr hk),
    mR_rec q β mem0 t hW p i hp hi] at e
  exact e
include hnw hβ hBw ht hK hst in
theorem mRt_empty (j s i : ℕ) (hj : j < q.B) (hs : s < q.μ) (hi : i < 3)
    (hno : ∀ p < q.n, ¬ (β p = j ∧ rk β p = s ∧ kp q.μ (Lf t) β p))
    (hz : ∀ a, q.W0 ≤ a → mem0 a = Word.zero w) :
    mRt q β mem0 t (q.binA + q.st * j + 3 * s + i) = Word.zero w := by
  have hβB : ∀ p < q.qB.n, bv q.qB (mR q β mem0 t) p < q.qB.B := fun p hp => by
    rw [bv_eq q β mem0 t hnw hβ hBw p hp]; exact hβ p
  by_cases hex : ∃ p < q.n, β p = j ∧ rk β p = s
  · obtain ⟨p, hp, hpj, hps⟩ := hex
    have hnk : ¬ kp q.μ (Lf t) β p := fun hk => hno p hp ⟨hpj, hps, hk⟩
    have e := mB_slot q.qB (mR q β mem0 t) hst (layout1 q) (layout2 q) hβB
      (hinj_route q β mem0 t hnw hβ hBw) p i hp hi (by
        rw [rv_eq q β mem0 t hnw hβ hBw p hp]; show rk β p < q.μ; rw [hps]; exact hs)
    rw [bv_eq q β mem0 t hnw hβ hBw p hp, rv_eq q β mem0 t hnw hβ hBw p hp,
      if_neg (fun h => hnk ((keep_iff q β mem0 t hnw hβ hBw ht hK p hp).mp h))] at e
    unfold mRt
    rw [← hpj, ← hps]
    exact e
  · have e := mB_free q.qB (mR q β mem0 t) hst (layout1 q) (layout2 q) hβB
      (hinj_route q β mem0 t hnw hβ hBw) j s i hj hs hi (fun p hp h => hex ⟨p, hp, by
        rw [bv_eq q β mem0 t hnw hβ hBw p hp, rv_eq q β mem0 t hnw hβ hBw p hp] at h
        exact h⟩)
    unfold mRt
    have e' : mB q.qB (mR q β mem0 t) q.n (q.binA + q.st * j + 3 * s + i) =
        mR q β mem0 t (q.binA + q.st * j + 3 * s + i) := e
    rw [e', mR_hi q β mem0 t ht _ (by omega)]
    exact hz _ (by simp only [RL.binA]; omega)
include hnw hβ hBw ht hK hst hW in
theorem mRt_ov (p i : ℕ) (hp : p < q.n) (hi : i < 3) :
    mRt q β mem0 t (q.ovA + 3 * p + i) =
      if kp q.μ (Lf t) β p then Word.zero w else mem0 (3 * p + i) := by
  have hβB : ∀ p < q.qB.n, bv q.qB (mR q β mem0 t) p < q.qB.B := fun p hp => by
    rw [bv_eq q β mem0 t hnw hβ hBw p hp]; exact hβ p
  have e := mB_ov q.qB (mR q β mem0 t) hst (layout1 q) (layout2 q) hβB
    (hinj_route q β mem0 t hnw hβ hBw) p i hp hi
  unfold mRt
  have e' : mB q.qB (mR q β mem0 t) q.n (q.ovA + 3 * p + i) =
      if keep q.qB (mR q β mem0 t) p then Word.zero w else mR q β mem0 t (3 * p + i) := e
  rw [e', mR_rec q β mem0 t hW p i hp hi]
  by_cases hk : kp q.μ (Lf t) β p
  · rw [if_pos ((keep_iff q β mem0 t hnw hβ hBw ht hK p hp).mpr hk), if_pos hk]
  · rw [if_neg (fun h => hk ((keep_iff q β mem0 t hnw hβ hBw ht hK p hp).mp h)), if_neg hk]
theorem mRt_lo (a : ℕ) (ha : a < q.W0) : mRt q β mem0 t a = mem0 a := by
  unfold mRt
  rw [mB_frame q.qB _ a (by simp only [RL.qB, RL.binA]; omega)
    (by simp only [RL.qB, RL.scr]; omega) (by simp only [RL.qB, RL.ovA, RL.scr]; omega)]
  unfold mR
  rw [CombX.Samp.memL_frame _ _ _ _ (Or.inl (by simp only [RL.qS, RL.LA]; omega))]
  unfold mA
  rw [if_neg (by simp only [RL.qA, RL.βA]; omega), if_neg (by simp only [RL.qA, RL.rkA]; omega),
    if_neg (by simp only [RL.qA, RL.cntA]; omega)]
end
end CombX.RoleMem
end
section
set_option autoImplicit false
namespace CombX.Place
open OblivCircuit PerfORAM PerfORAM.Circ
variable {w : ℕ}
theorem placeC_arity {c0 : Circuit (Word w)} {K : ℕ} (h : c0.MaxArity K) (hK : 1 ≤ K) (s n : ℕ) :
    (placeC c0 s n).MaxArity K := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact renC_arity h _ _ g hg
  · exact (fillC_arity _ _ _ g hg).trans hK
theorem placeC_sample {c0 : Circuit (Word w)} {M : ℕ} (h : c0.MaxSample M) (hM : 1 ≤ M) (s n : ℕ) :
    (placeC c0 s n).MaxSample M := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact renC_sample h _ _ g hg
  · rw [fillC_det _ _ _ g hg]; exact hM
theorem placeC_addr (c0 : Circuit (Word w)) (s n : ℕ) :
    ∀ g ∈ placeC c0 s n, ∀ i, g.addr i < s * n + c0.cost := by
  intro g hg i
  rcases List.mem_append.mp hg with hg | hg
  · exact cmpC_addr_lt c0 (s * n) g hg i
  · exact (fillC_addr _ _ _ g hg i).2
def tapeOf (c0 : Circuit (Word w)) (s n : ℕ) (t : (placeC c0 s n).Tape) : c0.Tape :=
  tapeRen _ _ c0 (tapeAppend (cmpC c0 (s * n)) (fillC (s * n) c0.cost (Word.zero w)) t).1
theorem place_run (c0 : Circuit (Word w)) (s n : ℕ) (hs : 0 < s) (t : (placeC c0 s n).Tape)
    (mem : ℕ → Word w) (hz : ∀ a, s * n ≤ a → a < s * n + c0.cost → mem a = Word.zero w) :
    (placeC c0 s n).run t mem =
      writeRecs mem 0 (OptShuffle.output c0 (tapeOf c0 s n t) (readRecs w s n 0 mem)) := by
  rw [run_append, run_fillC]
  funext a
  unfold writeRecs
  by_cases hf : s * n ≤ a ∧ a < s * n + c0.cost
  · rw [if_pos hf, dif_neg (by omega), hz a hf.1 hf.2]
  · rw [if_neg hf]
    by_cases hb : a < s * n
    · rw [cmpC_spec c0 (s * n) (Word.zero w) _ _ hz a hb, dif_pos (by omega)]
      have hv : (fun b => if b < s * n then mem b else Word.zero w) =
          loadRecs (readRecs w s n 0 mem) := by
        have := readRecs_view_load (S := 0) (n := n) hs mem
        simp only [Nat.add_zero] at this
        exact this
      rw [hv]
      unfold OptShuffle.output readRecs tapeOf
      congr 1
      have := Nat.div_add_mod a s
      simp only [Nat.sub_zero, Nat.zero_add]; omega
    · rw [cmpC_frame c0 (s * n) _ _ a (by omega), dif_neg (by omega)]
end CombX.Place
end
section
namespace PerfORAM
open OblivRAM OblivRAMLib
variable {w K : ℕ}
def prependOut (t : Trace) : Option (Regs w K × Mem w × Trace) → Option (Regs w K × Mem w × Trace) :=
  Option.map fun x => (x.1, x.2.1, t ++ x.2.2)
theorem prependOut_nil : (prependOut (w := w) (K := K) []) = id := by
  funext x; cases x <;> simp [prependOut]
theorem prependOut_append (t1 t2 : Trace) :
    (prependOut (w := w) (K := K) t1) ∘ prependOut t2 = prependOut (t1 ++ t2) := by
  funext x; cases x <;> simp [prependOut]
theorem _root_.OblivRAMLib.DetExec.run_prefix {M : Machine w K} {O : Oracle w} {r m r' m' t k}
    (h : DetExec M O r m r' m' t k) :
    ∀ f, M.run O (k + f) r m = (M.run O f r' m').map (prependOut t) := by
  induction h with
  | refl r m => intro f; simp [prependOut_nil, PMF.map_id]
  | @read r m a nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_read M O _ _ _ hs, ih f, PMF.map_comp]
    congr 1; funext x; cases x <;> simp [prependOut]
  | @write r m a v nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_write M O _ _ _ hs, ih f, PMF.map_comp]
    congr 1; funext x; cases x <;> simp [prependOut]
  | @skip r m hk nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_skip M O _ _ _ hs, ih f]
  | @query r m x nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_query M O _ _ _ hs, ih f]
end PerfORAM
end
section
set_option autoImplicit false
namespace SmallX.EmbedR960
open OblivRAM OblivRAMLib PerfORAM
variable {w : ℕ}
theorem circTrace_length (c : Circ w) : (circTrace c).length = 2 * OblivCircuit.Circuit.cost c := by
  induction c with
  | nil => simp [circTrace, OblivCircuit.Circuit.cost]
  | cons g c ih =>
    simp only [circTrace, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]; simp [gateTrace, OblivCircuit.Circuit.cost]; ring
theorem ofNat_val {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := Nat.mod_eq_of_lt h
theorem vReg_val {j : ℕ} (hj : j < 960) : (vReg j).val = 3 + j := by
  simp [vReg, Nat.mod_eq_of_lt (show 3 + j < 963 by omega)]
theorem vReg_scratch {j : ℕ} (hj : j < 512) : Scratch (vReg j) := by
  left; rw [vReg_val (by omega)]; omega
theorem vReg_ne_J {j : ℕ} (hj : j < 512) : vReg j ≠ iJ := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iJ] at this; omega
theorem vReg_ne_R {j : ℕ} (hj : j < 512) : vReg j ≠ iR := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iR] at this; omega
theorem vReg_ne_G {j : ℕ} (hj : j < 512) : vReg j ≠ iG := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iG] at this; omega
theorem vReg_ne_Gh {j : ℕ} (hj : j < 512) : vReg j ≠ iGh := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iGh] at this; omega
theorem vReg_inj {i j : ℕ} (hi : i < 512) (hj : j < 512) (h : vReg i = vReg j) : i = j := by
  have := congrArg Fin.val h; rw [vReg_val (by omega), vReg_val (by omega)] at this; omega
theorem kept_ne_scratch {i j : Fin (960 + 3)} (hi : KeptR i) (hj : Scratch j) : i ≠ j := by
  rintro rfl; exact hi.1 hj
theorem idx_upd (r : Rg w) (i : Fin (960 + 3)) (v : Word w) (h1 : i ≠ iG) (h2 : i ≠ iGh) :
    idx (Function.update r i v) = idx r := by
  unfold idx; rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2)]
theorem scratch_ne_G {i : Fin (960 + 3)} (h : Scratch i) : i ≠ iG := by
  rcases h with h | rfl | rfl
  · intro e; subst e; simp [iG] at h
  · decide
  · decide
theorem scratch_ne_Gh {i : Fin (960 + 3)} (h : Scratch i) : i ≠ iGh := by
  rcases h with h | rfl | rfl
  · intro e; subst e; simp [iGh] at h
  · decide
  · decide
theorem idx_setIdx (r : Rg w) (n : ℕ) (hn : n < 2 ^ w * 2 ^ w) : idx (setIdx r n) = n := by
  unfold idx setIdx
  rw [Function.update_self, Function.update_of_ne (by decide : iG ≠ iGh), Function.update_self]
  rw [ofNat_val (Nat.mod_lt _ (Nat.two_pow_pos w)), ofNat_val (Nat.div_lt_of_lt_mul hn)]
  exact Nat.div_add_mod' n (2 ^ w)
theorem setIdx_idx (r : Rg w) : setIdx r (idx r) = r := by
  have hlt : (r iG).val < 2 ^ w := (r iG).isLt
  have h1 : idx r % 2 ^ w = (r iG).val := by unfold idx; rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hlt
  have h2 : idx r / 2 ^ w = (r iGh).val := by
    unfold idx; rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt hlt, add_zero]
  funext i
  unfold setIdx
  by_cases hi : i = iGh
  · subst hi; rw [Function.update_self, h2]; exact Fin.ext (ofNat_val (r iGh).isLt)
  · rw [Function.update_of_ne hi]
    by_cases hi' : i = iG
    · subst hi'; rw [Function.update_self, h1]; exact Fin.ext (ofNat_val hlt)
    · rw [Function.update_of_ne hi']
theorem setIdx_setIdx (r : Rg w) (a b : ℕ) : setIdx (setIdx r a) b = setIdx r b := by
  funext i; unfold setIdx
  by_cases hi : i = iGh
  · subst hi; simp
  · by_cases hi' : i = iG
    · subst hi'; simp [Function.update_of_ne (by decide : iG ≠ iGh)]
    · simp [Function.update_of_ne hi, Function.update_of_ne hi']
theorem setIdx_kept (r : Rg w) (n : ℕ) (i : Fin (960 + 3)) (h1 : i ≠ iG) (h2 : i ≠ iGh) :
    setIdx r n i = r i := by
  unfold setIdx; rw [Function.update_of_ne h2, Function.update_of_ne h1]
def Clean (r : Rg w) : Prop := ∀ i, Scratch i → r i = Word.zero w
noncomputable def memW (g : G w) (mem : Mem w) (ρ : Fin g.m) : ℕ → Mem w
  | 0 => mem
  | j + 1 => if h : j < g.k then
      Function.update (memW g mem ρ j) (g.addr ⟨j, h⟩) (g.f (fun i => mem (g.addr i)) ρ ⟨j, h⟩)
    else memW g mem ρ j
theorem memW_apply (g : G w) (mem : Mem w) (ρ : Fin g.m) :
    ∀ j ≤ g.k, ∀ a, memW g mem ρ j a =
      if h : ∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a then
        g.f (fun i => mem (g.addr i)) ρ (Classical.choose h) else mem a := by
  intro j
  induction j with
  | zero => intro _ a; simp [memW]
  | succ j ih =>
    intro hj a
    simp only [memW, dif_pos (show j < g.k by omega)]
    by_cases ha : g.addr ⟨j, by omega⟩ = a
    · subst ha
      rw [Function.update_self]
      have hex : ∃ i : Fin g.k, (i : ℕ) < j + 1 ∧ g.addr i = g.addr ⟨j, by omega⟩ :=
        ⟨⟨j, by omega⟩, by simp, rfl⟩
      rw [dif_pos hex]
      have := (Classical.choose_spec hex).2
      rw [g.addr_inj this]
    · rw [Function.update_of_ne (Ne.symm ha), ih (by omega) a]
      have hiff : (∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a) ↔
          (∃ i : Fin g.k, (i : ℕ) < j + 1 ∧ g.addr i = a) := by
        constructor
        · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
        · rintro ⟨i, hi, h⟩
          refine ⟨i, ?_, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hi
          · exfalso; apply ha; rw [← h]; congr 1; exact Fin.ext hi.symm
      by_cases hex : ∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a
      · rw [dif_pos hex, dif_pos (hiff.mp hex)]
        congr 1
        exact g.addr_inj ((Classical.choose_spec hex).2.trans (Classical.choose_spec (hiff.mp hex)).2.symm)
      · rw [dif_neg hex, dif_neg (fun h => hex (hiff.mpr h))]
theorem memW_full (g : G w) (mem : Mem w) (ρ : Fin g.m) : memW g mem ρ g.k = g.apply mem ρ := by
  funext a
  rw [memW_apply g mem ρ g.k le_rfl a]
  unfold OblivCircuit.Gate.apply
  have hiff : (∃ i : Fin g.k, (i : ℕ) < g.k ∧ g.addr i = a) ↔ (∃ i, g.addr i = a) :=
    ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
  by_cases hex : ∃ i, g.addr i = a
  · rw [dif_pos (hiff.mpr hex), dif_pos hex]
    congr 1
    exact g.addr_inj ((Classical.choose_spec (hiff.mpr hex)).2.trans (Classical.choose_spec hex).symm)
  · rw [dif_neg (fun h => hex (hiff.mp h)), dif_neg hex]
section run
variable (c : Circ w) (M : Machine w 960) (O : Oracle w) (Q : Rg w → Prop)
  (hQ : ∀ r r' : Rg w, (∀ i, KeptR i → r' i = r i) → Q r → Q r')
  (hM : ∀ r, Q r → gateAt c (idx r) ≠ none → M.step r = embedStep c r)
include hQ hM in
theorem gate_run (g : G w) (gi : ℕ) (hg : gateAt c gi = some g) (hk : g.k ≤ 512)
    (hm : g.m ≤ 2 ^ w) (h2k : 2 * g.k + 2 < 2 ^ w) (_hgi : gi + 1 < 2 ^ w * 2 ^ w)
    (r : Rg w) (mem : Mem w) (hQr : Q r) (hC : Clean r) (hG : idx r = gi) :
    ∀ f, M.run O (2 * g.k + 2 + f) r mem =
      (PMF.uniformOfFintype (Fin g.m)).bind fun ρ =>
        (M.run O f (setIdx r (gi + 1)) (g.apply mem ρ)).map (prependOut (gateTrace g)) := by
  have hJGh : iJ ≠ iGh := by decide
  have hJG : iJ ≠ iG := by decide
  have hRG : iR ≠ iG := by decide
  have hRGh : iR ≠ iGh := by decide
  have hRJ : iR ≠ iJ := by decide
  have hgn : gateAt c gi ≠ none := by rw [hg]; simp
  have hJ0 : (r iJ).val = 0 := by rw [hC iJ (Or.inr (Or.inr rfl))]; rfl
  have hread : ∀ j ≤ g.k, ∃ rj, DetExec M O r mem rj mem
      ((List.range j).map (fun i => (false, addrN g i))) j ∧ idx rj = gi ∧ (rj iJ).val = j ∧
      (∀ i < j, rj (vReg i) = mem (addrN g i)) ∧ (∀ i, i ≠ iJ → (∀ i' < j, i ≠ vReg i') → rj i = r i) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨r, by simpa using DetExec.refl _ _, hG, hJ0, fun i hi => by omega,
        fun _ _ _ => rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨rj, hex, hG', hJ', hV, hKp⟩ := ih (by omega)
      have hQj : Q rj := hQ r rj (fun i hi => hKp i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
        (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))) hQr
      have hs : M.step rj = .read (g.addr ⟨j, by omega⟩)
          (fun v => Function.update (Function.update rj (vReg j) v) iJ (Word.ofNat w (j + 1))) := by
        rw [hM rj hQj (by rw [hG']; exact hgn)]
        have hj' : (rj iJ).val < g.k := by omega
        simp only [embedStep, hG', hg, dif_pos hj']
        simp only [hJ']
      refine ⟨_, (hex.trans (DetExec.read hs (DetExec.refl _ _))).cast ?_ rfl, ?_, ?_, ?_, ?_⟩
      · simp [List.range_succ, addrN, show j < g.k by omega]
      · rw [idx_upd _ _ _ hJG hJGh, idx_upd _ _ _ (vReg_ne_G (by omega)) (vReg_ne_Gh (by omega)), hG']
      · rw [Function.update_self]; exact ofNat_val (by omega)
      · intro i hi
        rw [Function.update_of_ne (vReg_ne_J (by omega))]
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; simp [addrN, show i < g.k by omega]
        · rw [Function.update_of_ne, hV i (by omega)]
          intro h; exact hij (vReg_inj (by omega) (by omega) h)
      · intro i hi1 hi2
        rw [Function.update_of_ne hi1, Function.update_of_ne (hi2 j (by omega)),
          hKp i hi1 (fun i' hi' => hi2 i' (by omega))]
  obtain ⟨rk, hexk, hGk, hJk, hVk, hKk⟩ := hread g.k le_rfl
  have hQk : Q rk := hQ r rk (fun i hi => hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
    (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))) hQr
  have hsamp : M.step rk = .sample g.m g.m_pos (fun ρ => Function.update (Function.update rk iR
      (Word.ofNat w ρ.val)) iJ (Word.ofNat w (g.k + 1))) := by
    rw [hM rk hQk (by rw [hGk]; exact hgn)]
    simp only [embedStep, hGk, hg, dif_neg (show ¬ (rk iJ).val < g.k by omega), dif_pos hJk]
  intro f
  rw [show 2 * g.k + 2 + f = g.k + ((g.k + 1 + f) + 1) by omega, hexk.run_prefix,
    Machine.run_succ_sample M O _ _ _ hsamp, PMF.map_bind]
  congr 1; funext ρ
  set r0 := Function.update (Function.update rk iR (Word.ofNat w ρ.val)) iJ (Word.ofNat w (g.k + 1))
    with hr0
  have hrho : rhoOf g r0 = ρ := by
    unfold rhoOf
    have : (r0 iR).val = ρ.val := by
      rw [hr0, Function.update_of_ne hRJ, Function.update_self]; exact ofNat_val (lt_of_lt_of_le ρ.isLt hm)
    rw [dif_pos (by rw [this]; exact ρ.isLt)]; exact Fin.ext this
  have hwrite : ∀ j ≤ g.k, ∃ r', DetExec M O r0 mem r' (memW g mem ρ j)
      ((List.range j).map (fun i => (true, addrN g i))) j ∧ idx r' = gi ∧
      (r' iJ).val = g.k + 1 + j ∧ ∀ i, i ≠ iJ → r' i = r0 i := by
    intro j
    induction j with
    | zero => intro _; refine ⟨r0, by simpa [memW] using DetExec.refl _ _, ?_, ?_, fun _ _ => rfl⟩
              · rw [hr0, idx_upd _ _ _ hJG hJGh, idx_upd _ _ _ hRG hRGh, hGk]
              · rw [hr0, Function.update_self]; exact ofNat_val (by omega)
    | succ j ih =>
      intro hj
      obtain ⟨rj, hex, hG', hJ', hV⟩ := ih (by omega)
      have hQj : Q rj := hQ r rj (fun i hi => by
        rw [hV i (kept_ne_scratch hi (Or.inr (Or.inr rfl))), hr0,
          Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inr rfl))),
          Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inl rfl))),
          hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
            (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))]) hQr
      have hvals : vals rj g.k = fun i => mem (g.addr i) := by
        funext i; simp only [vals]
        rw [hV _ (vReg_ne_J (by omega)), hr0, Function.update_of_ne (vReg_ne_J (by omega)),
          Function.update_of_ne (vReg_ne_R (by omega)), hVk i i.isLt]; simp [addrN]
      have hrj : rhoOf g rj = ρ := by
        rw [← hrho]; unfold rhoOf; rw [hV iR hRJ]
      have hs : M.step rj = .write (g.addr ⟨j, by omega⟩) (g.f (fun i => mem (g.addr i)) ρ ⟨j, by omega⟩)
          (Function.update rj iJ (Word.ofNat w (g.k + 1 + j + 1))) := by
        rw [hM rj hQj (by rw [hG']; exact hgn)]
        have hfin : (⟨(rj iJ).val - g.k - 1, by omega⟩ : Fin g.k) = ⟨j, by omega⟩ := Fin.ext (by simp; omega)
        simp only [embedStep, hG', hg, dif_neg (show ¬ (rj iJ).val < g.k by omega),
          dif_neg (show ¬ (rj iJ).val = g.k by omega), dif_pos (show (rj iJ).val < 2 * g.k + 1 by omega)]
        rw [hfin, hvals, hrj, hJ']
      have hm' : memW g mem ρ (j + 1) = Function.update (memW g mem ρ j) (g.addr ⟨j, by omega⟩)
          (g.f (fun i => mem (g.addr i)) ρ ⟨j, by omega⟩) := by
        simp [memW, show j < g.k by omega]
      rw [hm']
      refine ⟨_, (hex.trans (DetExec.write hs (DetExec.refl _ _))).cast ?_ (by omega), ?_, ?_, ?_⟩
      · simp [List.range_succ, addrN, show j < g.k by omega]
      · rw [idx_upd _ _ _ hJG hJGh, hG']
      · rw [Function.update_self]; exact ofNat_val (by omega)
      · intro i hi; rw [Function.update_of_ne hi, hV i hi]
  obtain ⟨rw', hexw, hGw, hJw, hKw⟩ := hwrite g.k le_rfl
  have hQw : Q rw' := hQ r rw' (fun i hi => by
    rw [hKw i (kept_ne_scratch hi (Or.inr (Or.inr rfl))), hr0,
      Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inr rfl))),
      Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inl rfl))),
      hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
        (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))]) hQr
  have hskip : M.step rw' = .sample 1 Nat.one_pos (fun _ => advance rw') := by
    rw [hM rw' hQw (by rw [hGw]; exact hgn)]
    simp only [embedStep, hGw, hg, dif_neg (show ¬ (rw' iJ).val < g.k by omega),
      dif_neg (show ¬ (rw' iJ).val = g.k by omega), dif_neg (show ¬ (rw' iJ).val < 2 * g.k + 1 by omega)]
  have hadv : advance rw' = setIdx r (gi + 1) := by
    funext i
    unfold advance
    by_cases hs : Scratch i
    · rw [if_pos hs, setIdx_kept _ _ _ (scratch_ne_G hs) (scratch_ne_Gh hs), hC i hs]
    · rw [if_neg hs, hGw]
      by_cases h1 : i = iG
      · subst h1; unfold setIdx; rw [Function.update_of_ne (by decide), Function.update_self,
          Function.update_of_ne (by decide), Function.update_self]
      · by_cases h2 : i = iGh
        · subst h2; unfold setIdx; rw [Function.update_self, Function.update_self]
        · rw [setIdx_kept _ _ _ h1 h2, setIdx_kept _ _ _ h1 h2, hKw i (fun e => hs (Or.inr (Or.inr e))),
            hr0, Function.update_of_ne (fun e => hs (Or.inr (Or.inr e))),
            Function.update_of_ne (fun e => hs (Or.inr (Or.inl e))),
            hKk i (fun e => hs (Or.inr (Or.inr e))) (fun i' hi' e => hs (e ▸ vReg_scratch (by omega)))]
  rw [show g.k + 1 + f = g.k + (f + 1) by omega, hexw.run_prefix, Machine.run_succ_skip M O _ _ _ hskip, hadv, memW_full, PMF.map_comp,
    prependOut_append]
  rfl
include hQ hM in
theorem circuit_run (hlen : c.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity c 512)
    (hm : OblivCircuit.Circuit.MaxSample c (2 ^ w)) (h2k : ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w) :
    ∀ n gi (r : Rg w) (mem : Mem w) (d : Circ w), gi + n = c.length → c.drop gi = d →
      Q r → Clean r → idx r = gi → ∀ f,
      M.run O (2 * OblivCircuit.Circuit.cost d + 2 * d.length + f) r mem =
        (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape d)).bind fun t =>
          (M.run O f (setIdx r c.length) (OblivCircuit.Circuit.run d t mem)).map
            (prependOut (circTrace d)) := by
  intro n
  induction n with
  | zero =>
    intro gi r mem d hn hd hQr hC hG f
    have : d = [] := by rw [← hd]; simp; omega
    subst this
    have hr : setIdx r c.length = r := by rw [← hn, add_zero, ← hG, setIdx_idx]
    simp only [OblivCircuit.Circuit.cost, List.map_nil, List.sum_nil, List.length_nil, mul_zero,
      zero_add, hr, circTrace, List.flatMap_nil, prependOut_nil, PMF.map_id]
    exact (PMF.bind_const _ _).symm
  | succ n ih =>
    intro gi r mem d hn hd hQr hC hG f
    obtain ⟨g, d', rfl⟩ : ∃ g d', d = g :: d' := by
      cases d with
      | nil => exfalso; have := congrArg List.length hd; simp at this; omega
      | cons g d' => exact ⟨g, d', rfl⟩
    have hgmem : g ∈ c := List.mem_of_mem_drop (by rw [hd]; simp)
    have hg : gateAt c gi = some g := by simp [gateAt, hd]
    have hd' : c.drop (gi + 1) = d' := by rw [← List.drop_drop, hd]; rfl
    have hcost : 2 * OblivCircuit.Circuit.cost (g :: d') + 2 * (g :: d').length + f =
        2 * g.k + 2 + (2 * OblivCircuit.Circuit.cost d' + 2 * d'.length + f) := by
      simp [OblivCircuit.Circuit.cost]; ring
    rw [hcost, gate_run c M O Q hQ hM g gi hg (hk g hgmem) (hm g hgmem) (h2k g hgmem) (by omega)
      r mem hQr hC hG]
    have hQ' : Q (setIdx r (gi + 1)) := hQ r _ (fun i hi => setIdx_kept _ _ _ hi.2.1 hi.2.2) hQr
    have hC' : Clean (setIdx r (gi + 1)) := fun i hi => by
      rw [setIdx_kept _ _ _ (scratch_ne_G hi) (scratch_ne_Gh hi)]; exact hC i hi
    have hG' : idx (setIdx r (gi + 1)) = gi + 1 := idx_setIdx _ _ (by omega)
    simp_rw [ih (gi + 1) _ _ d' (by omega) hd' hQ' hC' hG' f, setIdx_setIdx]
    have hu : ∀ {β : Type} (F : Fin g.m × OblivCircuit.Circuit.Tape d' → PMF β),
        (PMF.uniformOfFintype (Fin g.m × OblivCircuit.Circuit.Tape d')).bind F =
          (PMF.uniformOfFintype (Fin g.m)).bind fun ρ =>
            (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape d')).bind fun t => F (ρ, t) := by
      intro β F
      rw [uniform_prod, PMF.bind_bind]
      congr 1; funext ρ; rw [PMF.bind_map]; rfl
    rw [eq_comm]
    refine (hu (fun t => PMF.map (prependOut (circTrace (g :: d')))
      (M.run O f (setIdx r c.length) (OblivCircuit.Circuit.run (g :: d') t mem)))).trans ?_
    congr 1; funext ρ
    rw [PMF.map_bind]
    congr 1; funext t
    rw [PMF.map_comp, prependOut_append]
    rfl
end run
end SmallX.EmbedR960
end
section
set_option autoImplicit false
namespace CombX.CircCall
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall SmallX.EmbedR960
variable {w : ℕ}
theorem zero_clean : Clean (fun _ => Word.zero w : Regs w 960) := fun _ _ => rfl
theorem zero_idx : idx (fun _ => Word.zero w : Regs w 960) = 0 := by
  simp [idx, Word.zero]
theorem embedR_run (cc : Circ w) (O : Oracle w) (hlen : cc.length < 2 ^ w * 2 ^ w)
    (hk : OblivCircuit.Circuit.MaxArity cc 512) (hm : OblivCircuit.Circuit.MaxSample cc (2 ^ w))
    (h2k : ∀ g ∈ cc, 2 * g.k + 2 < 2 ^ w) (mem : Mem w) :
    (embedR cc).run O (2 * OblivCircuit.Circuit.cost cc + 2 * cc.length + 1)
        (fun _ => Word.zero w) mem =
      (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape cc)).map fun t =>
        some (setIdx (fun _ => Word.zero w) cc.length, OblivCircuit.Circuit.run cc t mem,
          circTrace cc) := by
  have h := circuit_run cc (embedR cc) O (fun _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ => rfl) hlen hk hm h2k cc.length 0 (fun _ => Word.zero w) mem cc (by simp)
    (by simp) trivial zero_clean zero_idx 1
  rw [h]
  have hidx : idx (setIdx (fun _ => Word.zero w : Regs w 960) cc.length) = cc.length :=
    idx_setIdx _ _ hlen
  have hhalt : ∀ m : Mem w, (embedR cc).run O 1 (setIdx (fun _ => Word.zero w) cc.length) m =
      PMF.pure (some (setIdx (fun _ => Word.zero w) cc.length, m, [])) := by
    intro m
    have hs : (embedR cc).step (setIdx (fun _ => Word.zero w) cc.length) = .halt := by
      show embedStep cc _ = _
      unfold embedStep
      rw [hidx, show gateAt cc cc.length = none by simp [gateAt]]
    rw [Machine.run, hs]
  simp only [hhalt, PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  congr 1; funext t
  simp [PerfORAM.prependOut]
end CombX.CircCall
end
section
set_option autoImplicit false
namespace CombX.PhCall
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA SmallX.EmbedR960
variable {w : ℕ}
theorem ext_setT (r0 : Regs w 990) (W : Regs w 960) (pc q : ℕ) (f k b c : Word w) :
    ext (setT r0 pc q f k b c) W = setT (ext r0 W) pc q f k b c := by
  funext i
  by_cases h : (i : ℕ) < 960 + 3
  · have h1 : i ≠ pcR := by intro e; subst e; simp [pcR] at h
    have h2 : i ≠ RouteA.iR := by intro e; subst e; simp [RouteA.iR] at h
    have h3 : i ≠ tF := by intro e; subst e; simp [tF] at h
    have h4 : i ≠ tK := by intro e; subst e; simp [tK] at h
    have h5 : i ≠ tB := by intro e; subst e; simp [tB] at h
    have h6 : i ≠ tC := by intro e; subst e; simp [tC] at h
    simp only [ext, setT, dif_pos h, h1, h2, h3, h4, h5, h6, if_false]
  · simp only [ext, setT, dif_neg h]
theorem ext_setCnt (r : Regs w 990) (W : Regs w 960) (k : ℕ) :
    ext (setCnt r k) W = setCnt (ext r W) k := by
  funext i
  unfold ext setCnt
  by_cases h : (i : ℕ) < 960 + 3
  · rw [dif_pos h]
    have h1 : i ≠ iLo := by intro e; subst e; simp [iLo] at h
    have h2 : i ≠ iHi := by intro e; subst e; simp [iHi] at h
    rw [Function.update_of_ne h2, Function.update_of_ne h1, dif_pos h]
  · rw [dif_neg h]
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | (rw [dif_neg h])
theorem setPc_aS (r0 : Regs w 990) (pc pc' q : ℕ) (f k b c : Word w) (cn : ℕ) :
    setPc (aS r0 pc q f k b c cn) pc' = aS r0 pc' q f k b c cn := by
  funext i
  unfold setPc aS setT setCnt
  simp only [Function.update_apply]
  by_cases h : i = pcR
  · subst h; simp [pcR, iLo, iHi]
  · rw [if_neg h]
    split_ifs <;> first | rfl | (exfalso; simp_all [pcR, iLo, iHi])
theorem winS_aS (r0 : Regs w 990) (W : Regs w 960) (pc pc1 q : ℕ) (f k b c : Word w) (cn : ℕ) :
    winS (aS r0 pc q f k b c cn) W pc1 = aS (ext r0 W) pc1 q f k b c cn := by
  unfold winS
  rw [show aS r0 pc q f k b c cn = setCnt (setT r0 pc q f k b c) cn from rfl, ext_setCnt,
    ext_setT]
  exact setPc_aS _ pc pc1 q f k b c cn
theorem retS_aS (cl : CallS w) (pc2 : ℕ) (hret : ∀ x, cl.ret x = setPc x pc2) (r0 : Regs w 990)
    (W ri : Regs w 960) (pc1 q : ℕ) (f k b c : Word w) (cn k' : ℕ) :
    retS cl (aS (ext r0 W) pc1 q f k b c cn) ri k' = aS (ext r0 ri) pc2 q f k b c k' := by
  unfold retS
  rw [hret, show aS (ext r0 W) pc1 q f k b c cn = setCnt (setT (ext r0 W) pc1 q f k b c) cn from rfl,
    ext_setCnt, setCnt_setCnt, ← ext_setT, ext_ext, ext_setT]
  exact setPc_aS _ pc1 pc2 q f k b c k'
section call
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w)
theorem callPh {α : Type*} (hP : CtlDep P) (cl : CallS w) (hC : cl.C < 2 ^ w * 2 ^ w)
    (pc pc1 pc2 : ℕ) (hret : ∀ x, cl.ret x = setPc x pc2) (W : Regs w 960)
    (r0 : Regs w 990) (q : ℕ) (f k b c : Word w) (cn : ℕ) (hcn : cn < 2 ^ w * 2 ^ w)
    (fu f2 : ℕ) (mem : Mem w)
    (hPr : P (aS r0 pc q f k b c cn) = none)
    (hc : ctl0 (aS r0 pc q f k b c cn) =
      .sample 1 Nat.one_pos (fun _ => winS (aS r0 pc q f k b c cn) W pc1))
    (hD : D (aS (ext r0 W) pc1 q f k b c cn) = false)
    (hPs : P (aS (ext r0 W) pc1 q f k b c cn) = some cl)
    (μ : PMF α) (g : α → Regs w 960 × Mem w × Trace)
    (he : cl.M.run O fu W (view cl.base cl.Sp mem) = μ.map (fun x => some (g x)))
    (hg : ∀ x ∈ μ.support, (∀ e ∈ (g x).2.2, e.2 < cl.Sp) ∧ cn + (g x).2.2.length ≤ cl.C ∧
      none ∉ ((gM P D Cm Sm ctl0).run O f2 (aS (ext r0 (g x).1) pc2 q f k b c
        (cn + (g x).2.2.length)) (merge cl.base cl.Sp mem (g x).2.1)).support) :
    (gM P D Cm Sm ctl0).run O (1 + (fu + 1 + f2)) (aS r0 pc q f k b c cn) mem =
      μ.bind fun x => ((gM P D Cm Sm ctl0).run O f2
        (aS (ext r0 (g x).1) pc2 q f k b c (cn + (g x).2.2.length))
        (merge cl.base cl.Sp mem (g x).2.1)).map (Machine.appendOut (relT cl.base (g x).2.2)) := by
  have hcnt : cnt (aS r0 pc q f k b c cn) = cn := aS_cnt _ _ _ _ _ _ _ _ hcn
  have hwin := winS_aS r0 W pc pc1 q f k b c cn
  rw [hwin] at hc
  have hs : rd h960 (aS (ext r0 W) pc1 q f k b c cn) = W := by
    rw [show aS (ext r0 W) pc1 q f k b c cn = setCnt (setT (ext r0 W) pc1 q f k b c) cn from rfl,
      rd_setCnt, ← ext_setT, rd_ext']
  have := setcall_map O hP cl hC fu f2 _ mem _ hPr hc hD hPs W hs μ g he (fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hg x hx
    refine ⟨h1, by rw [hcnt]; exact h2, ?_⟩
    rw [hcnt, retS_aS cl pc2 hret]; exact h3)
  simp only [hcnt, retS_aS cl pc2 hret] at this
  exact this
theorem circPh (hP : CtlDep P) (cl : CallS w) (hC : cl.C < 2 ^ w * 2 ^ w) (cc : Circ w)
    (hM : cl.M = embedR cc) (hlen : cc.length < 2 ^ w * 2 ^ w)
    (hk : OblivCircuit.Circuit.MaxArity cc 512) (hm : OblivCircuit.Circuit.MaxSample cc (2 ^ w))
    (h2k : ∀ g ∈ cc, 2 * g.k + 2 < 2 ^ w) (hadr : ∀ g ∈ cc, ∀ i, g.addr i < cl.Sp)
    (pc pc1 pc2 : ℕ) (hret : ∀ x, cl.ret x = setPc x pc2)
    (r0 : Regs w 990) (q : ℕ) (f k b c : Word w) (cn : ℕ) (hcn : cn < 2 ^ w * 2 ^ w)
    (f2 : ℕ) (mem : Mem w)
    (hPr : P (aS r0 pc q f k b c cn) = none)
    (hc : ctl0 (aS r0 pc q f k b c cn) =
      .sample 1 Nat.one_pos (fun _ => winS (aS r0 pc q f k b c cn) (fun _ => Word.zero w : Regs w 960) pc1))
    (hD : D (aS (ext r0 (fun _ => Word.zero w : Regs w 960)) pc1 q f k b c cn) = false)
    (hPs : P (aS (ext r0 (fun _ => Word.zero w : Regs w 960)) pc1 q f k b c cn) = some cl)
    (hbud : cn + 2 * OblivCircuit.Circuit.cost cc ≤ cl.C)
    (hnf : ∀ t : OblivCircuit.Circuit.Tape cc, none ∉ ((gM P D Cm Sm ctl0).run O f2
      (aS (ext r0 (setIdx (fun _ => Word.zero w : Regs w 960) cc.length)) pc2 q f k b c
        (cn + 2 * OblivCircuit.Circuit.cost cc))
      (merge cl.base cl.Sp mem (OblivCircuit.Circuit.run cc t (view cl.base cl.Sp mem)))).support) :
    (gM P D Cm Sm ctl0).run O
        (1 + ((2 * OblivCircuit.Circuit.cost cc + 2 * cc.length + 1) + 1 + f2))
        (aS r0 pc q f k b c cn) mem =
      (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape cc)).bind fun t =>
        ((gM P D Cm Sm ctl0).run O f2
          (aS (ext r0 (setIdx (fun _ => Word.zero w : Regs w 960) cc.length)) pc2 q f k b c
            (cn + 2 * OblivCircuit.Circuit.cost cc))
          (merge cl.base cl.Sp mem (OblivCircuit.Circuit.run cc t (view cl.base cl.Sp mem)))).map
          (Machine.appendOut (relT cl.base (SmallX.EmbedR960.circTrace cc))) := by
  have hlenT : (circTrace cc).length = 2 * OblivCircuit.Circuit.cost cc := circTrace_length cc
  have he : cl.M.run O (2 * OblivCircuit.Circuit.cost cc + 2 * cc.length + 1)
      (fun _ => Word.zero w : Regs w 960) (view cl.base cl.Sp mem) =
      (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape cc)).map fun t =>
        some ((fun t => (setIdx (fun _ => Word.zero w : Regs w 960) cc.length,
          OblivCircuit.Circuit.run cc t (view cl.base cl.Sp mem), circTrace cc)) t) := by
    rw [hM]; exact CircCall.embedR_run cc O hlen hk hm h2k _
  have := callPh O hP cl hC pc pc1 pc2 hret (fun _ => Word.zero w : Regs w 960) r0 q f k b c cn hcn _ f2 mem
    hPr hc hD hPs _ _ he (fun t _ => by
      refine ⟨?_, ?_, ?_⟩
      · intro e he'
        simp only [circTrace, List.mem_flatMap] at he'
        obtain ⟨g, hg, he'⟩ := he'
        simp only [gateTrace, List.mem_append, List.mem_map, List.mem_range] at he'
        rcases he' with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
          · simp only [addrN, dif_pos hi]; exact hadr g hg _
      · simp only; rw [hlenT]; exact hbud
      · simp only; rw [hlenT]; exact hnf t)
  simp only [hlenT] at this
  exact this
end call
end CombX.PhCall
end
section
namespace PerfORAM
open OblivCircuit Circ
variable {w : ℕ}
theorem writeRecs_apply_out {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) (a : ℕ)
    (h : a < S ∨ S + s * n ≤ a) : writeRecs mem S y a = mem a := by
  unfold writeRecs; rw [dif_neg (by omega)]
theorem region_cases {s n : ℕ} (S a : ℕ) (h : S ≤ a ∧ a < S + s * n) :
    ∃ (i : Fin n) (j : Fin s), a = S + s * i + j := by
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
  refine ⟨⟨(a - S) / s, (Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; omega)⟩,
    ⟨(a - S) % s, Nat.mod_lt _ hs⟩, ?_⟩
  have := Nat.div_add_mod (a - S) s
  simp only; omega
theorem readRecs_writeRecs {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) :
    readRecs w s n S (writeRecs mem S y) = y := by
  funext i j; exact writeRecs_apply_in mem S y i j
theorem writeRecs_writeRecs {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y y' : Fin n → Rec w s) :
    writeRecs (writeRecs mem S y) S y' = writeRecs mem S y' := by
  funext a; unfold writeRecs; split_ifs <;> rfl
theorem writeRecs_readRecs {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) :
    writeRecs mem S (readRecs w s n S mem) = mem := by
  funext a
  by_cases h : S ≤ a ∧ a < S + s * n
  · obtain ⟨i, j, rfl⟩ := region_cases S a h
    rw [writeRecs_apply_in]; rfl
  · exact writeRecs_apply_out _ _ _ _ (by omega)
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
theorem mem_prune {c : Circuit W} {g : Gate W} (h : g ∈ prune c) : g ∈ c := (List.mem_filter.mp h).1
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
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Place SmallX.EmbedR960 PerfORAM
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
theorem cTC_det (w n : ℕ) : (cTC w n).Deterministic := fun g hg =>
  (Classical.epsilon_spec (tc_ex w n)).1 g (CombX.Prune0.mem_prune hg)
theorem cTC_arity (w n : ℕ) : (cTC w n).MaxArity 8 := fun g hg =>
  (Classical.epsilon_spec (tc_ex w n)).2.1 g (CombX.Prune0.mem_prune hg)
theorem tc_out (n : ℕ) (hn : n < 2 ^ w) (x : Fin n → Rec w 3) (u : (cTC w n).Tape) :
    OptShuffle.output (cTC w n) u x = x ∘ σTC w n (mks x) ∧
      OptCompact.IsTightCompaction (fun r => mkC (OptCompact.header (by norm_num) r)) x
        (x ∘ σTC w n (mks x)) := by
  obtain ⟨u0, hu0⟩ := CombX.Prune0.exists_tape _ u (loadRecs x)
  have h := Classical.epsilon_spec (Classical.epsilon_spec (tc_ex w n)).2.2.2 x u0 hn
  unfold OptShuffle.output
  rw [show Circuit.run (cTC w n) u (loadRecs x) = _ from hu0.symm]
  exact ⟨h.1, h.1 ▸ h.2⟩
theorem ccTC_run (n : ℕ) (hn : n < 2 ^ w) (t : (ccTC w n).Tape) (mem : ℕ → Word w)
    (hz : ∀ a, 3 * n ≤ a → a < 3 * n + (cTC w n).cost → mem a = Word.zero w) :
    (ccTC w n).run t mem =
      writeRecs mem 0 (readRecs w 3 n 0 mem ∘ σTC w n (mks (readRecs w 3 n 0 mem))) := by
  unfold ccTC
  rw [place_run _ 3 n (by norm_num) t mem hz, (tc_out n hn _ _).1]
section phase
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w)
theorem compPh (hP : CtlDep P) (cl : CallS w) (hC : cl.C < 2 ^ w * 2 ^ w) (n : ℕ)
    (hn : n < 2 ^ w) (hw : 16 ≤ w)
    (hM : cl.M = embedR (ccTC w n)) (hlen : (ccTC w n).length < 2 ^ w * 2 ^ w)
    (hSp : 3 * n + (cTC w n).cost ≤ cl.Sp)
    (pc pc1 pc2 : ℕ) (hret : ∀ x, cl.ret x = setPc x pc2)
    (r0 : Regs w 990) (q : ℕ) (f k b c : Word w) (cn : ℕ) (hcn : cn < 2 ^ w * 2 ^ w)
    (f2 : ℕ) (mem : Mem w)
    (hz : ∀ a, 3 * n ≤ a → a < 3 * n + (cTC w n).cost → mem (cl.base + a) = Word.zero w)
    (hPr : P (aS r0 pc q f k b c cn) = none)
    (hc : ctl0 (aS r0 pc q f k b c cn) =
      .sample 1 Nat.one_pos (fun _ => winS (aS r0 pc q f k b c cn) (fun _ => Word.zero w) pc1))
    (hD : D (aS (ext r0 (fun _ => Word.zero w : Regs w 960)) pc1 q f k b c cn) = false)
    (hPs : P (aS (ext r0 (fun _ => Word.zero w : Regs w 960)) pc1 q f k b c cn) = some cl)
    (hbud : cn + 2 * (ccTC w n).cost ≤ cl.C)
    (hnf : none ∉ ((gM P D Cm Sm ctl0).run O f2
      (aS (ext r0 (setIdx (fun _ => Word.zero w) (ccTC w n).length)) pc2 q f k b c
        (cn + 2 * (ccTC w n).cost))
      (merge cl.base cl.Sp mem (writeRecs (view cl.base cl.Sp mem) 0
        (readRecs w 3 n 0 (view cl.base cl.Sp mem) ∘
          σTC w n (mks (readRecs w 3 n 0 (view cl.base cl.Sp mem))))))).support) :
    (gM P D Cm Sm ctl0).run O
        (1 + ((2 * (ccTC w n).cost + 2 * (ccTC w n).length + 1) + 1 + f2))
        (aS r0 pc q f k b c cn) mem =
      ((gM P D Cm Sm ctl0).run O f2
          (aS (ext r0 (setIdx (fun _ => Word.zero w) (ccTC w n).length)) pc2 q f k b c
            (cn + 2 * (ccTC w n).cost))
          (merge cl.base cl.Sp mem (writeRecs (view cl.base cl.Sp mem) 0
            (readRecs w 3 n 0 (view cl.base cl.Sp mem) ∘
              σTC w n (mks (readRecs w 3 n 0 (view cl.base cl.Sp mem))))))).map
        (Machine.appendOut (relT cl.base (SmallX.EmbedR960.circTrace (ccTC w n)))) := by
  have hzv : ∀ a, 3 * n ≤ a → a < 3 * n + (cTC w n).cost →
      view cl.base cl.Sp mem a = Word.zero w := by
    intro a h1 h2; unfold view; rw [if_pos (by omega)]; exact hz a h1 h2
  have hrun : ∀ t, (ccTC w n).run t (view cl.base cl.Sp mem) =
      writeRecs (view cl.base cl.Sp mem) 0 (readRecs w 3 n 0 (view cl.base cl.Sp mem) ∘
        σTC w n (mks (readRecs w 3 n 0 (view cl.base cl.Sp mem)))) :=
    fun t => ccTC_run n hn t _ hzv
  have hadr : ∀ g ∈ ccTC w n, ∀ i, g.addr i < cl.Sp := fun g hg i => by
    have := placeC_addr (cTC w n) 3 n g hg i; omega
  have hk : (ccTC w n).MaxArity 512 := fun g hg =>
    (placeC_arity (cTC_arity w n) (by norm_num) 3 n g hg).trans (by norm_num)
  have hm : (ccTC w n).MaxSample (2 ^ w) := fun g hg => by
    have := (placeC_sample (M := 1) (fun g hg => (cTC_det w n g hg).le) le_rfl 3 n) g hg
    exact this.trans Nat.one_le_two_pow
  have h2k : ∀ g ∈ ccTC w n, 2 * g.k + 2 < 2 ^ w := fun g hg => by
    have := hk g hg
    have : 2 ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have := circPh O hP cl hC (ccTC w n) hM hlen hk hm h2k hadr pc pc1 pc2 hret r0 q f k b c cn hcn
    f2 mem hPr hc hD hPs hbud (fun t => by rw [hrun t]; exact hnf)
  rw [this]
  simp_rw [hrun]
  exact PMF.bind_const _ _
end phase
end CombX.Compact
end
section
set_option autoImplicit false
namespace CombX.LoopNF
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Loop
variable {w K' : ℕ}
theorem none_map_appendOut (t : Trace) (μ : PMF (Option (Regs w K' × Mem w × Trace))) :
    none ∈ (μ.map (Machine.appendOut t)).support ↔ none ∈ μ.support := by
  rw [PMF.support_map]
  constructor
  · rintro ⟨y, hy, hy'⟩
    rcases y with _ | y
    · exact hy
    · simp [Machine.appendOut] at hy'
  · intro h; exact ⟨none, h, rfl⟩
theorem nf_bind {α : Type*} (p : PMF α) (f : α → PMF (Option (Regs w K' × Mem w × Trace)))
    (h : ∀ a ∈ p.support, none ∉ (f a).support) : none ∉ (p.bind f).support := by
  rw [PMF.support_bind]
  simp only [Set.mem_iUnion, not_exists]
  exact fun a ha => h a ha
theorem loopLaw_succ_mem {α : Type} (κ : List α → PMF α) (τ : List α → α → Trace) (k : ℕ)
    (h : List α) (x : α) (hx : x ∈ (κ h).support) (p : List α × Trace)
    (hp : p ∈ (loopLaw κ τ k (h ++ [x])).support) :
    (p.1, τ h x ++ p.2) ∈ (loopLaw κ τ (k + 1) h).support := by
  simp only [loopLaw, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image]
  exact ⟨x, hx, p, hp, rfl⟩
theorem bcs' {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha]; simp
end CombX.LoopNF
end
section
set_option autoImplicit false
namespace CombX.RDLoop
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Place CombX.Compact CombX.Loop CombX.LoopNF SmallX.EmbedR960 PerfORAM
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
theorem cRD_arity (w μ : ℕ) : (cRD w μ).MaxArity 8 := fun g hg =>
  (Classical.epsilon_spec (rd_ex w μ)).1 g (CombX.Prune0.mem_prune hg)
theorem cRD_sample (w μ : ℕ) : (cRD w μ).MaxSample (2 ^ w) := fun g hg =>
  (Classical.epsilon_spec (rd_ex w μ)).2.1 g (CombX.Prune0.mem_prune hg)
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
noncomputable def stepM (q : RDP) (j : ℕ) (t : OblivCircuit.Circuit.Tape (ccRD w q.μ)) (m : Mem w) :
    Mem w :=
  merge (q.binA + q.st * j) q.st m (OblivCircuit.Circuit.run (ccRD w q.μ) t
    (view (q.binA + q.st * j) q.st m))
noncomputable def memRD (q : RDP) (m : Mem w) (h : List (OblivCircuit.Circuit.Tape (ccRD w q.μ))) :
    Mem w :=
  (h.foldl (fun (p : ℕ × Mem w) t => (p.1 + 1, stepM q p.1 t p.2)) (0, m)).2
theorem foldl_fst (q : RDP) (m : Mem w) :
    ∀ (h : List (OblivCircuit.Circuit.Tape (ccRD w q.μ))) (k : ℕ),
      (h.foldl (fun (p : ℕ × Mem w) t => (p.1 + 1, stepM q p.1 t p.2)) (k, m)).1 = k + h.length := by
  intro h
  induction h generalizing m with
  | nil => intro k; simp
  | cons x h ih => intro k; simp only [List.foldl_cons, List.length_cons]; rw [ih]; omega
theorem memRD_snoc (q : RDP) (m : Mem w) (h : List (OblivCircuit.Circuit.Tape (ccRD w q.μ)))
    (x : OblivCircuit.Circuit.Tape (ccRD w q.μ)) :
    memRD q m (h ++ [x]) = stepM q h.length x (memRD q m h) := by
  unfold memRD
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [foldl_fst]; simp
noncomputable def baseRD (q : RDP) (r0 : Regs w 990) {α : Type} (h : List α) : Regs w 990 :=
  if h = [] then r0 else ext r0 (riRD w q.μ)
theorem baseRD_snoc (q : RDP) (r0 : Regs w 990) {α : Type} (h : List α) (x : α) :
    ext (baseRD q r0 h) (riRD w q.μ) = baseRD q r0 (h ++ [x]) := by
  unfold baseRD
  rw [if_neg (List.append_ne_nil_of_right_ne_nil h (List.cons_ne_nil x []))]
  split_ifs
  · rfl
  · rw [ext_ext]
section loop
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (q : RDP) (hw : 16 ≤ w)
  (hP : CtlDep P) (hD : ∀ s, pcv s ≠ 0 → D s = false)
  (hph : ∀ s, (pcv s = 150 ∨ pcv s = 152) → P s = none ∧ ctl0 s = ctlRD q s)
  (hsel : ∀ s, pcv s = 151 → (s iR).val < q.B → P s = some (rdCall q (s iR).val))
  (hBw : q.B < 2 ^ w) (hCw : q.C < 2 ^ w * 2 ^ w)
  (hlen : (ccRD w q.μ).length < 2 ^ w * 2 ^ w)
  (hSp : 3 * q.μ + (cRD w q.μ).cost ≤ q.st)
  (r0 : Regs w 990) (c0 : ℕ) (hbud : c0 + q.B * (2 * (ccRD w q.μ).cost) < q.C)
include hw hP hD hph hsel hBw hCw hlen hSp hbud
noncomputable def stRD (m : Mem w) (h : List (OblivCircuit.Circuit.Tape (ccRD w q.μ))) :
    Regs w 990 × Mem w :=
  (aS (baseRD q r0 h) 150 h.length (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w)
    (c0 + h.length * (2 * (ccRD w q.μ).cost)), memRD q m h)
omit hw hP hD hph hsel hBw hCw hlen hSp hbud in
theorem stRD_def (m : Mem w) (h : List (OblivCircuit.Circuit.Tape (ccRD w q.μ))) :
    stRD q r0 c0 m h = (aS (baseRD q r0 h) 150 h.length (Word.zero w) (Word.zero w)
      (Word.zero w) (Word.zero w) (c0 + h.length * (2 * (ccRD w q.μ).cost)), memRD q m h) := rfl
noncomputable def exRD (m : Mem w) (h : List (OblivCircuit.Circuit.Tape (ccRD w q.μ))) :
    Regs w 990 × Mem w :=
  (aS (baseRD q r0 h) 160 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w)
    (c0 + q.B * (2 * (ccRD w q.μ).cost)), memRD q m h)
theorem rdExit (m : Mem w) (h : List (OblivCircuit.Circuit.Tape (ccRD w q.μ)))
    (hh : h.length = q.B) (F : ℕ) :
    (gM P D Cm Sm ctl0).run O (1 + F) (stRD q r0 c0 m h).1 (stRD q r0 c0 m h).2 =
      (gM P D Cm Sm ctl0).run O F (exRD q r0 c0 m h).1 (exRD q r0 c0 m h).2 := by
  rw [stRD_def]
  unfold exRD
  simp only
  rw [hh]
  set z := Word.zero w
  set cn := c0 + q.B * (2 * (ccRD w q.μ).cost)
  set r := baseRD q r0 h
  have hpc : ∀ pc : ℕ, pc < 65536 → ∀ (r' : Regs w 990) (q' : ℕ) (f k b c : Word w) (cn : ℕ),
      pcv (aS r' pc q' f k b c cn) = pc := fun pc h r' q' f k b c cn => aS_pcv hw _ _ _ _ _ _ _ _ h
  have hBv : (wd w q.B).val = q.B := Nat.mod_eq_of_lt (by omega)
  have hP0 := hph (aS r 150 q.B z z z z cn) (Or.inl (hpc 150 (by norm_num) _ _ _ _ _ _ _))
  have e : ctl0 (aS r 150 q.B z z z z cn) =
      .sample 1 Nat.one_pos (fun _ => setT (aS r 150 q.B z z z z cn) 160 0 z z z z) := by
    rw [hP0.2]; unfold ctlRD
    simp only [hpc 150 (by norm_num), (aS_get _ _ _ _ _ _ _ _).2.1, hBv, if_true, lt_irrefl,
      if_false]
    rfl
  have d := stepS (Cm := Cm) (Sm := Sm) O hw hD r 150 q.B z z z z cn (memRD q m h) 160 0
    (by norm_num) (by norm_num) hP0.1 (by omega) z z z z e
  rw [run_det d]
  conv_rhs => rw [← PMF.map_id ((gM P D Cm Sm ctl0).run O F _ _)]
  congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
end loop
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
theorem piF_zero (μ : Fin 0 → PMF α) : piF 0 μ = PMF.pure fun i => i.elim0 := rfl
theorem piF_succ (B : ℕ) (μ : Fin (B + 1) → PMF α) :
    piF (B + 1) μ = (μ 0).bind fun a => (piF B (fun j => μ j.succ)).map (Fin.cons a) := rfl
theorem piF_pure : ∀ (B : ℕ) (a : Fin B → α), piF B (fun j => PMF.pure (a j)) = PMF.pure a
  | 0, a => by
    rw [piF_zero]; congr 1; funext i; exact i.elim0
  | B + 1, a => by
    rw [piF_succ, PMF.pure_bind, piF_pure B (fun j => a j.succ), PMF.pure_map]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
theorem piF_bind : ∀ (B : ℕ) (μ : Fin B → PMF α) (κ : Fin B → α → PMF β),
    piF B (fun j => (μ j).bind (κ j)) = (piF B μ).bind fun a => piF B (fun j => κ j (a j))
  | 0, μ, κ => by
    rw [piF_zero, piF_zero, PMF.pure_bind, piF_zero]
  | B + 1, μ, κ => by
    rw [piF_succ, piF_succ, PMF.bind_bind, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun a0 => ?_)
    rw [piF_bind B (fun j => μ j.succ) (fun j => κ j.succ), PMF.bind_map]
    simp only [PMF.map_bind]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun a' => ?_)
    rw [Function.comp_apply, piF_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
theorem piF_map (B : ℕ) (μ : Fin B → PMF α) (f : Fin B → α → β) :
    piF B (fun j => (μ j).map (f j)) = (piF B μ).map fun a j => f j (a j) := by
  have e1 : (fun j => (μ j).map (f j)) = fun j => (μ j).bind (fun x => PMF.pure (f j x)) := by
    funext j; exact (PMF.bind_pure_comp (f j) (μ j)).symm
  rw [e1, piF_bind]
  simp only [piF_pure]
  exact PMF.bind_pure_comp _ _
theorem piF_congr (B : ℕ) (μ ν : Fin B → PMF α) (h : ∀ j, μ j = ν j) : piF B μ = piF B ν := by
  rw [funext h]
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
namespace CombX.RDBins
open OblivRAM OblivCircuit CombX.Call CombX.RDLoop CombX.Place CombX.PiF CombX.RDUnif PerfORAM PerfORAM.Circ
variable {w : ℕ}
theorem bb_le (q : RDP) {j k : ℕ} (h : j < k) : bb q j + q.st ≤ bb q k := by
  unfold bb
  have : q.st * (j + 1) ≤ q.st * k := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add, Nat.mul_one] at this; omega
theorem setRegs_out (q : RDP) (m : Mem w) (R : ℕ → Mem w) :
    ∀ k a, (∀ j < k, a < bb q j ∨ bb q j + q.st ≤ a) → setRegs q m k R a = m a
  | 0, _, _ => rfl
  | k + 1, a, h => by
    show merge (bb q k) q.st (setRegs q m k R) (R k) a = m a
    unfold merge
    rw [if_neg (by have := h k (by omega); omega)]
    exact setRegs_out q m R k a (fun j hj => h j (by omega))
theorem setRegs_in (q : RDP) (m : Mem w) (R : ℕ → Mem w) :
    ∀ k j, j < k → ∀ a < q.st, setRegs q m k R (bb q j + a) = R j a
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, j, hj, a, ha => by
    show merge (bb q k) q.st (setRegs q m k R) (R k) (bb q j + a) = R j a
    unfold merge
    by_cases e : j = k
    · subst e; rw [if_pos (by omega)]; congr 1; omega
    · have hj' : j < k := by omega
      have := bb_le q hj'
      rw [if_neg (by omega)]
      exact setRegs_in q m R k j hj' a ha
theorem view_setRegs (q : RDP) (m : Mem w) (R : ℕ → Mem w) (k j : ℕ) (hj : j < k)
    (hR : ∀ a, q.st ≤ a → R j a = OblivRAM.Word.zero w) : view (bb q j) q.st (setRegs q m k R) = R j := by
  funext a
  unfold view
  split_ifs with h
  · exact setRegs_in q m R k j hj a h
  · exact (hR a (by omega)).symm
theorem view_setRegs_ge (q : RDP) (m : Mem w) (R : ℕ → Mem w) (k j : ℕ) (hj : k ≤ j) :
    view (bb q j) q.st (setRegs q m k R) = view (bb q j) q.st m := by
  funext a
  unfold view
  split_ifs with h
  · exact setRegs_out q m R k _ (fun j' hj' => Or.inr (by have := bb_le q (by omega : j' < j); omega))
  · rfl
theorem setRegs_setRegs (q : RDP) (m : Mem w) (R R' : ℕ → Mem w) :
    ∀ k, setRegs q (setRegs q m k R) k R' = setRegs q m k R'
  | 0 => rfl
  | k + 1 => by
    show merge (bb q k) q.st (setRegs q (setRegs q m (k + 1) R) k R') (R' k) =
      merge (bb q k) q.st (setRegs q m k R') (R' k)
    funext a
    unfold merge
    split_ifs with h
    · rfl
    · by_cases ha : ∀ j < k, a < bb q j ∨ bb q j + q.st ≤ a
      · rw [setRegs_out q _ R' k a ha, setRegs_out q _ R' k a ha]
        show merge (bb q k) q.st (setRegs q m k R) (R k) a = m a
        unfold merge; rw [if_neg h]; exact setRegs_out q m R k a ha
      · push Not at ha
        obtain ⟨j, hj, h1, h2⟩ := ha
        have e : a = bb q j + (a - bb q j) := by omega
        rw [e, setRegs_in q _ R' k j hj _ (by omega), setRegs_in q _ R' k j hj _ (by omega)]
theorem memRD_par (q : RDP) (m : Mem w) :
    ∀ (h : List (Circuit.Tape (ccRD w q.μ))),
      memRD q m h = setRegs q m h.length
        (fun j => Circuit.run (ccRD w q.μ) (h.getD j (tapeNe _).some) (view (bb q j) q.st m)) := by
  intro h
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h x ih =>
    rw [memRD_snoc, ih, List.length_append, List.length_singleton]
    show merge (q.binA + q.st * h.length) q.st _ _ =
      merge (bb q h.length) q.st (setRegs q m h.length _) _
    have hv := view_setRegs_ge q m (fun j => Circuit.run (ccRD w q.μ) (h.getD j (tapeNe _).some)
      (view (bb q j) q.st m)) h.length h.length le_rfl
    show merge (bb q h.length) q.st _ (Circuit.run (ccRD w q.μ) x (view (bb q h.length) q.st _)) = _
    rw [hv]
    have e1 : setRegs q m h.length (fun j => Circuit.run (ccRD w q.μ)
        (h.getD j (tapeNe _).some) (view (bb q j) q.st m)) =
        setRegs q m h.length (fun j => Circuit.run (ccRD w q.μ)
        ((h ++ [x]).getD j (tapeNe _).some) (view (bb q j) q.st m)) := by
      have : ∀ k, k ≤ h.length → setRegs q m k (fun j => Circuit.run (ccRD w q.μ)
          (h.getD j (tapeNe _).some) (view (bb q j) q.st m)) =
          setRegs q m k (fun j => Circuit.run (ccRD w q.μ)
          ((h ++ [x]).getD j (tapeNe _).some) (view (bb q j) q.st m)) := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          show merge _ _ _ _ = merge _ _ _ _
          beta_reduce
          rw [ihk (by omega), List.getD_append h [x] _ k (by omega)]
      exact this _ le_rfl
    rw [e1]
    beta_reduce
    rw [List.getD_append_right h [x] _ h.length le_rfl, Nat.sub_self]
    rfl
theorem regOf_hi (q : RDP) (m : Mem w) (j : ℕ) (y : Fin q.μ → Rec w 3) (hst : 3 * q.μ ≤ q.st)
    (a : ℕ) (ha : q.st ≤ a) : regOf q m j y a = OblivRAM.Word.zero w := by
  unfold regOf
  rw [writeRecs_apply_out _ _ _ _ (Or.inr (by omega))]
  unfold view; rw [if_neg (by omega)]
noncomputable def tO (μ : ℕ) (t : Circuit.Tape (ccRD w μ)) : Circuit.Tape (cRD w μ) :=
  tapeOf (cRD w μ) 3 μ t
theorem tO_unif (μ : ℕ) :
    (PMF.uniformOfFintype (Circuit.Tape (ccRD w μ))).map (tO μ) =
      PMF.uniformOfFintype (Circuit.Tape (cRD w μ)) := by
  let φ : Circuit.Tape (placeC (cRD w μ) 3 μ) ≃ Circuit.Tape (cRD w μ) ×
      Circuit.Tape (fillC (3 * μ) (cRD w μ).cost (OblivCircuit.Word.zero w)) :=
    (tapeAppend _ _).trans ((tapeRen _ _ (cRD w μ)).prodCongr (Equiv.refl _))
  exact (PerfORAM.map_uniform_equiv φ Prod.fst).trans PerfORAM.uniform_map_fst
theorem run_regOf (q : RDP) (m : Mem w) (j : ℕ) (z : Fin q.μ → Rec w 3)
    (hsc : ∀ a, 3 * q.μ ≤ a → a < 3 * q.μ + (cRD w q.μ).cost → m (bb q j + a) = OblivRAM.Word.zero w)
    (hst : 3 * q.μ + (cRD w q.μ).cost ≤ q.st) (t : Circuit.Tape (ccRD w q.μ)) :
    Circuit.run (ccRD w q.μ) t (regOf q m j z) =
      regOf q m j (OptShuffle.output (cRD w q.μ) (tO q.μ t) z) := by
  unfold ccRD regOf
  rw [place_run (cRD w q.μ) 3 q.μ (by norm_num) t _ (fun a h1 h2 => by
    rw [writeRecs_apply_out _ _ _ _ (Or.inr (by omega))]
    unfold view; rw [if_pos (by omega)]; exact hsc a h1 h2)]
  rw [show readRecs w 3 q.μ 0 (writeRecs (view (bb q j) q.st m) 0 z) = z from
    readRecs_writeRecs _ _ _, writeRecs_writeRecs]
  rfl
noncomputable def ofT (q : RDP) (u : Fin q.B → Circuit.Tape (ccRD w q.μ)) :
    List (Circuit.Tape (ccRD w q.μ)) := List.ofFn u
theorem rd_bins (q : RDP) (hμ : q.μ < 2 ^ w) (m : Mem w)
    (hsc : ∀ j < q.B, ∀ a, 3 * q.μ ≤ a → a < 3 * q.μ + (cRD w q.μ).cost →
      m (bb q j + a) = OblivRAM.Word.zero w)
    (hst : 3 * q.μ + (cRD w q.μ).cost ≤ q.st)
    (dum : Rec w 3) (x : ℕ → Fin q.μ → Rec w 3) (hx : ∀ j i, isDum (x j) i → x j i = dum)
    (H : ℕ → Finset (Equiv.Perm (Fin q.μ))) (hH : ∀ j, (H j).Nonempty)
    (hHc : ∀ j, ∀ ρ ∈ H j, ∀ π ∈ SF (x j ∘ ⇑ρ), ρ * π ∈ H j) :
    (piF q.B fun j => PMF.uniformOfFinset (H j) (hH j)).bind (fun ρ : Fin q.B → Equiv.Perm (Fin q.μ) =>
      (piF q.B fun _ => PMF.uniformOfFintype (Circuit.Tape (ccRD w q.μ))).map fun u =>
        memRD q (withBins q m fun j => if hj : j < q.B then x j ∘ ⇑(ρ ⟨j, hj⟩) else x j)
          (ofT q u)) =
    (piF q.B fun _ => PMF.uniformOfFintype (Equiv.Perm (Fin q.μ))).map fun π : Fin q.B → Equiv.Perm (Fin q.μ) =>
      withBins q m fun j => if hj : j < q.B then x j ∘ ⇑(π ⟨j, hj⟩) else x j := by
  have hst3 : 3 * q.μ ≤ q.st := by omega
  set Post : (Fin q.B → Fin q.μ → Rec w 3) → Mem w := fun y =>
    withBins q m fun j => if hj : j < q.B then y ⟨j, hj⟩ else x j with hPost
  have key : ∀ (ρ : Fin q.B → Equiv.Perm (Fin q.μ)) (u : Fin q.B → Circuit.Tape (ccRD w q.μ)),
      memRD q (withBins q m fun j => if hj : j < q.B then x j ∘ ⇑(ρ ⟨j, hj⟩) else x j) (ofT q u) =
        Post fun j : Fin q.B => OptShuffle.output (cRD w q.μ) (tO q.μ (u j))
          (x j ∘ ⇑(ρ j)) := by
    intro ρ u
    rw [memRD_par]
    unfold withBins
    have hlen : (ofT q u).length = q.B := by simp [ofT]
    rw [hlen, setRegs_setRegs]
    rw [hPost]; unfold withBins
    have : ∀ k, k ≤ q.B → setRegs q m k (fun j => Circuit.run (ccRD w q.μ)
        ((ofT q u).getD j (tapeNe _).some) (view (bb q j) q.st (setRegs q m q.B fun j =>
          regOf q m j (if hj : j < q.B then x j ∘ ⇑(ρ ⟨j, hj⟩) else x j)))) =
        setRegs q m k (fun j => regOf q m j (if hj : j < q.B then
          OptShuffle.output (cRD w q.μ) (tO q.μ (u ⟨j, hj⟩))
            (x j ∘ ⇑(ρ ⟨j, hj⟩)) else x j)) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        show merge _ _ _ _ = merge _ _ _ _
        rw [ih (by omega)]
        congr 1
        beta_reduce
        rw [view_setRegs q m _ q.B k (by omega) (regOf_hi q m k _ hst3)]
        rw [dif_pos (by omega : k < q.B), dif_pos (by omega : k < q.B)]
        have hg : (ofT q u).getD k (tapeNe _).some = u ⟨k, by omega⟩ := by
          unfold ofT
          rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos (by omega)]
          rfl
        rw [hg]
        exact run_regOf q m k _ (hsc k (by omega)) hst _
    exact this _ le_rfl
  simp only [key]
  have hcoord : ∀ ρ : Fin q.B → Equiv.Perm (Fin q.μ),
      (piF q.B fun _ => PMF.uniformOfFintype (Circuit.Tape (ccRD w q.μ))).map (fun u =>
        Post fun j : Fin q.B => OptShuffle.output (cRD w q.μ) (tO q.μ (u j))
          (x j ∘ ⇑(ρ j))) =
      (piF q.B fun j => (PMF.uniformOfFintype (Circuit.Tape (cRD w q.μ))).map fun t =>
        OptShuffle.output (cRD w q.μ) t (x j ∘ ⇑(ρ j))).map Post := by
    intro ρ
    have e : ∀ j : Fin q.B, (PMF.uniformOfFintype (Circuit.Tape (ccRD w q.μ))).map (fun t =>
        OptShuffle.output (cRD w q.μ) (tO q.μ t) (x j ∘ ⇑(ρ j))) =
        (PMF.uniformOfFintype (Circuit.Tape (cRD w q.μ))).map fun t =>
          OptShuffle.output (cRD w q.μ) t (x j ∘ ⇑(ρ j)) := by
      intro j
      rw [← tO_unif q.μ, PMF.map_comp]
      rfl
    rw [piF_congr _ _ _ (fun j => (e j).symm), piF_map, PMF.map_comp]
    rfl
  simp only [hcoord]
  rw [← PMF.map_bind]
  rw [← piF_bind q.B (fun j => PMF.uniformOfFinset (H j) (hH j)) (fun j ρj =>
    (PMF.uniformOfFintype (Circuit.Tape (cRD w q.μ))).map fun t =>
      OptShuffle.output (cRD w q.μ) t (x j ∘ ⇑ρj))]
  rw [piF_congr _ _ _ (fun j => rd_unif hμ dum (x j) (hx j) (H j) (hH j) (hHc j))]
  rw [piF_map, PMF.map_comp]
  rfl
theorem loopLaw_unif {α : Type} [Fintype α] [Nonempty α] (τ : ℕ → OblivRAM.Trace) :
    ∀ (k : ℕ) (h : List α),
      CombX.Loop.loopLaw (fun _ => PMF.uniformOfFintype α) (fun h _ => τ h.length) k h =
        (piF k fun _ => PMF.uniformOfFintype α).map fun u => (h ++ List.ofFn u, trT τ h.length k)
  | 0, h => by
    simp only [CombX.Loop.loopLaw, piF_zero, PMF.pure_map, List.ofFn_zero, List.append_nil, trT]
  | k + 1, h => by
    rw [CombX.Loop.loopLaw, piF_succ, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun a => ?_)
    rw [loopLaw_unif τ k (h ++ [a]), PMF.map_comp, PMF.map_comp]
    congr 1
    funext u
    simp only [Function.comp_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.length_append, List.length_singleton, trT, List.append_assoc, List.singleton_append]
end CombX.RDBins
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
theorem real_bins (q : RL) (β : ℕ → ℕ) (t : List ℕ)
    (hnw : q.n < 2 ^ w) (hβ : ∀ p, β p < q.B) (hBw : q.B < 2 ^ w)
    (ht : t.length = q.B) (hK : ∀ x ∈ t, x < 2 ^ w) (hst : 3 * q.μ ≤ q.st) (hW : 3 * q.n ≤ q.W0)
    (J : Fin q.n → Elem w) (π : Equiv.Perm (Fin q.n)) (j : Fin q.B) :
    OblivCircuit.readRecs w 3 q.μ (q.binA + q.st * j) (mRt q β (loadArr (J ∘ ⇑π)) t) =
      binX (μ := q.μ) (rho (Lf t) β (fun p _ => hβ p) ∘ ⇑π.symm) J j := by
  funext s i
  unfold OblivCircuit.readRecs binX
  have hz : ∀ a, q.W0 ≤ a → loadArr (J ∘ ⇑π) a = Word.zero w := fun a ha => by
    unfold loadArr; rw [dif_neg (by omega)]
  have hinj : Function.Injective (rho (Lf t) β (fun p _ => hβ p) (μ := q.μ) ∘ ⇑π.symm) :=
    (rho_inj (Lf t) β (fun p _ => hβ p)).comp π.symm.injective
  by_cases hex : ∃ p : Fin q.n, rho (Lf t) β (fun p _ => hβ p) (μ := q.μ) p = Sum.inl (j, s)
  · obtain ⟨p, hp⟩ := hex
    have hk : kp q.μ (Lf t) β p := by
      unfold rho at hp; split_ifs at hp with h
      · exact h
    have hjs : β p = j.val ∧ rk β p = s.val := by
      unfold rho at hp; rw [dif_pos hk] at hp
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hp
      exact ⟨congrArg Fin.val hp.1, congrArg Fin.val hp.2⟩
    have e := mRt_kept q β (loadArr (J ∘ ⇑π)) t hnw hβ hBw ht hK hst hW p i.val p.2 i.2 hk
    rw [hjs.1, hjs.2, loadArr_rec _ p i.val p.2 i.2] at e
    have hr : rinv (rho (Lf t) β (fun p _ => hβ p) (μ := q.μ) ∘ ⇑π.symm) (Sum.inl (j, s)) =
        some (π p) := by
      rw [← hp]
      have := rinv_some _ hinj (π p)
      simpa using this
    rw [hr]
    simp only [Option.bind_some, Function.comp_apply] at e ⊢
    rw [e]
  · push Not at hex
    have hr : rinv (rho (Lf t) β (fun p _ => hβ p) (μ := q.μ) ∘ ⇑π.symm) (Sum.inl (j, s)) = none :=
      rinv_none _ _ (fun i => hex (π.symm i))
    rw [hr]
    have e := mRt_empty q β (loadArr (J ∘ ⇑π)) t hnw hβ hBw ht hK hst j s i.val j.2 s.2 i.2
      (fun p hp ⟨h1, h2, h3⟩ => hex ⟨p, hp⟩ (by
        unfold rho; rw [dif_pos h3]
        congr 1
        exact Prod.ext (Fin.ext h1) (Fin.ext h2))) hz
    rw [e]
    rfl
def actF (ρ : Fin B → Equiv.Perm (Fin μ)) : Role n B μ → Role n B μ
  | Sum.inl (j, s) => Sum.inl (j, ρ j s)
  | Sum.inr q => Sum.inr q
def actS (ρ : Fin B → Equiv.Perm (Fin μ)) : Equiv.Perm (Role n B μ) where
  toFun := actF ρ
  invFun := actF fun j => (ρ j).symm
  left_inv r := by rcases r with ⟨j, s⟩ | q <;> simp [actF]
  right_inv r := by rcases r with ⟨j, s⟩ | q <;> simp [actF]
theorem binX_relab (ρ : Fin B → Equiv.Perm (Fin μ)) (Ro : Fin n → Role n B μ)
    (hRo : Function.Injective Ro) (J : Fin n → Elem w) (j : Fin B) :
    binX (⇑(actS ρ) ∘ Ro) J j = binX Ro J j ∘ ⇑(ρ j).symm := by
  funext s
  unfold binX
  simp only [Function.comp_apply]
  congr 2
  by_cases hex : ∃ i, Ro i = Sum.inl (j, (ρ j).symm s)
  · obtain ⟨i, hi⟩ := hex
    have h1 : (⇑(actS ρ) ∘ Ro) i = Sum.inl (j, s) := by
      simp only [Function.comp_apply, hi]; simp [actS, actF]
    rw [← h1, ← hi, rinv_some _ ((actS ρ).injective.comp hRo), rinv_some _ hRo]
  · push Not at hex
    rw [rinv_none _ _ hex, rinv_none]
    intro i hi
    apply hex i
    have : Ro i = (actS ρ).symm (Sum.inl (j, s)) := by
      rw [← hi]; simp
    rw [this]; rfl
noncomputable def Hs (μ L : ℕ) : Finset (Equiv.Perm (Fin μ)) := by
  classical exact Finset.univ.filter fun ρ => ∀ s : Fin μ, L ≤ s.val → ρ s = s
theorem one_mem_Hs (μ L : ℕ) : (1 : Equiv.Perm (Fin μ)) ∈ Hs μ L := by
  classical
  unfold Hs; simp
theorem mem_Hs (μ L : ℕ) (ρ : Equiv.Perm (Fin μ)) : ρ ∈ Hs μ L ↔ ∀ s : Fin μ, L ≤ s.val → ρ s = s := by
  classical
  unfold Hs; simp
theorem Hs_lt (μ L : ℕ) (ρ : Equiv.Perm (Fin μ)) (hρ : ρ ∈ Hs μ L) (s : Fin μ) (hs : s.val < L) :
    (ρ s).val < L := by
  rw [mem_Hs] at hρ
  by_contra h
  push Not at h
  have := hρ (ρ s) h
  have := ρ.injective this
  rw [this] at h; omega
theorem actS_mset (L : ℕ → ℕ) (ρ : Fin B → Equiv.Perm (Fin μ)) (hρ : ∀ j : Fin B, ρ j ∈ Hs μ (L j))
    (r : Role n B μ) (hr : r ∈ Mset n B μ L) : actS ρ r ∈ Mset n B μ L := by
  rcases r with ⟨j, s⟩ | q
  · show (ρ j s).val < L j.val
    exact Hs_lt μ (L j) (ρ j) (hρ j) s hr
  · exact hr
theorem Hs_closed (L : ℕ) (x : Fin μ → OblivCircuit.Rec w 3) (hx : ∀ s : Fin μ, L ≤ s.val → isDum x s)
    (ρ : Equiv.Perm (Fin μ)) (hρ : ρ ∈ Hs μ L) (π : Equiv.Perm (Fin μ)) (hπ : π ∈ SF (x ∘ ⇑ρ)) :
    ρ * π ∈ Hs μ L := by
  rw [mem_Hs] at hρ ⊢
  rw [mem_SF] at hπ
  intro s hs
  have h1 : isDum (x ∘ ⇑ρ) s := by
    show isDum x (ρ s); rw [hρ s hs]; exact hx s hs
  rw [Equiv.Perm.coe_mul, Function.comp_apply, hπ s h1, hρ s hs]
end CombX.FictBins
end
section
set_option autoImplicit false
namespace CombX.FictRD
open OblivRAM OblivHT CombX.Compact CombX.Roles CombX.RDUnif CombX.RDBins CombX.FictBins CombX.PiF CombX.RDLoop
variable {w n : ℕ}
noncomputable def HN (μ B : ℕ) (L : ℕ → ℕ) (j : ℕ) : Finset (Equiv.Perm (Fin μ)) :=
  if j < B then Hs μ (L j) else {1}
theorem HN_ne (μ B : ℕ) (L : ℕ → ℕ) (j : ℕ) : (HN μ B L j).Nonempty := by
  unfold HN; split_ifs
  · exact ⟨1, one_mem_Hs _ _⟩
  · exact ⟨1, Finset.mem_singleton_self _⟩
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
namespace CombX.FictInv
open OblivRAM OblivHT CombX.Compact CombX.Roles CombX.RDUnif CombX.RDBins CombX.FictBins CombX.PiF CombX.RDLoop CombX.FictRD
variable {w n : ℕ}
theorem fict_rd_inv (q : RDP) (hμ : q.μ < 2 ^ w) (hw : 1 ≤ w)
    (m : (Fin n → Role n q.B q.μ) → Mem w)
    (hm : ∀ (ρ : Fin q.B → Equiv.Perm (Fin q.μ)) (Ro : Fin n → Role n q.B q.μ), m (⇑(actS ρ) ∘ Ro) = m Ro)
    (hsc : ∀ Ro, ∀ j < q.B, ∀ a, 3 * q.μ ≤ a → a < 3 * q.μ + (cRD w q.μ).cost →
      m Ro (bb q j + a) = Word.zero w)
    (hst : 3 * q.μ + (cRD w q.μ).cost ≤ q.st)
    (r₀ : Fin n → Role n q.B q.μ) (hr₀ : Function.Injective r₀) (L : ℕ → ℕ)
    (hrange : Set.range r₀ = Mset n q.B q.μ L) (J : Fin n → Elem w) {α : Type}
    (F : (Fin n → Role n q.B q.μ) → Mem w → PMF α)
    (hF : ∀ (ρ : Fin q.B → Equiv.Perm (Fin q.μ)) (Ro : Fin n → Role n q.B q.μ), F (⇑(actS ρ) ∘ Ro) = F Ro) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun σ =>
      (piF q.B fun _ => PMF.uniformOfFintype (OblivCircuit.Circuit.Tape (ccRD w q.μ))).bind fun u =>
        F (r₀ ∘ ⇑σ) (memRD q (withBins q (m (r₀ ∘ ⇑σ)) (xN (r₀ ∘ ⇑σ) J)) (ofT q u))) =
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun σ =>
      (piF q.B fun _ => PMF.uniformOfFintype (Equiv.Perm (Fin q.μ))).bind fun π =>
        F (r₀ ∘ ⇑σ) (withBins q (m (r₀ ∘ ⇑σ)) fun j => if hj : j < q.B then xN (r₀ ∘ ⇑σ) J j ∘ ⇑(π ⟨j, hj⟩)
          else xN (r₀ ∘ ⇑σ) J j)) := by
  classical
  set T : (Fin n → Role n q.B q.μ) → PMF α := fun Ro =>
    (piF q.B fun _ => PMF.uniformOfFintype (OblivCircuit.Circuit.Tape (ccRD w q.μ))).bind fun u =>
      F Ro (memRD q (withBins q (m Ro) (xN Ro J)) (ofT q u)) with hT
  set ν : PMF (Equiv.Perm (Role n q.B q.μ)) :=
    (piF q.B fun j => PMF.uniformOfFinset (HN q.μ q.B L j) (HN_ne _ _ _ j)).map
      (fun ρ => actS fun j => (ρ j).symm) with hν
  have hνs : ∀ a ∈ ν.support, ∀ k, ∃ k', a (r₀ k) = r₀ k' := by
    intro a ha k
    rw [hν, PMF.support_map] at ha
    obtain ⟨ρ, hρ, rfl⟩ := ha
    have hρj := mem_support_piF _ _ ρ hρ
    have hmem : r₀ k ∈ Mset n q.B q.μ L := hrange ▸ ⟨k, rfl⟩
    have h2 := actS_mset L (fun j => (ρ j).symm) (fun j => by
      have := hρj j
      rw [PMF.mem_support_uniformOfFinset_iff] at this
      unfold HN at this; rw [if_pos j.2] at this
      rw [mem_Hs] at this ⊢
      intro s hs
      have e := this s hs
      rw [Equiv.symm_apply_eq]; exact e.symm) (r₀ k) hmem
    rw [← hrange] at h2
    obtain ⟨k', hk'⟩ := h2
    exact ⟨k', hk'.symm⟩
  have step1 : (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun σ => T (r₀ ∘ ⇑σ)) =
      ν.bind fun a => (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun σ => T (⇑a ∘ r₀ ∘ ⇑σ) := by
    have e := role_avg r₀ hr₀ ν hνs
    have k := congrArg (fun p => p.bind T) e
    simp only [PMF.bind_map, PMF.bind_bind] at k
    exact k
  show (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun σ => T (r₀ ∘ ⇑σ)) = _
  rw [step1, hν, PMF.bind_map]
  have hrel : ∀ (ρ : Fin q.B → Equiv.Perm (Fin q.μ)) (σ : Equiv.Perm (Fin n)),
      xN (⇑(actS fun j => (ρ j).symm) ∘ r₀ ∘ ⇑σ) J =
        fun j => if hj : j < q.B then xN (r₀ ∘ ⇑σ) J j ∘ ⇑(ρ ⟨j, hj⟩) else xN (r₀ ∘ ⇑σ) J j := by
    intro ρ σ
    funext j
    unfold xN
    split_ifs with hj
    · rw [binX_relab _ _ (hr₀.comp σ.injective)]
      simp
    · rfl
  have e2 : ((fun a : Equiv.Perm (Role n q.B q.μ) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun σ => T (⇑a ∘ r₀ ∘ ⇑σ)) ∘
      fun ρ : Fin q.B → Equiv.Perm (Fin q.μ) => actS fun j => (ρ j).symm) =
      fun ρ : Fin q.B → Equiv.Perm (Fin q.μ) =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun σ =>
        (piF q.B fun _ => PMF.uniformOfFintype (OblivCircuit.Circuit.Tape (ccRD w q.μ))).bind
          fun u => F (r₀ ∘ ⇑σ) (memRD q (withBins q (m (r₀ ∘ ⇑σ)) (fun j => if hj : j < q.B then
            xN (r₀ ∘ ⇑σ) J j ∘ ⇑(ρ ⟨j, hj⟩) else xN (r₀ ∘ ⇑σ) J j)) (ofT q u)) := by
    funext ρ
    simp only [Function.comp_apply]
    refine congrArg (PMF.bind _) (funext fun σ => ?_)
    rw [hT]
    dsimp only
    rw [hrel, hm, hF]
  rw [e2]
  conv_lhs => rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun σ => ?_)
  have hx : ∀ j i, isDum (xN (r₀ ∘ ⇑σ) J j) i → xN (r₀ ∘ ⇑σ) J j i = encElem none := by
    intro j i hi
    unfold xN at hi ⊢
    split_ifs with hj
    · rw [dif_pos hj] at hi
      exact isDum_enc hw _ i hi
    · rfl
  have hHc : ∀ j, ∀ ρ ∈ HN q.μ q.B L j, ∀ π ∈ SF (xN (r₀ ∘ ⇑σ) J j ∘ ⇑ρ), ρ * π ∈ HN q.μ q.B L j := by
    intro j ρ hρ π hπ
    unfold HN at hρ ⊢
    split_ifs at hρ ⊢ with hj
    · refine Hs_closed (L j) _ (fun s hs => encElem_none_isDum hw _ s ?_) ρ hρ π hπ
      unfold xN binX
      rw [dif_pos hj]
      congr 1
      rw [rinv_none]
      · rfl
      intro i hi
      have : (r₀ ∘ ⇑σ) i ∈ Mset n q.B q.μ L := by rw [← hrange]; exact ⟨σ i, rfl⟩
      rw [hi] at this
      have h' : s.val < L j := this
      omega
    · rw [Finset.mem_singleton] at hρ ⊢
      subst hρ
      rw [one_mul]
      rw [mem_SF] at hπ
      ext s
      unfold xN at hπ
      rw [dif_neg hj] at hπ
      have := hπ s (encElem_none_isDum hw _ s rfl)
      simp [this]
  have e := rd_bins q hμ (m (r₀ ∘ ⇑σ)) (hsc (r₀ ∘ ⇑σ)) hst (encElem none) (xN (r₀ ∘ ⇑σ) J) hx (HN q.μ q.B L)
    (HN_ne _ _ _) hHc
  have k := congrArg (fun p => p.bind (F (r₀ ∘ ⇑σ))) e
  simp only [PMF.bind_map, PMF.bind_bind] at k
  have hpi : (piF q.B fun j => PMF.uniformOfFinset (HN q.μ q.B L j) (HN_ne _ _ _ j)) =
      (piF q.B fun j : Fin q.B => PMF.uniformOfFinset (HN q.μ q.B L ↑j) (HN_ne _ _ _ ↑j)) := rfl
  rw [hpi]
  convert k using 1 <;> rfl
end CombX.FictInv
end
section
set_option autoImplicit false
namespace CombX.BuildPh
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Loop CombX.LoopNF
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem nf_eq {X : Type} (d : X) (p : PMF (Option X)) (h : none ∉ p.support) :
    p = (nfLaw d p).map some := by
  unfold nfLaw
  rw [PMF.map_comp]
  conv_lhs => rw [← PMF.map_id p]
  refine (PMF.map_congr_of_support ?_).symm
  intro o ho
  rcases o with _ | x
  · exact absurd ho h
  · rfl
where
  PMF.map_congr_of_support {α β : Type} {p : PMF α} {f g : α → β}
      (hfg : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
    ext b
    simp only [PMF.map_apply]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ p.support
    · rw [hfg a ha]
    · rw [(PMF.apply_eq_zero_iff p a).mpr ha]; simp
theorem mem_nfLaw {X : Type} (d : X) (p : PMF (Option X)) (h : none ∉ p.support) (x : X)
    (hx : x ∈ (nfLaw d p).support) : some x ∈ p.support := by
  unfold nfLaw at hx
  rw [PMF.support_map] at hx
  obtain ⟨o, ho, rfl⟩ := hx
  rcases o with _ | y
  · exact absurd ho h
  · exact ho
section phase
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w)
theorem buildPh (hP : CtlDep P) (cl : CallS w) (hC : cl.C < 2 ^ w * 2 ^ w)
    (pc pc1 pc2 : ℕ) (hret : ∀ x, cl.ret x = setPc x pc2) (W : Regs w 960)
    (r0 : Regs w 990) (q : ℕ) (f k b c : Word w) (cn : ℕ) (hcn : cn < 2 ^ w * 2 ^ w)
    (fu f2 : ℕ) (mem : Mem w)
    (hPr : P (aS r0 pc q f k b c cn) = none)
    (hc : ctl0 (aS r0 pc q f k b c cn) =
      .sample 1 Nat.one_pos (fun _ => winS (aS r0 pc q f k b c cn) W pc1))
    (hD : D (aS (ext r0 W) pc1 q f k b c cn) = false)
    (hPs : P (aS (ext r0 W) pc1 q f k b c cn) = some cl)
    (hin : none ∉ (cl.M.run O fu W (view cl.base cl.Sp mem)).support)
    (hg : ∀ x : Res w, some x ∈ (cl.M.run O fu W (view cl.base cl.Sp mem)).support →
      (∀ e ∈ x.2.2, e.2 < cl.Sp) ∧ cn + x.2.2.length ≤ cl.C ∧
      none ∉ ((gM P D Cm Sm ctl0).run O f2 (aS (ext r0 x.1) pc2 q f k b c
        (cn + x.2.2.length)) (merge cl.base cl.Sp mem x.2.1)).support) :
    (gM P D Cm Sm ctl0).run O (1 + (fu + 1 + f2)) (aS r0 pc q f k b c cn) mem =
      (nfLaw dRes (cl.M.run O fu W (view cl.base cl.Sp mem))).bind fun x =>
        ((gM P D Cm Sm ctl0).run O f2 (aS (ext r0 x.1) pc2 q f k b c (cn + x.2.2.length))
          (merge cl.base cl.Sp mem x.2.1)).map (Machine.appendOut (relT cl.base x.2.2)) :=
  callPh O hP cl hC pc pc1 pc2 hret W r0 q f k b c cn hcn fu f2 mem hPr hc hD hPs _ id
    (nf_eq dRes _ hin) (fun x hx => hg x (mem_nfLaw dRes _ hin x hx))
end phase
theorem run_loop_nfR {K' : ℕ} {α : Type} (N : Machine w K') (O : Oracle w)
    (st : List α → Regs w K' × Mem w) (κ : List α → PMF α) (τ : List α → α → Trace) (c K : ℕ)
    (R : List α → Prop) (hR : ∀ h x, R h → x ∈ (κ h).support → R (h ++ [x]))
    (hstep : ∀ h F, R h → h.length < K →
      (∀ x ∈ (κ h).support, none ∉ (N.run O F (st (h ++ [x])).1 (st (h ++ [x])).2).support) →
      N.run O (c + F) (st h).1 (st h).2 =
        (κ h).bind fun x => (N.run O F (st (h ++ [x])).1 (st (h ++ [x])).2).map
          (Machine.appendOut (τ h x))) :
    ∀ k h F, R h → h.length + k ≤ K →
      (∀ p ∈ (loopLaw κ τ k h).support, none ∉ (N.run O F (st p.1).1 (st p.1).2).support) →
      N.run O (k * c + F) (st h).1 (st h).2 =
        (loopLaw κ τ k h).bind fun p => (N.run O F (st p.1).1 (st p.1).2).map
          (Machine.appendOut p.2) := by
  intro k
  induction k with
  | zero =>
    intro h F _ _ _
    simp only [Nat.zero_mul, Nat.zero_add, loopLaw, PMF.pure_bind]
    conv_lhs => rw [← PMF.map_id (N.run O F (st h).1 (st h).2)]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
  | succ k ih =>
    intro h F hRh hk hnf
    have hIH : ∀ x ∈ (κ h).support, N.run O (k * c + F) (st (h ++ [x])).1 (st (h ++ [x])).2 =
        (loopLaw κ τ k (h ++ [x])).bind fun p => (N.run O F (st p.1).1 (st p.1).2).map
          (Machine.appendOut p.2) := fun x hx =>
      ih _ _ (hR h x hRh hx) (by simp; omega)
        fun p hp => hnf (p.1, τ h x ++ p.2) (loopLaw_succ_mem κ τ k h x hx p hp)
    rw [show (k + 1) * c + F = c + (k * c + F) by ring, hstep h _ hRh (by omega) (fun x hx => by
      rw [hIH x hx]
      refine nf_bind _ _ fun p hp => ?_
      rw [none_map_appendOut]
      exact hnf (p.1, τ h x ++ p.2) (loopLaw_succ_mem κ τ k h x hx p hp)), loopLaw, PMF.bind_bind]
    refine bcs' _ _ _ fun x hx => ?_
    rw [hIH x hx, PMF.map_bind, PMF.bind_map]
    congr 1; funext p
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
theorem memF_snoc (q : BLP w) (h : List (Res w)) (x : Res w) :
    ∀ k m, memF q k m (h ++ [x]) = merge (q.bA + q.st * (k + h.length)) q.st (memF q k m h) x.2.1 := by
  induction h with
  | nil => intro k m; simp [memF]
  | cons y h ih =>
    intro k m
    simp only [List.cons_append, memF, List.length_cons]
    rw [ih]; congr 2; ring
theorem baseB_snoc (r0 : Regs w 990) (h : List (Res w)) (x : Res w) :
    baseB r0 (h ++ [x]) = ext (baseB r0 h) x.1 := by
  unfold baseB; rw [List.foldl_append]; rfl
theorem cnB_snoc (c0 : ℕ) (h : List (Res w)) (x : Res w) :
    cnB c0 (h ++ [x]) = cnB c0 h + x.2.2.length := by
  unfold cnB; simp [List.sum_append]; ring
def stB (q : BLP w) (r0 : Regs w 990) (c0 : ℕ) (m : Mem w) (h : List (Res w)) :
    Regs w 990 × Mem w :=
  (aS (baseB r0 h) q.p0 h.length (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w)
    (cnB c0 h), memF q 0 m h)
def exB (q : BLP w) (r0 : Regs w 990) (c0 : ℕ) (m : Mem w) (h : List (Res w)) :
    Regs w 990 × Mem w :=
  (aS (baseB r0 h) q.pe 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w)
    (cnB c0 h), memF q 0 m h)
theorem pcv_aS (hw : 16 ≤ w) (pc : ℕ) (hpc : pc < 65536) (r' : Regs w 990) (q' : ℕ) (f k b c : Word w)
    (cn : ℕ) : pcv (aS r' pc q' f k b c cn) = pc := aS_pcv hw _ _ _ _ _ _ _ _ hpc
section loop
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (q : BLP w) (hw : 16 ≤ w)
  (hpc : q.p0 < 65536 ∧ q.p1 < 65536 ∧ q.p2 < 65536 ∧ q.pe < 65536 ∧ q.p0 ≠ q.p2 ∧ q.p1 ≠ 0 ∧
    q.p0 ≠ 0 ∧ q.pe ≠ 0)
  (hP : CtlDep P) (hD : ∀ s, pcv s ≠ 0 → D s = false)
  (hph : ∀ s, (pcv s = q.p0 ∨ pcv s = q.p2) → P s = none ∧ ctl0 s = ctlBL q s)
  (hsel : ∀ s, pcv s = q.p1 → (s iR).val < q.B → P s = some (binCall q (s iR).val))
  (hBw : q.B < 2 ^ w) (hCw : q.C < 2 ^ w * 2 ^ w)
  (r0 : Regs w 990) (c0 : ℕ) (m : Mem w)
  (R : List (Res w) → Prop)
  (hRin : ∀ h, R h → h.length < q.B →
    none ∉ (q.M.run O q.fu q.W (view (q.bA + q.st * h.length) q.st (memF q 0 m h))).support ∧
    cnB c0 h < q.C ∧
    ∀ x : Res w, some x ∈ (q.M.run O q.fu q.W
        (view (q.bA + q.st * h.length) q.st (memF q 0 m h))).support →
      (∀ e ∈ x.2.2, e.2 < q.st) ∧ cnB c0 h + x.2.2.length < q.C ∧ R (h ++ [x]))
include hw hpc hP hD hph hsel hBw hCw hRin
theorem iterB (h : List (Res w)) (hR : R h) (hh : h.length < q.B) (F : ℕ)
    (hnf : ∀ x ∈ (κB q O m h).support, none ∉ ((gM P D Cm Sm ctl0).run O F
      (stB q r0 c0 m (h ++ [x])).1 (stB q r0 c0 m (h ++ [x])).2).support) :
    (gM P D Cm Sm ctl0).run O (fuB q + F) (stB q r0 c0 m h).1 (stB q r0 c0 m h).2 =
      (κB q O m h).bind fun x => ((gM P D Cm Sm ctl0).run O F
        (stB q r0 c0 m (h ++ [x])).1 (stB q r0 c0 m (h ++ [x])).2).map
        (Machine.appendOut (τB q h x)) := by
  obtain ⟨hin, hcn, hxs⟩ := hRin h hR hh
  set j := h.length with hj
  set cn := cnB c0 h with hcnd
  set r := baseB r0 h with hr
  set z := Word.zero w with hz
  have hjv : (wd w j).val = j := Nat.mod_eq_of_lt (by omega)
  have hP0 := hph (aS r q.p0 j z z z z cn) (Or.inl (pcv_aS hw q.p0 hpc.1 _ _ _ _ _ _ _))
  have hc : ctl0 (aS r q.p0 j z z z z cn) =
      .sample 1 Nat.one_pos (fun _ => winS (aS r q.p0 j z z z z cn) q.W q.p1) := by
    rw [hP0.2]; unfold ctlBL
    simp only [pcv_aS hw q.p0 hpc.1, (aS_get _ _ _ _ _ _ _ _).2.1, hjv, eq_self_iff_true, if_true,
      if_pos hh]
  have hD1 : D (aS (ext r q.W) q.p1 j z z z z cn) = false :=
    hD _ (by rw [pcv_aS hw q.p1 hpc.2.1]; exact hpc.2.2.2.2.2.1)
  have hPs : P (aS (ext r q.W) q.p1 j z z z z cn) = some (binCall q j) := by
    rw [hsel _ (pcv_aS hw q.p1 hpc.2.1 _ _ _ _ _ _ _)
      (by rw [(aS_get _ _ _ _ _ _ _ _).2.1, hjv]; omega), (aS_get _ _ _ _ _ _ _ _).2.1, hjv]
  have hskip : ∀ (x : Res w) (m' : Mem w) (F' : ℕ), cn + x.2.2.length < q.C →
      (gM P D Cm Sm ctl0).run O (1 + F') (aS (ext r x.1) q.p2 j z z z z (cn + x.2.2.length)) m' =
      (gM P D Cm Sm ctl0).run O F' (aS (ext r x.1) q.p0 (j + 1) z z z z (cn + x.2.2.length)) m' := by
    intro x m' F' hle
    have hP2 := hph (aS (ext r x.1) q.p2 j z z z z (cn + x.2.2.length))
      (Or.inr (pcv_aS hw q.p2 hpc.2.2.1 _ _ _ _ _ _ _))
    have e : ctl0 (aS (ext r x.1) q.p2 j z z z z (cn + x.2.2.length)) =
        .sample 1 Nat.one_pos (fun _ => setT (aS (ext r x.1) q.p2 j z z z z
          (cn + x.2.2.length)) q.p0 (j + 1) z z z z) := by
      rw [hP2.2]; unfold ctlBL
      simp only [pcv_aS hw q.p2 hpc.2.2.1, (aS_get _ _ _ _ _ _ _ _).2.1, hjv,
        if_neg (Ne.symm hpc.2.2.2.2.1), eq_self_iff_true, if_true]
      rfl
    have d := stepS (Cm := Cm) (Sm := Sm) O hw hD (ext r x.1) q.p2 j z z z z
      (cn + x.2.2.length) m' q.p0 (j + 1) hpc.1 hpc.2.2.2.2.2.2.1 hP2.1 (by omega)
      z z z z e
    rw [run_det d]
    conv_rhs => rw [← PMF.map_id ((gM P D Cm Sm ctl0).run O F' _ m')]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
  have hnext : ∀ x, stB q r0 c0 m (h ++ [x]) =
      (aS (ext r x.1) q.p0 (j + 1) z z z z (cn + x.2.2.length),
        merge (q.bA + q.st * j) q.st (memF q 0 m h) x.2.1) := by
    intro x
    unfold stB
    rw [baseB_snoc, cnB_snoc, memF_snoc]
    simp only [List.length_append, List.length_singleton, Nat.zero_add]
    rfl
  have hb := buildPh (Cm := Cm) (Sm := Sm) O hP (binCall q j) hCw q.p0 q.p1 q.p2 (fun x => rfl) q.W
    r j z z z z cn (by omega) q.fu (1 + F) (memF q 0 m h) hP0.1 hc hD1 hPs hin
    (fun x hx => by
      obtain ⟨h1, h2, -⟩ := hxs x hx
      refine ⟨h1, h2.le, ?_⟩
      rw [hskip x _ _ h2]
      have := hnf x (by
        unfold κB nfLaw; rw [PMF.support_map]; exact ⟨some x, hx, rfl⟩)
      rw [hnext] at this
      exact this)
  unfold fuB
  rw [show 1 + (q.fu + 1 + 1) + F = 1 + (q.fu + 1 + (1 + F)) by ring]
  have h0 : stB q r0 c0 m h = (aS r q.p0 j z z z z cn, memF q 0 m h) := rfl
  rw [h0]; simp only
  rw [hb]
  unfold κB
  refine bcs' _ _ _ fun x hx => ?_
  have hx' := hxs x (mem_nfLaw dRes _ hin x hx)
  rw [hskip x _ _ hx'.2.1, hnext]
  rfl
theorem exitB (h : List (Res w)) (hh : h.length = q.B) (hcn : cnB c0 h + 1 < 2 ^ w * 2 ^ w)
    (F : ℕ) :
    (gM P D Cm Sm ctl0).run O (1 + F) (stB q r0 c0 m h).1 (stB q r0 c0 m h).2 =
      (gM P D Cm Sm ctl0).run O F (exB q r0 c0 m h).1 (exB q r0 c0 m h).2 := by
  unfold stB exB
  simp only
  rw [hh]
  set z := Word.zero w
  set cn := cnB c0 h
  set r := baseB r0 h
  have hBv : (wd w q.B).val = q.B := Nat.mod_eq_of_lt (by omega)
  have hP0 := hph (aS r q.p0 q.B z z z z cn) (Or.inl (pcv_aS hw q.p0 hpc.1 _ _ _ _ _ _ _))
  have e : ctl0 (aS r q.p0 q.B z z z z cn) =
      .sample 1 Nat.one_pos (fun _ => setT (aS r q.p0 q.B z z z z cn) q.pe 0 z z z z) := by
    rw [hP0.2]; unfold ctlBL
    simp only [pcv_aS hw q.p0 hpc.1, (aS_get _ _ _ _ _ _ _ _).2.1, hBv, eq_self_iff_true, if_true,
      lt_irrefl, if_false]
    rfl
  have d := stepS (Cm := Cm) (Sm := Sm) O hw hD r q.p0 q.B z z z z cn (memF q 0 m h) q.pe 0
    hpc.2.2.2.1 hpc.2.2.2.2.2.2.2 hP0.1 hcn z z z z e
  rw [run_det d]
  conv_rhs => rw [← PMF.map_id ((gM P D Cm Sm ctl0).run O F _ _)]
  congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
theorem binLoop (hR0 : R []) (F : ℕ)
    (hfin : ∀ p ∈ (loopLaw (κB q O m) (τB q) q.B []).support,
      cnB c0 p.1 + 1 < 2 ^ w * 2 ^ w ∧
      none ∉ ((gM P D Cm Sm ctl0).run O F (exB q r0 c0 m p.1).1 (exB q r0 c0 m p.1).2).support) :
    (gM P D Cm Sm ctl0).run O (q.B * fuB q + (1 + F))
        (aS r0 q.p0 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) c0) m =
      (loopLaw (κB q O m) (τB q) q.B []).bind fun p =>
        ((gM P D Cm Sm ctl0).run O F (exB q r0 c0 m p.1).1 (exB q r0 c0 m p.1).2).map
          (Machine.appendOut p.2) := by
  have hL : ∀ p ∈ (loopLaw (κB q O m) (τB q) q.B []).support, p.1.length = q.B := fun p hp => by
    rw [loopLaw_length _ _ _ _ p hp]; simp
  have hRc : ∀ h x, (R h ∨ q.B ≤ h.length) → x ∈ (κB q O m h).support →
      (R (h ++ [x]) ∨ q.B ≤ (h ++ [x]).length) := by
    intro h x hRh hx
    by_cases hh : h.length < q.B
    · have hR' : R h := hRh.resolve_right (by omega)
      obtain ⟨hin, -, hx'⟩ := hRin h hR' hh
      exact Or.inl (hx' x (mem_nfLaw dRes _ hin x hx)).2.2
    · right; simp; omega
  have := run_loop_nfR (gM P D Cm Sm ctl0) O (stB q r0 c0 m) (κB q O m) (τB q) (fuB q) q.B
    (fun h => R h ∨ q.B ≤ h.length) hRc
    (fun h F hR hh hnf' => iterB O q hw hpc hP hD hph hsel hBw hCw r0 c0 m R hRin h
      (hR.resolve_right (by omega)) hh F hnf')
    q.B [] (1 + F) (Or.inl hR0) (by simp) (fun p hp => by
      rw [exitB O q hw hpc hP hD hph hsel hBw hCw r0 c0 m R hRin p.1 (hL p hp) (hfin p hp).1]
      exact (hfin p hp).2)
  have h0 : stB q r0 c0 m [] = (aS r0 q.p0 0 (Word.zero w) (Word.zero w) (Word.zero w)
      (Word.zero w) c0, m) := by simp [stB, baseB, cnB, memF]
  rw [h0] at this
  rw [this]
  refine bcs' _ _ _ fun p hp => ?_
  rw [exitB O q hw hpc hP hD hph hsel hBw hCw r0 c0 m R hRin p.1 (hL p hp) (hfin p hp).1]
end loop
end CombX.BuildPh
end
section
set_option autoImplicit false
namespace CombX.CopyORP
open OblivCircuit PerfORAM PerfORAM.Circ
variable {w : ℕ}
theorem cpGate_apply (s d : ℕ) (h : s ≠ d) (mem : ℕ → Word w) (ρ : Fin (cpGate (w := w) s d h).m) :
    (cpGate (w := w) s d h).apply mem ρ = Function.update mem d (mem s) := by
  funext a
  by_cases had : a = d
  · subst had
    rw [Function.update_self]
    exact gate_apply_addr (cpGate (w := w) s a h) mem ρ ⟨1, show 1 < 2 by norm_num⟩
  · rw [Function.update_of_ne had]
    by_cases has : a = s
    · subst has
      exact gate_apply_addr (cpGate (w := w) a d h) mem ρ ⟨0, show 0 < 2 by norm_num⟩
    · apply gate_apply_of_not_mem
      intro i hi
      fin_cases i
      · exact has (by simpa [cpGate] using hi.symm)
      · exact had (by simpa [cpGate] using hi.symm)
theorem cpL_eq (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (l : List ℕ) :
    cpL (w := w) src dst h l = l.map fun i => cpGate (src i) (dst i) (h i) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [cpL, ih]
theorem cpL_other (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) :
    ∀ (l : List ℕ) (t : (cpL (w := w) src dst h l).Tape) (mem : ℕ → Word w) (a : ℕ),
      (∀ i ∈ l, dst i ≠ a) → Circuit.run (cpL src dst h l) t mem a = mem a
  | [], _, _, _, _ => rfl
  | i :: l, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (cpL src dst h l) t ((cpGate (src i) (dst i) (h i)).apply mem ρ) a = _
      rw [cpL_other src dst h l t _ a (fun j hj => ha j (by simp [hj])), cpGate_apply,
        Function.update_of_ne (ha i (by simp)).symm]
theorem cpL_dst (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) :
    ∀ (l : List ℕ), l.Nodup → (∀ i ∈ l, ∀ j ∈ l, dst i ≠ src j) →
      (∀ i ∈ l, ∀ j ∈ l, dst i = dst j → i = j) →
      ∀ (t : (cpL (w := w) src dst h l).Tape) (mem : ℕ → Word w) (i : ℕ), i ∈ l →
        Circuit.run (cpL src dst h l) t mem (dst i) = mem (src i)
  | [], _, _, _, _, _, _, hi => by simp at hi
  | i0 :: l, hnd, hds, hinj, t, mem, i, hi => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (cpL src dst h l) t ((cpGate (src i0) (dst i0) (h i0)).apply mem ρ) (dst i) = _
      rw [cpGate_apply]
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hi with rfl | hi'
      · rw [cpL_other src dst h l t _ _ (fun j hj e => hnd'.1 (by
          rw [hinj j (by simp [hj]) i (by simp) e] at hj; exact hj)), Function.update_self]
      · rw [cpL_dst src dst h l hnd'.2 (fun a ha b hb => hds a (by simp [ha]) b (by simp [hb]))
          (fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb])) t _ i hi',
          Function.update_of_ne (hds i0 (by simp) i (by simp [hi'])).symm]
theorem cpC_run (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (N : ℕ)
    (hds : ∀ i < N, ∀ j < N, dst i ≠ src j) (hinj : ∀ i < N, ∀ j < N, dst i = dst j → i = j)
    (t : (cpC (w := w) src dst h N).Tape) (mem : ℕ → Word w) :
    (∀ i < N, Circuit.run (cpC src dst h N) t mem (dst i) = mem (src i)) ∧
    (∀ a, (∀ i < N, dst i ≠ a) → Circuit.run (cpC src dst h N) t mem a = mem a) :=
  ⟨fun i hi => cpL_dst src dst h _ (List.nodup_range) (fun a ha b hb => hds a (by simpa using ha)
      b (by simpa using hb)) (fun a ha b hb => hinj a (by simpa using ha) b (by simpa using hb)) t
      mem i (by simpa using hi),
   fun a ha => cpL_other src dst h _ t mem a (fun i hi => ha i (by simpa using hi))⟩
theorem cpC_cost (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (N : ℕ) :
    (cpC (w := w) src dst h N).cost = 2 * N := by
  simp [cpC, cpL_eq, Circuit.cost, cpGate, Function.comp_def, List.sum_replicate, mul_comm]
theorem cpC_length (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (N : ℕ) :
    (cpC (w := w) src dst h N).length = N := by
  simp [cpC, cpL_eq]
theorem cpC_det (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (N : ℕ) :
    (cpC (w := w) src dst h N).Deterministic := by
  intro g hg; simp only [cpC, cpL_eq, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg; rfl
theorem cpC_arity (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (N : ℕ) :
    (cpC (w := w) src dst h N).MaxArity 2 := by
  intro g hg; simp only [cpC, cpL_eq, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg; exact le_rfl
theorem cpC_addr (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (N : ℕ) :
    ∀ g ∈ cpC (w := w) src dst h N, ∀ k, ∃ i < N, g.addr k = src i ∨ g.addr k = dst i := by
  intro g hg k
  simp only [cpC, cpL_eq, List.mem_map, List.mem_range] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  refine ⟨i, hi, ?_⟩
  fin_cases k
  · left; rfl
  · right; rfl
section orp
variable (hORP : ORPStmt) (m d : ℕ)
theorem orpG_arity : (orpG hORP w m d).MaxArity 8 :=
  renC_arity (fun g hg => (Classical.choose_spec (orp_ex hORP w m)).1 g (CombX.Prune0.mem_prune hg)) _ _
theorem orpG_sample : (orpG hORP w m d).MaxSample (2 ^ w) :=
  renC_sample (fun g hg => (Classical.choose_spec (orp_ex hORP w m)).2.1 g (CombX.Prune0.mem_prune hg)) _ _
theorem orpG_addr : ∀ g ∈ orpG hORP w m d, ∀ i, g.addr i < 3 * m + d + bsz m ∧
    (3 * m ≤ g.addr i → 3 * m + d ≤ g.addr i) := by
  intro g hg i
  simp only [orpG, renC, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  have := (Classical.choose_spec (orp_ex hORP w m)).2.2.2.1 g' (CombX.Prune0.mem_prune hg') i
  simp only [renGate, fG]
  split_ifs <;> omega
theorem orpG_run (t : (orpG hORP w m d).Tape) (mem : ℕ → Word w) :
    Circuit.run (orpG hORP w m d) t mem = fun a =>
      if a < 3 * m then Circuit.run (cORP hORP w m) (tapeRen _ _ _ t) (mem ∘ fG d (3 * m)) a
      else if a < 3 * m + d then mem a
      else Circuit.run (cORP hORP w m) (tapeRen _ _ _ t) (mem ∘ fG d (3 * m)) (a - d) := by
  funext a
  have himg := congrFun (run_renC_img (fG d (3 * m)) (fG_inj d (3 * m)) (cORP hORP w m) t mem)
  split_ifs with h1 h2
  · have := himg a; simp only [fG, if_pos h1] at this; exact this
  · apply run_untouched
    intro g hg i e
    have := (orpG_addr hORP m d g hg i)
    omega
  · have := himg (a - d); simp only [fG, if_neg (show ¬ a - d < 3 * m by omega)] at this
    rw [show a - d + d = a by omega] at this
    exact this
theorem orpG_law (hm : m < 2 ^ w) (mem : ℕ → Word w)
    (hz : ∀ a, 3 * m + d ≤ a → a < 3 * m + d + bsz m → mem a = Word.zero w) :
    (PMF.uniformOfFintype (orpG hORP w m d).Tape).map (fun t => Circuit.run (orpG hORP w m d) t mem) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin m))).map
        (fun π : Equiv.Perm (Fin m) => writeRecs mem 0 (readRecs w 3 m 0 mem ∘ ⇑π)) := by
  set G : (ℕ → Word w) → (ℕ → Word w) := fun y a =>
    if a < 3 * m then y a else if a < 3 * m + d then mem a else y (a - d) with hG
  have h1 : (fun t => Circuit.run (orpG hORP w m d) t mem) =
      (fun u => G (Circuit.run (cORP hORP w m) u (mem ∘ fG d (3 * m)))) ∘
        (tapeRen (fG d (3 * m)) (fG_inj d (3 * m)) (cORP hORP w m)) := by
    funext t; rw [orpG_run]; rfl
  rw [h1]
  refine (map_uniform_equiv (tapeRen (fG d (3 * m)) (fG_inj d (3 * m)) (cORP hORP w m))
    (fun u => G (Circuit.run (cORP hORP w m) u (mem ∘ fG d (3 * m))))).trans ?_
  have hlaw : (PMF.uniformOfFintype (cORP hORP w m).Tape).map
      (fun t => Circuit.run (cORP hORP w m) t (mem ∘ fG d (3 * m))) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin m))).map (fun π : Equiv.Perm (Fin m) =>
        writeRecs (mem ∘ fG d (3 * m)) 0 (readRecs w 3 m 0 (mem ∘ fG d (3 * m)) ∘ ⇑π)) :=
    (CombX.Prune0.RunD_prune _ _).trans <|
    (Classical.choose_spec (orp_ex hORP w m)).2.2.2.2 hm (mem ∘ fG d (3 * m))
    (fun a ha ha' => by
      simp only [Function.comp_apply, fG, if_neg (show ¬ a < 3 * m by omega)]
      exact hz _ (by omega) (by omega))
  rw [show (fun u => G (Circuit.run (cORP hORP w m) u (mem ∘ fG d (3 * m)))) =
    G ∘ (fun u => Circuit.run (cORP hORP w m) u (mem ∘ fG d (3 * m))) from rfl, ← PMF.map_comp]
  change (PMF.map G (PMF.map (fun t => Circuit.run (cORP hORP w m) t (mem ∘ fG d (3 * m)))
    (PMF.uniformOfFintype (cORP hORP w m).Tape))) = _
  rw [hlaw, PMF.map_comp]
  congr 1
  funext π
  have hrd : readRecs w 3 m 0 (mem ∘ fG d (3 * m)) = readRecs w 3 m 0 mem := by
    funext i j
    simp only [readRecs, Function.comp_apply, fG]
    rw [if_pos (by have := i.2; have := j.2; nlinarith)]
  rw [hrd]
  funext a
  simp only [Function.comp_apply, hG, writeRecs]
  by_cases ha : a < 3 * m
  · rw [if_pos ha]
    simp only [Nat.zero_le, true_and, Nat.zero_add, ha, dite_true]
  · rw [if_neg ha]
    by_cases hb : a < 3 * m + d
    · rw [if_pos hb, dif_neg (by omega)]
    · rw [if_neg hb, dif_neg (by omega), dif_neg (by omega)]
      simp only [fG, if_neg (show ¬ a - d < 3 * m by omega)]
      congr 1; omega
end orp
end CombX.CopyORP
end
section
set_option autoImplicit false
namespace CombX.StashPh
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.CopyORP SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit readRecs)
variable {w : ℕ}
theorem cpC_run_eq (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (N : ℕ)
    (hds : ∀ i < N, ∀ j < N, dst i ≠ src j) (hinj : ∀ i < N, ∀ j < N, dst i = dst j → i = j)
    (t : (cpC (w := w) src dst h N).Tape) (V : ℕ → Word w) :
    Circuit.run (cpC src dst h N) t V = cpOut src dst N V := by
  classical
  obtain ⟨h1, h2⟩ := cpC_run src dst h N hds hinj t V
  funext a
  unfold cpOut
  split_ifs with hx
  · obtain ⟨hlt, heq⟩ := Nat.find_spec hx
    calc Circuit.run (cpC src dst h N) t V a
        = Circuit.run (cpC src dst h N) t V (dst (Nat.find hx)) := by rw [heq]
      _ = V (src (Nat.find hx)) := h1 _ hlt
  · exact h2 a (fun i hi e => hx ⟨i, hi, e⟩)
section phase
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (hw : 16 ≤ w) (hP : CtlDep P)
  (cl : CallS w) (hC : cl.C < 2 ^ w * 2 ^ w)
  (pc pc1 pc2 : ℕ) (hret : ∀ x, cl.ret x = setPc x pc2)
  (r0 : Regs w 990) (q : ℕ) (f k b c : Word w) (cn : ℕ) (hcn : cn < 2 ^ w * 2 ^ w)
  (f2 : ℕ) (mem : Mem w)
  (hPr : P (aS r0 pc q f k b c cn) = none)
  (hc : ctl0 (aS r0 pc q f k b c cn) =
    .sample 1 Nat.one_pos (fun _ => winS (aS r0 pc q f k b c cn) (fun _ => Word.zero w) pc1))
  (hD : D (aS (ext r0 (fun _ => Word.zero w : Regs w 960)) pc1 q f k b c cn) = false)
include hw hP hC hret hcn hPr hc hD
theorem cpPh (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (N : ℕ)
    (hds : ∀ i < N, ∀ j < N, dst i ≠ src j) (hinj : ∀ i < N, ∀ j < N, dst i = dst j → i = j)
    (hM : cl.M = embedR (cpC src dst h N)) (hlen : N < 2 ^ w * 2 ^ w)
    (hsd : ∀ i < N, src i < cl.Sp ∧ dst i < cl.Sp)
    (hPs : P (aS (ext r0 (fun _ => Word.zero w : Regs w 960)) pc1 q f k b c cn) = some cl)
    (hbud : cn + 2 * (2 * N) ≤ cl.C)
    (hnf : none ∉ ((gM P D Cm Sm ctl0).run O f2
      (aS (ext r0 (setIdx (fun _ => Word.zero w : Regs w 960) N)) pc2 q f k b c (cn + 2 * (2 * N)))
      (merge cl.base cl.Sp mem (cpOut src dst N (view cl.base cl.Sp mem)))).support) :
    (gM P D Cm Sm ctl0).run O (1 + ((2 * (2 * N) + 2 * N + 1) + 1 + f2)) (aS r0 pc q f k b c cn)
        mem =
      ((gM P D Cm Sm ctl0).run O f2
        (aS (ext r0 (setIdx (fun _ => Word.zero w : Regs w 960) N)) pc2 q f k b c (cn + 2 * (2 * N)))
        (merge cl.base cl.Sp mem (cpOut src dst N (view cl.base cl.Sp mem)))).map
        (Machine.appendOut (relT cl.base (circTrace (cpC (w := w) src dst h N)))) := by
  have hcost := cpC_cost (w := w) src dst h N
  have hL := cpC_length (w := w) src dst h N
  have hk : (cpC (w := w) src dst h N).MaxArity 512 := fun g hg =>
    (cpC_arity src dst h N g hg).trans (by norm_num)
  have hm : (cpC (w := w) src dst h N).MaxSample (2 ^ w) := fun g hg => by
    rw [cpC_det src dst h N g hg]; exact Nat.one_le_two_pow
  have h2k : ∀ g ∈ cpC (w := w) src dst h N, 2 * g.k + 2 < 2 ^ w := fun g hg => by
    have := cpC_arity src dst h N g hg
    have : 2 ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have hadr : ∀ g ∈ cpC (w := w) src dst h N, ∀ i, g.addr i < cl.Sp := fun g hg i => by
    obtain ⟨j, hj, e | e⟩ := cpC_addr src dst h N g hg i
    · rw [e]; exact (hsd j hj).1
    · rw [e]; exact (hsd j hj).2
  have hrun : ∀ t, (cpC (w := w) src dst h N).run t (view cl.base cl.Sp mem) =
      cpOut src dst N (view cl.base cl.Sp mem) := fun t => cpC_run_eq src dst h N hds hinj t _
  have := circPh O hP cl hC (cpC src dst h N) hM (by rw [hL]; exact hlen) hk hm h2k hadr pc pc1
    pc2 hret r0 q f k b c cn hcn f2 mem hPr hc hD hPs (by rw [hcost]; exact hbud)
    (fun t => by rw [hrun t, hcost, hL]; exact hnf)
  rw [hcost, hL] at this
  rw [this]
  simp_rw [hrun]
  exact PMF.bind_const _ _
theorem orpPh (hORP : ORPStmt) (m d : ℕ) (hmw : m < 2 ^ w)
    (hM : cl.M = embedR (orpG hORP w m d))
    (hlen : (orpG hORP w m d).length < 2 ^ w * 2 ^ w)
    (hSp : 3 * m + d + bsz m ≤ cl.Sp)
    (hz : ∀ a, 3 * m + d ≤ a → a < 3 * m + d + bsz m → mem (cl.base + a) = Word.zero w)
    (hPs : P (aS (ext r0 (fun _ => Word.zero w : Regs w 960)) pc1 q f k b c cn) = some cl)
    (hbud : cn + 2 * (orpG hORP w m d).cost ≤ cl.C)
    (hnf : ∀ π : Equiv.Perm (Fin m), none ∉ ((gM P D Cm Sm ctl0).run O f2
      (aS (ext r0 (setIdx (fun _ => Word.zero w : Regs w 960) (orpG hORP w m d).length)) pc2 q f k b c
        (cn + 2 * (orpG hORP w m d).cost))
      (merge cl.base cl.Sp mem (writeRecs (view cl.base cl.Sp mem) 0
        (readRecs w 3 m 0 (view cl.base cl.Sp mem) ∘ ⇑π)))).support) :
    (gM P D Cm Sm ctl0).run O
        (1 + ((2 * (orpG hORP w m d).cost + 2 * (orpG hORP w m d).length + 1) + 1 + f2))
        (aS r0 pc q f k b c cn) mem =
      (PMF.uniformOfFintype (Equiv.Perm (Fin m))).bind fun π =>
        ((gM P D Cm Sm ctl0).run O f2
          (aS (ext r0 (setIdx (fun _ => Word.zero w : Regs w 960) (orpG hORP w m d).length)) pc2 q f k
            b c (cn + 2 * (orpG hORP w m d).cost))
          (merge cl.base cl.Sp mem (writeRecs (view cl.base cl.Sp mem) 0
            (readRecs w 3 m 0 (view cl.base cl.Sp mem) ∘ ⇑π)))).map
          (Machine.appendOut (relT cl.base (circTrace (orpG hORP w m d)))) := by
  have hk : (orpG hORP w m d).MaxArity 512 := fun g hg =>
    (orpG_arity hORP m d g hg).trans (by norm_num)
  have h2k : ∀ g ∈ orpG hORP w m d, 2 * g.k + 2 < 2 ^ w := fun g hg => by
    have := orpG_arity hORP m d g hg
    have : 2 ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have hadr : ∀ g ∈ orpG hORP w m d, ∀ i, g.addr i < cl.Sp := fun g hg i => by
    have := (orpG_addr hORP m d g hg i).1; omega
  have hzv : ∀ a, 3 * m + d ≤ a → a < 3 * m + d + bsz m →
      view cl.base cl.Sp mem a = Word.zero w := by
    intro a h1 h2; unfold view; rw [if_pos (by omega)]; exact hz a h1 h2
  have hlaw := orpG_law hORP m d hmw (view cl.base cl.Sp mem) hzv
  have := circPh O hP cl hC (orpG hORP w m d) hM hlen hk (orpG_sample hORP m d) h2k hadr pc pc1
    pc2 hret r0 q f k b c cn hcn f2 mem hPr hc hD hPs hbud (fun t => by
      have ht : (orpG hORP w m d).run t (view cl.base cl.Sp mem) ∈
          ((PMF.uniformOfFintype (Equiv.Perm (Fin m))).map (fun π : Equiv.Perm (Fin m) =>
            writeRecs (view cl.base cl.Sp mem) 0
              (readRecs w 3 m 0 (view cl.base cl.Sp mem) ∘ ⇑π))).support := by
        rw [← hlaw, PMF.support_map]
        exact ⟨t, PMF.mem_support_uniformOfFintype t, rfl⟩
      rw [PMF.support_map] at ht
      obtain ⟨π, -, hπ⟩ := ht
      rw [← hπ]; exact hnf π)
  rw [this]
  have e := congrArg (fun p => p.bind fun y => ((gM P D Cm Sm ctl0).run O f2
      (aS (ext r0 (setIdx (fun _ => Word.zero w : Regs w 960) (orpG hORP w m d).length)) pc2 q f k
        b c (cn + 2 * (orpG hORP w m d).cost))
      (merge cl.base cl.Sp mem y)).map
      (Machine.appendOut (relT cl.base (circTrace (orpG hORP w m d))))) hlaw
  simp only [PMF.bind_map] at e
  exact e
end phase
end CombX.StashPh
end
section
set_option autoImplicit false
namespace CombX.BuildG
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit readRecs)
variable {w : ℕ}
theorem sA_eq (r : Regs w 990) (pc cn : ℕ) :
    sA r pc cn = aS r pc 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn := rfl
theorem map_appendOut_some (t : Trace) (μ : PMF (R3 w)) :
    (μ.map some).map (Machine.appendOut t) = (μ.map (addT t)).map some := by
  rw [PMF.map_comp, PMF.map_comp]; rfl
theorem bind_map_some {α : Type*} (ν : PMF α) (Λ : α → PMF (R3 w)) (t : α → Trace) :
    (ν.bind fun x => ((Λ x).map some).map (Machine.appendOut (t x))) =
      (ν.bind fun x => (Λ x).map (addT (t x))).map some := by
  rw [PMF.map_bind]; congr 1; funext x; exact map_appendOut_some _ _
theorem none_nmem_map_some (μ : PMF (R3 w)) : none ∉ (μ.map some).support := by
  rw [PMF.support_map]; rintro ⟨x, -, hx⟩; cases hx
def Zr (g : BG w) (mem : Mem w) : Prop :=
  ∀ a, g.zA ≤ a → a < g.zA + bsz g.m → mem a = Word.zero w
section tails
variable {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (g : BG w) (hc : BCtl g P ctl0 Cm Sm)
  (hg : BGOK g)
theorem pcv_sA (hw : 16 ≤ w) (r : Regs w 990) (pc cn : ℕ) (hpc : pc < 65536) :
    pcv (sA r pc cn) = pc :=
  aS_pcv hw _ _ _ _ _ _ _ _ hpc
theorem dn_of_pcv (s : Regs w 990) (h : pcv s ≠ 0) : dn s = false := by
  simp [dn, h]
include hc in
theorem t240 (r : Regs w 990) (cn : ℕ) (mem : Mem w) :
    (gM P dn Cm Sm ctl0).run O 2 (sA r 240 cn) mem = (Λ240 r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 240 cn (by norm_num)
  have hsel : selG g (sA r 240 cn) = none := by simp [selG, hpc]
  have hPx : P (sA r 240 cn) = none := by rw [hc.sel _ (by omega) (by omega), hsel]
  have hcx : ctl0 (sA r 240 cn) = .sample 1 Nat.one_pos (fun _ => fin (sA r 240 cn)) := by
    rw [hc.ctl _ (by omega) (by omega) hsel]; simp [ctlG, hpc]
  have hst : (gM P dn Cm Sm ctl0).step (sA r 240 cn) =
      .sample 1 Nat.one_pos (fun _ => finS r cn) := by
    rw [gstep _ hPx, hcx]; simp [guardOp, fixS, dn_fin hw, finS]
  rw [show 2 = 1 + 1 from rfl, run_succ_skip _ _ _ _ _ hst]
  have hz : dn (finS r cn) = true := by rw [finS, dn_setCnt, dn_fin hw]
  rw [run_succ_halt _ _ _ _ _ (by rw [gstep _ (hc.halt _ hz).1, (hc.halt _ hz).2]; rfl)]
  simp [Λ240, PMF.pure_map]
include hc hg in
theorem t230 (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hz : Zr g mem)
    (hb : cn + 2 * g.o2.cost ≤ g.C) :
    (gM P dn Cm Sm ctl0).run O (F230 g) (sA r 230 cn) mem = (Λ230 g r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 230 cn (by norm_num)
  have hsel : selG g (sA r 230 cn) = none := by simp [selG, hpc]
  have hpc1 := aS_pcv hw (ext r (fun _ => Word.zero w : Regs w 960)) 231 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  have e := orpPh (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O) (hw := hw) (hP := hc.hP) (cl := g.cO2) (hC := hg.hC) (pc := 230)
    (pc1 := 231) (pc2 := 240) (hret := fun _ => rfl) (r0 := r) (q := 0) (f := Word.zero w)
    (k := Word.zero w) (b := Word.zero w) (c := Word.zero w) (cn := cn) (hcn := by have := hg.hC; omega)
    (f2 := 2) (mem := mem)
    (hPr := by rw [hc.sel _ (by rw [← sA_eq, hpc]; omega) (by rw [← sA_eq, hpc]; omega)]; exact hsel)
    (hc := by
      rw [← sA_eq, hc.ctl _ (by rw [hpc]; omega) (by rw [hpc]; omega) hsel]
      simp [ctlG, hpc, entO])
    (hD := dn_of_pcv _ (by rw [hpc1]; norm_num))
    (hORP := g.hORP) (m := g.m) (d := 0) (hmw := hg.hmw) (hM := rfl) (hlen := hg.hl2)
    (hSp := by simp [BG.cO2])
    (hz := by
      intro a h1 h2; simp only [BG.cO2] at h1 h2 ⊢
      exact hz _ (by simp [BG.zA]; omega) (by simp [BG.zA]; omega))
    (hPs := by rw [hc.sel _ (by omega) (by omega)]; simp [selG, hpc1])
    (hbud := hb)
    (hnf := fun π => by
      rw [← sA_eq]; rw [t240 O g hc]; exact none_nmem_map_some _)
  have ho : orpG g.hORP w g.m 0 = g.o2 := rfl
  simp only [← sA_eq, ho, BG.cO2] at e
  rw [F230, e]
  simp only [t240 O g hc]
  rw [bind_map_some]; rfl
theorem writeRecs_hi {s n : ℕ} (V : ℕ → Word w) (y : Fin n → OblivCircuit.Rec w s) (a : ℕ)
    (ha : s * n ≤ a) : writeRecs V 0 y a = V a := by
  unfold writeRecs; rw [dif_neg (by omega)]
theorem mO_frame (b Sp m : ℕ) (mem : Mem w) (π : Equiv.Perm (Fin m)) (a : ℕ)
    (ha : a < b ∨ b + 3 * m ≤ a) : mO b Sp m mem π a = mem a := by
  unfold mO merge
  split_ifs with h
  · rw [writeRecs_hi _ _ _ (by omega)]; simp only [view]; rw [if_pos (by omega)]; congr 1; omega
  · rfl
include hc hg in
theorem t220 (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hz : Zr g mem)
    (hb : cn + 2 * g.o1.cost + 2 * g.o2.cost ≤ g.C) :
    (gM P dn Cm Sm ctl0).run O (F220 g) (sA r 220 cn) mem = (Λ220 g r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 220 cn (by norm_num)
  have hsel : selG g (sA r 220 cn) = none := by simp [selG, hpc]
  have hpc1 := aS_pcv hw (ext r (fun _ => Word.zero w : Regs w 960)) 221 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  have hz' : ∀ π : Equiv.Perm (Fin g.m), Zr g (mO (3 * g.q.n) (6 * g.m + bsz g.m) g.m mem π) := by
    intro π a h1 h2
    rw [mO_frame _ _ _ _ _ _ (Or.inr (by simp [BG.zA] at h1; omega))]; exact hz a h1 h2
  have e := orpPh (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O) (hw := hw) (hP := hc.hP) (cl := g.cO1) (hC := hg.hC) (pc := 220)
    (pc1 := 221) (pc2 := 230) (hret := fun _ => rfl) (r0 := r) (q := 0) (f := Word.zero w)
    (k := Word.zero w) (b := Word.zero w) (c := Word.zero w) (cn := cn) (hcn := by have := hg.hC; omega)
    (f2 := F230 g) (mem := mem)
    (hPr := by rw [hc.sel _ (by rw [← sA_eq, hpc]; omega) (by rw [← sA_eq, hpc]; omega)]; exact hsel)
    (hc := by
      rw [← sA_eq, hc.ctl _ (by rw [hpc]; omega) (by rw [hpc]; omega) hsel]
      simp [ctlG, hpc, entO])
    (hD := dn_of_pcv _ (by rw [hpc1]; norm_num))
    (hORP := g.hORP) (m := g.m) (d := 3 * g.m) (hmw := hg.hmw) (hM := rfl) (hlen := hg.hl1)
    (hSp := by simp [BG.cO1]; omega)
    (hz := by
      intro a h1 h2; simp only [BG.cO1] at h1 h2 ⊢
      exact hz _ (by simp [BG.zA]; omega) (by simp [BG.zA]; omega))
    (hPs := by rw [hc.sel _ (by omega) (by omega)]; simp [selG, hpc1])
    (hbud := by show cn + 2 * g.o1.cost ≤ g.C; omega)
    (hnf := fun π => by
      show none ∉ ((gM P dn Cm Sm ctl0).run O (F230 g)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.o1.length)) 230 (cn + 2 * g.o1.cost))
        (mO (3 * g.q.n) (6 * g.m + bsz g.m) g.m mem π)).support
      rw [t230 O g hc hg _ _ _ (hz' π) (by omega)]; exact none_nmem_map_some _)
  have ho : orpG g.hORP w g.m (3 * g.m) = g.o1 := rfl
  simp only [← sA_eq, ho, BG.cO1] at e
  rw [F220, e]
  have : ∀ π : Equiv.Perm (Fin g.m),
      (gM P dn Cm Sm ctl0).run O (F230 g)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.o1.length)) 230 (cn + 2 * g.o1.cost))
        (mO (3 * g.q.n) (6 * g.m + bsz g.m) g.m mem π) =
      (Λ230 g (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.o1.length)) (cn + 2 * g.o1.cost)
        (mO (3 * g.q.n) (6 * g.m + bsz g.m) g.m mem π)).map some :=
    fun π => t230 O g hc hg _ _ _ (hz' π) (by omega)
  simp only [mO] at this
  simp only [this]
  rw [bind_map_some]; rfl
theorem merge_lo (b Sp : ℕ) (mem mi : Mem w) (a : ℕ) (ha : a < b) : merge b Sp mem mi a = mem a := by
  unfold merge; rw [if_neg (by omega)]
theorem cpOut_other (src dst : ℕ → ℕ) (N : ℕ) (V : ℕ → Word w) (a : ℕ)
    (ha : ∀ i < N, dst i ≠ a) : cpOut src dst N V a = V a := by
  unfold cpOut; rw [dif_neg]; rintro ⟨i, hi, he⟩; exact ha i hi he
theorem mCp_frame (src dst : ℕ → ℕ) (N b Sp : ℕ) (mem : Mem w) (a : ℕ)
    (ha : ∀ i < N, b + dst i ≠ a) : mCp src dst N b Sp mem a = mem a := by
  unfold mCp merge
  split_ifs with h
  · rw [cpOut_other _ _ _ _ _ (fun i hi he => ha i hi (by omega))]
    simp only [view]; rw [if_pos (by omega)]; congr 1; omega
  · rfl
include hg in
theorem zr_binA : g.zA + bsz g.m ≤ g.q.binA := by
  have := hg.hW0; simp only [RL.binA]; omega
theorem binA_ovA (g : BG w) : g.q.binA ≤ g.q.ovA := by simp only [RL.ovA, RL.scr]; omega
theorem ovA_bC (g : BG w) : g.q.ovA ≤ g.bC := by simp only [BG.bC]; omega
theorem zr_merge (g : BG w) (b Sp : ℕ) (hb : g.zA + bsz g.m ≤ b) (mem mi : Mem w) (hz : Zr g mem) :
    Zr g (merge b Sp mem mi) := by
  intro a h1 h2; rw [merge_lo _ _ _ _ _ (by omega)]; exact hz a h1 h2
theorem memF_frame (q : BLP w) (a : ℕ) (ha : a < q.bA) :
    ∀ (h : List (Res w)) (k : ℕ) (mem : Mem w), memF q k mem h a = mem a := by
  intro h
  induction h with
  | nil => intro k mem; rfl
  | cons x h ih =>
    intro k mem
    simp only [memF]; rw [ih]; exact merge_lo _ _ _ _ _ (by nlinarith [Nat.zero_le (q.st * k)])
include hc hg in
theorem t200 (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hz : Zr g mem) (hb : cn + K200 g ≤ g.C) :
    (gM P dn Cm Sm ctl0).run O (F200 g) (sA r 200 cn) mem = (Λ200 g r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 200 cn (by norm_num)
  have hsel : selG g (sA r 200 cn) = none := by simp [selG, hpc]
  have hpc1 := aS_pcv hw (ext r (fun _ => Word.zero w : Regs w 960)) 201 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  have hz' : Zr g (mCp g.srcE g.dstE g.NE (3 * g.q.n) g.SpE mem) := by
    intro a h1 h2
    rw [mCp_frame _ _ _ _ _ _ _ (fun i hi => by have := hg.hEz i hi; simp [BG.zA] at h1; omega)]
    exact hz a h1 h2
  unfold K200 at hb
  have ht := t220 O g hc hg (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.NE))
    (cn + 2 * (2 * g.NE)) _ hz' (by omega)
  have e := cpPh (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O) (hw := hw)
    (hP := hc.hP) (cl := g.cE) (hC := hg.hC) (pc := 200) (pc1 := 201) (pc2 := 220)
    (hret := fun _ => rfl) (r0 := r) (q := 0) (f := Word.zero w) (k := Word.zero w)
    (b := Word.zero w) (c := Word.zero w) (cn := cn) (hcn := by have := hg.hC; omega)
    (f2 := F220 g) (mem := mem)
    (hPr := by rw [hc.sel _ (by rw [← sA_eq, hpc]; omega) (by rw [← sA_eq, hpc]; omega)]; exact hsel)
    (hc := by
      rw [← sA_eq, hc.ctl _ (by rw [hpc]; omega) (by rw [hpc]; omega) hsel]
      simp [ctlG, hpc, entO])
    (hD := dn_of_pcv _ (by rw [hpc1]; norm_num))
    (src := g.srcE) (dst := g.dstE) (h := g.hE) (N := g.NE) (hds := hg.hdsE) (hinj := hg.hinjE)
    (hM := rfl) (hlen := hg.hNE) (hsd := hg.hsdE)
    (hPs := by rw [hc.sel _ (by omega) (by omega)]; simp [selG, hpc1])
    (hbud := by show cn + 2 * (2 * g.NE) ≤ g.C; omega)
    (hnf := by
      show none ∉ ((gM P dn Cm Sm ctl0).run O (F220 g)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.NE)) 220 (cn + 2 * (2 * g.NE)))
        (mCp g.srcE g.dstE g.NE (3 * g.q.n) g.SpE mem)).support
      rw [ht]; exact none_nmem_map_some _)
  rw [show aS r 200 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 200 cn
    from rfl] at e
  rw [F200, e]
  show ((gM P dn Cm Sm ctl0).run O (F220 g)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.NE)) 220 (cn + 2 * (2 * g.NE)))
        (mCp g.srcE g.dstE g.NE (3 * g.q.n) g.SpE mem)).map
      (Machine.appendOut (relT (3 * g.q.n) (circTrace (cpC (w := w) g.srcE g.dstE g.hE g.NE)))) = _
  rw [ht, map_appendOut_some]; rfl
include hc hg in
theorem t190 (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hz : Zr g mem) (hG : G190 O g cn mem) :
    (gM P dn Cm Sm ctl0).run O (F190 g) (sA r 190 cn) mem = (Λ190 O g r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 190 cn (by norm_num)
  have hsel : selG g (sA r 190 cn) = none := by simp [selG, hpc]
  have hpc1 := aS_pcv hw (ext r Wb) 191 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  have hzb := zr_binA g hg
  have hz' : ∀ mi : Mem w, Zr g (merge g.bC g.SpC mem mi) := fun mi =>
    zr_merge g _ _ (by have := binA_ovA g; have := ovA_bC g; omega) _ _ hz
  have ht : ∀ x : Res w, some x ∈ (runC O g mem).support →
      (gM P dn Cm Sm ctl0).run O (F200 g) (sA (ext r x.1) 200 (cn + x.2.2.length))
        (merge g.bC g.SpC mem x.2.1) =
      (Λ200 g (ext r x.1) (cn + x.2.2.length) (merge g.bC g.SpC mem x.2.1)).map some :=
    fun x hx => t200 O g hc hg _ _ _ (hz' _) (by have := (hG.2 x hx).2; omega)
  have e := buildPh (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O)
    (hP := hc.hP) (cl := g.cC) (hC := hg.hC) (pc := 190) (pc1 := 191) (pc2 := 200)
    (hret := fun _ => rfl) (W := Wb) (r0 := r) (q := 0) (f := Word.zero w) (k := Word.zero w)
    (b := Word.zero w) (c := Word.zero w) (cn := cn) (hcn := by
      have := hg.hC; have h1 := hG.1
      obtain ⟨o, ho⟩ := (runC O g mem).support_nonempty
      cases o with
      | none => exact absurd ho h1
      | some x => have := (hG.2 x ho).2; omega)
    (fu := g.fuC) (f2 := F200 g) (mem := mem)
    (hPr := by rw [hc.sel _ (by rw [← sA_eq, hpc]; omega) (by rw [← sA_eq, hpc]; omega)]; exact hsel)
    (hc := by
      rw [← sA_eq, hc.ctl _ (by rw [hpc]; omega) (by rw [hpc]; omega) hsel]
      simp [ctlG, hpc, entO])
    (hD := dn_of_pcv _ (by rw [hpc1]; norm_num))
    (hPs := by rw [hc.sel _ (by omega) (by omega)]; simp [selG, hpc1])
    (hin := hG.1)
    (hg := fun x hx => ⟨(hG.2 x hx).1, by show cn + x.2.2.length ≤ g.C; have := (hG.2 x hx).2; omega,
      by
        show none ∉ ((gM P dn Cm Sm ctl0).run O (F200 g) (sA (ext r x.1) 200 (cn + x.2.2.length))
          (merge g.bC g.SpC mem x.2.1)).support
        rw [ht x hx]; exact none_nmem_map_some _⟩)
  rw [show aS r 190 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 190 cn
    from rfl] at e
  rw [F190, e]
  show ((nfLaw dRes (runC O g mem)).bind fun x =>
      ((gM P dn Cm Sm ctl0).run O (F200 g) (sA (ext r x.1) 200 (cn + x.2.2.length))
        (merge g.bC g.SpC mem x.2.1)).map (Machine.appendOut (relT g.bC x.2.2))) = _
  rw [CombX.Samp.bcs _ _ (fun x => ((Λ200 g (ext r x.1) (cn + x.2.2.length) (merge g.bC g.SpC mem x.2.1)).map
      some).map (Machine.appendOut (relT g.bC x.2.2)))
    (fun x hx => by rw [ht x (mem_nfLaw dRes _ hG.1 x hx)])]
  rw [bind_map_some]; rfl
include hc hg in
theorem t180 (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hz : Zr g mem) (hG : G180 O g cn mem) :
    (gM P dn Cm Sm ctl0).run O (F180 g) (sA r 180 cn) mem = (Λ180 O g r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 180 cn (by norm_num)
  have hsel : selG g (sA r 180 cn) = none := by simp [selG, hpc]
  have hpc1 := aS_pcv hw (ext r (fun _ => Word.zero w : Regs w 960)) 181 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  have hzb := zr_binA g hg
  have hz' : Zr g (mCp g.srcI g.dstI g.NI g.q.binA g.SpI mem) := by
    intro a h1 h2
    rw [mCp_frame _ _ _ _ _ _ _ (fun i hi => by omega)]
    exact hz a h1 h2
  have ht := t190 O g hc hg (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.NI))
    (cn + 2 * (2 * g.NI)) _ hz' hG.2
  have e := cpPh (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O) (hw := hw)
    (hP := hc.hP) (cl := g.cI) (hC := hg.hC) (pc := 180) (pc1 := 181) (pc2 := 190)
    (hret := fun _ => rfl) (r0 := r) (q := 0) (f := Word.zero w) (k := Word.zero w)
    (b := Word.zero w) (c := Word.zero w) (cn := cn) (hcn := by have := hg.hC; have := hG.1; omega)
    (f2 := F190 g) (mem := mem)
    (hPr := by rw [hc.sel _ (by rw [← sA_eq, hpc]; omega) (by rw [← sA_eq, hpc]; omega)]; exact hsel)
    (hc := by
      rw [← sA_eq, hc.ctl _ (by rw [hpc]; omega) (by rw [hpc]; omega) hsel]
      simp [ctlG, hpc, entO])
    (hD := dn_of_pcv _ (by rw [hpc1]; norm_num))
    (src := g.srcI) (dst := g.dstI) (h := g.hI) (N := g.NI) (hds := hg.hdsI) (hinj := hg.hinjI)
    (hM := rfl) (hlen := hg.hNI) (hsd := hg.hsdI)
    (hPs := by rw [hc.sel _ (by omega) (by omega)]; simp [selG, hpc1])
    (hbud := hG.1)
    (hnf := by
      show none ∉ ((gM P dn Cm Sm ctl0).run O (F190 g)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.NI)) 190 (cn + 2 * (2 * g.NI)))
        (mCp g.srcI g.dstI g.NI g.q.binA g.SpI mem)).support
      rw [ht]; exact none_nmem_map_some _)
  rw [show aS r 180 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 180 cn
    from rfl] at e
  rw [F180, e]
  show ((gM P dn Cm Sm ctl0).run O (F190 g)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.NI)) 190 (cn + 2 * (2 * g.NI)))
        (mCp g.srcI g.dstI g.NI g.q.binA g.SpI mem)).map
      (Machine.appendOut (relT g.q.binA (circTrace (cpC (w := w) g.srcI g.dstI g.hI g.NI)))) = _
  rw [ht, map_appendOut_some]; rfl
noncomputable def runP (O : Oracle w) (g : BG w) (mem : Mem w) : PMF (Option (Res w)) :=
  g.MP.run O g.fuP Wb (view g.q.ovA g.SpP mem)
noncomputable def lawRD (g : BG w) :
    PMF (List (Circuit.Tape (ccRD w g.qRD.μ)) × Trace) :=
  loopLaw (fun _ => PMF.uniformOfFintype (Circuit.Tape (ccRD w g.qRD.μ)))
    (fun h _ => relT (g.qRD.binA + g.qRD.st * h.length) (circTrace (ccRD w g.qRD.μ))) g.qRD.B []
def βR (O : Oracle w) (g : BG w) (mem0 : Mem w) : ℕ → ℕ := βf g.q.qA O mem0
def m1 (O : Oracle w) (g : BG w) (mem0 : Mem w) (t : List ℕ) : Mem w :=
  CombX.RouteB.mB g.q.qB (mR g.q (βR O g mem0) mem0 t) g.q.n
theorem mA_hi (q : RL) (β : ℕ → ℕ) (mem0 : Mem w) (a : ℕ) (ha : q.top ≤ a) :
    mA q.qA β mem0 q.n a = mem0 a := by
  unfold mA
  simp only [RL.top, RL.ovA, RL.scr, RL.binA] at ha
  rw [if_neg (by simp only [RL.qA, RL.βA]; omega), if_neg (by simp only [RL.qA, RL.rkA]; omega),
    if_neg (by simp only [RL.qA, RL.cntA]; omega)]
theorem bAd_lt (q : CombX.RouteB.RB) (b r i : ℕ) (hb : b < q.B) (hi : i < 3) (hst : 3 * q.μ ≤ q.st)
    (hscr : q.scr = q.binA + q.st * q.B) : CombX.RouteB.bAd q b r + i < q.scr + 3 := by
  unfold CombX.RouteB.bAd
  split_ifs with hr
  · have h1 : q.st * b + q.st ≤ q.st * q.B := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb
    omega
  · omega
include hc in
theorem t0 (s0 : Regs w 990) (hs0 : pcv s0 = 0) (hd : dn s0 = false)
    (hcmd : s0 0 = Word.zero w) (F : ℕ) (mem0 : Mem w) :
    (gM P dn Cm Sm ctl0).run O (1 + F) s0 mem0 =
      (gM P dn Cm Sm ctl0).run O F (sA s0 100 (cnt s0)) mem0 := by
  have hw := hc.hw
  have he := hc.entry s0 hs0 hd hcmd
  have hst : (gM P dn Cm Sm ctl0).step s0 = .sample 1 Nat.one_pos (fun _ => sA s0 100 (cnt s0)) := by
    rw [gstep _ he.1, he.2]
    have hd' : dn (setT s0 100 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w)) = false :=
      dn_of_pcv _ (by
        have := aS_pcv hw s0 100 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) 0
          (by norm_num)
        rw [aS, pcv_setCnt] at this; rw [this]; norm_num)
    simp only [guardOp, fixS, hd', sA, aS]; rfl
  rw [add_comm, run_succ_skip _ _ _ _ _ hst]
theorem selG_none (s : Regs w 990) (h : pcv s < 141) : selG g s = none := by
  unfold selG; split_ifs <;> first | rfl | omega
include hc hg in
theorem build_run (s0 : Regs w 990) (hs0 : pcv s0 = 0) (hd : dn s0 = false)
    (hcmd : s0 0 = Word.zero w) (hcnt : cnt s0 = 0) (mem0 : Mem w)
    (hz0 : ∀ a, 3 * g.q.n ≤ a → mem0 a = Word.zero w) (F : ℕ) :
    (gM P dn Cm Sm ctl0).run O
        (1 + ((g.q.n * 7 + 1) + (1 + (g.q.B * 2 + (1 + ((g.q.n * 12 + 1) + F)))))) s0 mem0 =
      (CombX.Mult.seqL g.q.B g.q.nK).bind fun t =>
        ((gM P dn Cm Sm ctl0).run O F (sA s0 140 (c1 g)) (m1 O g mem0 t)).map
          (Machine.appendOut (trAll g.q (βR O g mem0))) := by
  have hw := hc.hw
  rw [t0 O g hc s0 hs0 hd hcmd, hcnt]
  have hW := hg.hW0
  have e := routeRun (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O) (q := g.q)
    (hw := hw) (hD := fun s h => dn_of_pcv s h)
    (hphA := fun s h1 h2 => by
      have hsel := selG_none g s (by omega)
      refine ⟨by rw [hc.sel s (by omega) (by omega), hsel], ?_⟩
      rw [hc.ctl s (by omega) (by omega) hsel]; unfold ctlG; rw [if_pos ⟨h1, h2⟩])
    (hphS := fun s h1 h2 => by
      have hsel := selG_none g s (by omega)
      refine ⟨by rw [hc.sel s (by omega) (by omega), hsel], ?_⟩
      rw [hc.ctl s (by omega) (by omega) hsel]; unfold ctlG
      rw [if_neg (by omega), if_pos ⟨h1, h2⟩])
    (hphB := fun s h1 h2 => by
      have hsel := selG_none g s (by omega)
      refine ⟨by rw [hc.sel s (by omega) (by omega), hsel], ?_⟩
      rw [hc.ctl s (by omega) (by omega) hsel]; unfold ctlG
      rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩])
    (hnw := hg.hnw) (hBw := hg.hBw) (hnK := hg.hnK)
    (hW0 := by simp only [BG.zA] at hW; omega) (hst := hg.hst) (hSm := hc.hSm) (r0 := s0) (c0 := 0)
    (hcw := by have := hg.hrw; omega)
    (hCm := fun s h1 h2 => by have := hc.hCm s h1 h2; omega)
    (mem0 := mem0)
    (h0 := fun a h1 _ => hz0 a (by simp only [RL.cntA] at h1; simp only [BG.zA] at hW; omega))
    (F := F)
  exact e
end tails
end CombX.BuildG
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
theorem pile_view (hw : 1 ≤ w) (n N : ℕ) (hn : n < 2 ^ w) (hNn : N ≤ n) (V : Mem w)
    (hV : ∀ a, 3 * n ≤ a → V a = Word.zero w) (e : Fin n → Elem w)
    (he : readRecs w 3 n 0 V = fun i => encElem (e i))
    (hN : (Finset.univ.filter fun i => (e i).isSome = true).card ≤ N) :
    writeRecs V 0 (readRecs w 3 n 0 V ∘ σTC w n (mks (readRecs w 3 n 0 V))) =
      loadArr (fun q : Fin N => decElem ((readRecs w 3 n 0 V ∘ σTC w n (mks (readRecs w 3 n 0 V)))
        ⟨q.val, by omega⟩)) := by
  set x := readRecs w 3 n 0 V with hx
  set y := x ∘ σTC w n (mks x) with hy
  have htc := (tc_out n hn x (Classical.arbitrary _)).2
  have hmk : ∀ i, mkC (OptCompact.header (by norm_num) (x i)) = (e i).isSome := by
    intro i; rw [he]; exact mkC_enc hw (e i)
  have hcnt : (Finset.univ.filter fun i =>
      mkC (OptCompact.header (by norm_num) (x i)) = true).card ≤ N := by
    simp only [hmk]; exact hN
  have htail := tc_tail _ x y htc N hcnt
  have hyenc : ∀ i, y i = encElem (e (σTC w n (mks x) i)) := by
    intro i; rw [hy, he]; rfl
  have hyz : ∀ i : Fin n, N ≤ i.val → y i = encElem none := by
    intro i hi
    have h1 := htail i hi
    rw [hyenc i] at h1 ⊢
    rw [mkC_enc hw] at h1
    rcases h2 : e (σTC w n (mks x) i) with _ | ⟨k, v⟩
    · rfl
    · rw [h2] at h1; simp at h1
  funext a
  by_cases ha : a < 3 * n
  · obtain ⟨i, j, rfl⟩ := region_cases (s := 3) (n := n) 0 a ⟨Nat.zero_le _, by omega⟩
    rw [writeRecs_apply_in]
    unfold loadArr
    by_cases hi : i.val < N
    · rw [dif_pos (by omega)]
      have e1 : (0 + 3 * i.val + j.val) / 3 = i.val := by omega
      have e2 : (0 + 3 * i.val + j.val) % 3 = j.val := by omega
      have key : ∀ (q : Fin N) (r : Fin 3), q.val = i.val → r.val = j.val →
          encElem (decElem (y ⟨q.val, by omega⟩)) r = y i j := by
        intro q r hq hr
        have hq' : (⟨q.val, by omega⟩ : Fin n) = i := Fin.ext hq
        rw [hq', hyenc i, decElem_encElem hw, show r = j from Fin.ext hr]
      exact (key _ _ e1 e2).symm
    · rw [dif_neg (by omega), hyz i (by omega)]
      rfl
  · rw [writeRecs_apply_out _ _ _ _ (Or.inr (by omega)), hV a (by omega)]
    unfold loadArr
    rw [dif_neg (by omega)]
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
theorem readRecs_view (b Sp N : ℕ) (mem : Mem w) (h : 3 * N ≤ Sp) :
    readRecs w 3 N 0 (view b Sp mem) = readRecs w 3 N b mem := by
  funext i j
  have := i.2; have := j.2
  simp only [readRecs, view]
  rw [if_pos (by omega)]; congr 1; omega
theorem setRegs_self (q : RDP) (m : Mem w) (R : ℕ → Mem w) :
    ∀ k, (∀ j < k, R j = view (bb q j) q.st m) → setRegs q m k R = m
  | 0, _ => rfl
  | k + 1, h => by
    show merge (bb q k) q.st (setRegs q m k R) (R k) = m
    rw [setRegs_self q m R k (fun j hj => h j (by omega)), h k (by omega), merge_view]
theorem withBins_self (q : RDP) (m : Mem w) (y : ℕ → Fin q.μ → Rec w 3) (hst : 3 * q.μ ≤ q.st)
    (hy : ∀ j < q.B, readRecs w 3 q.μ (bb q j) m = y j) : withBins q m y = m := by
  unfold withBins
  refine setRegs_self q m _ q.B fun j hj => ?_
  unfold regOf
  rw [← hy j hj, ← readRecs_view _ _ _ _ hst, writeRecs_readRecs]
theorem stride_ne (st b j x a : ℕ) (hx : x < st) (ha : a < st) (hxa : b = j → x ≠ a) :
    st * b + x ≠ st * j + a := by
  rcases lt_trichotomy b j with h | h | h
  · have := Nat.mul_le_mul_left st (Nat.succ_le_of_lt h); rw [Nat.mul_succ] at this; omega
  · subst h; have := hxa rfl; omega
  · have := Nat.mul_le_mul_left st (Nat.succ_le_of_lt h); rw [Nat.mul_succ] at this; omega
theorem bin_lt (q : RL) (j a : ℕ) (hj : j < q.B) (ha : a < q.st) :
    q.binA + q.st * j + a < q.scr := by
  unfold RL.scr
  have : q.st * (j + 1) ≤ q.st * q.B := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_add, Nat.mul_one] at this; omega
theorem mT_lo (g : BG w) (mem : Mem w) (a : ℕ) (ha : a < g.q.ovA) : mT g mem a = mem a := by
  unfold mT; exact merge_lo _ _ _ _ _ ha
theorem hW3 (g : BG w) (hg : BGOK g) : 3 * g.q.n ≤ g.q.W0 := by
  have := hg.hW0; simp only [BG.zA] at this; omega
theorem m1_bscr (β : ℕ → ℕ) (g : BG w) (mem0 : Mem w) (t : List ℕ)
    (ht : t.length = g.q.B) (j a : ℕ) (hj : j < g.q.B) (ha1 : 3 * g.q.μ ≤ a) (ha2 : a < g.q.st) :
    mRt g.q β mem0 t (g.q.binA + g.q.st * j + a) = mem0 (g.q.binA + g.q.st * j + a) := by
  have hlt := bin_lt g.q j a hj ha2
  unfold mRt
  rw [CombX.RouteC.mB_stable _ _ _ 0 g.q.n (Nat.zero_le _) (fun p' _ _ i hi => ?_)]
  · show mR g.q β mem0 t _ = _
    exact mR_hi g.q _ mem0 t ht _ (by omega)
  · refine ⟨by simp only [RL.qB, RL.ovA]; omega, ?_⟩
    generalize CombX.RouteB.bv g.q.qB (mR g.q β mem0 t) p' = b
    generalize CombX.RouteB.rv g.q.qB (mR g.q β mem0 t) p' = r
    show _ ≠ (if r < g.q.μ then g.q.binA + g.q.st * b + 3 * r else g.q.scr) + i
    split_ifs with hr
    · intro e
      have := stride_ne g.q.st b j (3 * r + i) a (by omega) ha2 (fun _ => by omega)
      omega
    · omega
theorem mRt_hi (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (mem0 : Mem w)
    (t : List ℕ) (ht : t.length = g.q.B) (a : ℕ) (ha : g.q.top ≤ a) :
    mRt g.q β mem0 t a = mem0 a := by
  have hst := hg.hst
  unfold mRt
  have eo : g.q.qB.ovA = g.q.ovA := rfl
  have es : g.q.qB.scr = g.q.scr := rfl
  simp only [RL.top] at ha
  rw [CombX.RouteC.mB_stable _ _ a 0 g.q.n (Nat.zero_le _) (fun p' _ hp' i hi => by
    have hb := CombX.RouteAll.bv_eq g.q β mem0 t hg.hnw hβ hg.hBw p' hp'
    have hbB := hβ p'
    refine ⟨by rw [eo]; omega, ?_⟩
    rw [hb]
    have := bAd_lt g.q.qB (β p') (CombX.RouteB.rv g.q.qB (mR g.q β mem0 t) p')
      i hbB hi hst rfl
    rw [es] at this
    simp only [RL.ovA] at ha; omega)]
  show mR g.q β mem0 t a = mem0 a
  unfold mR
  rw [CombX.Samp.memL_frame _ _ _ _ (Or.inr (by
    simp only [RL.qS, RL.LA, ht]; simp only [RL.ovA, RL.scr, RL.binA] at ha
    nlinarith [Nat.zero_le (g.q.st * g.q.B)]))]
  exact mA_hi _ _ _ _ (by simp only [RL.top]; omega)
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (π : Equiv.Perm (Fin g.q.n)) (t : List ℕ) (ht : t.length = g.q.B) (hK : ∀ x ∈ t, x < 2 ^ w)
include hg ht hK in
theorem pre_recs (j : ℕ) (hj : j < g.qRD.B) :
    readRecs w 3 g.qRD.μ (bb g.qRD j) (mTJ g β J π t) = xN (RoJ g β hβ π t) J j := by
  have e1 : readRecs w 3 g.qRD.μ (bb g.qRD j) (mTJ g β J π t) =
      readRecs w 3 g.q.μ (g.q.binA + g.q.st * j) (mRt g.q β (loadArr (J ∘ ⇑π)) t) := by
    funext s i
    have hs := s.2; have hi := i.2; have hst := hg.hst
    have eμ : g.qRD.μ = g.q.μ := rfl
    have eA : g.qRD.binA = g.q.binA := rfl
    have eS : g.qRD.st = g.q.st := rfl
    have eB : g.qRD.B = g.q.B := rfl
    simp only [eμ, eB] at hs hj
    simp only [readRecs, bb, eA, eS]
    have := bin_lt g.q j (3 * s + i) hj (by
      show 3 * s.val + i.val < g.q.st
      have : 3 * s.val + 3 ≤ 3 * g.q.μ := by omega
      omega)
    exact mT_lo g _ _ (by simp only [RL.ovA]; omega)
  rw [e1]
  have e2 := real_bins g.q (β) t hg.hnw hβ hg.hBw ht hK hg.hst (hW3 g hg) J π
    ⟨j, hj⟩
  refine e2.trans ?_
  unfold xN
  rw [dif_pos (show j < g.q.B from hj)]
include ht in
theorem pre_bscr (j : ℕ) (hj : j < g.qRD.B) (a : ℕ) (ha1 : 3 * g.qRD.μ ≤ a)
    (ha2 : a < 3 * g.qRD.μ + (cRD w g.qRD.μ).cost) (hSp : 3 * g.q.μ + (cRD w g.q.μ).cost ≤ g.q.st)
    (hW : 3 * g.q.n ≤ g.q.W0) :
    mTJ g β J π t (bb g.qRD j + a) = Word.zero w := by
  have hj' : j < g.q.B := hj
  have ha2' : a < g.q.st := by have : a < 3 * g.q.μ + (cRD w g.q.μ).cost := ha2; omega
  have hlt := bin_lt g.q j a hj' ha2'
  show mT g (mRt g.q β (loadArr (J ∘ ⇑π)) t) (g.q.binA + g.q.st * j + a) = Word.zero w
  rw [mT_lo g _ _ (by simp only [RL.ovA]; omega), m1_bscr β g _ t ht j a hj' ha1 ha2']
  unfold loadArr
  rw [dif_neg (by simp only [RL.binA]; omega)]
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
include hg ht hK hβ in
theorem pile_recs :
    readRecs w 3 g.q.n 0 (view g.q.ovA g.SpP (mRt g.q β (loadArr (J ∘ ⇑π)) t)) =
      fun p => encElem (ovE g.q.μ (Lf t) (β) (J ∘ ⇑π) p) := by
  funext p i
  have hp := p.2; have hi := i.2; have hSp := hg.hSpT
  simp only [readRecs, view]
  rw [if_pos (by omega)]
  have e := mRt_ov g.q (β) (loadArr (J ∘ ⇑π)) t hg.hnw hβ hg.hBw ht hK hg.hst
    (hW3 g hg) p i hp hi
  rw [show g.q.ovA + (0 + 3 * p.val + i.val) = g.q.ovA + 3 * p.val + i.val by omega]
  refine e.trans ?_
  unfold ovE
  split_ifs with hk
  · rfl
  · rw [loadArr_rec _ p i hp hi]
include hg ht hβ in
theorem pile_hi (a : ℕ) (ha : 3 * g.q.n ≤ a) :
    view g.q.ovA g.SpP (mRt g.q β (loadArr (J ∘ ⇑π)) t) a = Word.zero w := by
  unfold view
  split_ifs with h
  · rw [mRt_hi g hg β hβ _ t ht _ (by simp only [RL.top]; omega)]
    unfold loadArr; rw [dif_neg (by omega)]
  · rfl
include ht hβ in
theorem ovE_card
    (hG : ∀ j < g.q.B, Lf t j ≤ CombX.RouteA.cntL (β) g.q.n j ∧ Lf t j ≤ g.q.μ)
    (hs : t.sum = g.q.nK) :
    (Finset.univ.filter fun p => (ovE g.q.μ (Lf t) (β) (J ∘ ⇑π) p).isSome = true).card ≤
      g.q.n - g.q.nK := by
  have h1 := ovr_total (μ := g.q.μ) (Lf t) (β) (fun p _ => hβ p) hG
  have h2 : ∑ j ∈ Finset.range g.q.B, Lf t j = g.q.nK := by rw [← ht, sum_Lf, hs]
  rw [h2] at h1
  have h3 : ovr g.q.μ (Lf t) (β) g.q.n =
      ((Finset.range g.q.n).filter fun x => ¬ kp g.q.μ (Lf t) (β) x).card := rfl
  calc _ ≤ ((Finset.range g.q.n).filter fun x => ¬ kp g.q.μ (Lf t) (β) x).card := by
        apply Finset.card_le_card_of_injOn (fun p : Fin g.q.n => p.val)
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range] at hp ⊢
          refine ⟨p.2, fun hk => ?_⟩
          unfold ovE at hp; rw [if_pos hk] at hp; simp at hp
        · intro a _ b _ h; exact Fin.ext h
    _ = g.q.n - g.q.nK := by rw [← h3]; omega
theorem memRD_view_hi (q : RDP) (m : Mem w) (h : List (OblivCircuit.Circuit.Tape (ccRD w q.μ)))
    (hh : h.length ≤ q.B) (b Sp : ℕ) (hb : q.binA + q.st * q.B ≤ b) :
    view b Sp (memRD q m h) = view b Sp m := by
  rw [memRD_par]
  funext a
  unfold view
  split_ifs with ha
  · refine setRegs_out q m _ h.length _ (fun j hj => Or.inr ?_)
    have : q.st * (j + 1) ≤ q.st * q.B := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    unfold bb; omega
  · rfl
include hg ht hK hβ in
theorem pre_pile (hw : 1 ≤ w)
    (hG : ∀ j < g.q.B, Lf t j ≤ CombX.RouteA.cntL (β) g.q.n j ∧ Lf t j ≤ g.q.μ)
    (hs : t.sum = g.q.nK) (h : List (OblivCircuit.Circuit.Tape (ccRD w g.qRD.μ)))
    (hh : h.length ≤ g.qRD.B) :
    view g.q.ovA g.SpP (memRD g.qRD (mTJ g β J π t) h) =
      loadArr (pileI (g.q.n - g.q.nK) (Nat.sub_le _ _)
        (ovE g.q.μ (Lf t) (β) (J ∘ ⇑π))) := by
  rw [memRD_view_hi g.qRD _ h hh _ _ (by
    show g.q.binA + g.q.st * g.q.B ≤ g.q.ovA
    simp only [RL.ovA, RL.scr]; omega)]
  have hSp := hg.hSpT
  set V := view g.q.ovA g.SpP (mRt g.q β (loadArr (J ∘ ⇑π)) t) with hV
  show view g.q.ovA g.SpP (mT g (mRt g.q β (loadArr (J ∘ ⇑π)) t)) = _
  unfold mT
  rw [← hV, view_merge _ _ _ _ (fun a ha => by
    rw [writeRecs_apply_out _ _ _ _ (Or.inr (by omega))]
    rw [hV]; unfold view; rw [if_neg (by omega)])]
  rw [pile_view hw g.q.n (g.q.n - g.q.nK) hg.hnw (Nat.sub_le _ _) V
    (fun a ha => pile_hi g hg β hβ J π t ht a ha) _ (pile_recs g hg β hβ J π t ht hK)
    (ovE_card g β hβ J π t ht hG hs)]
  congr 1
  funext q
  unfold pileI
  rw [pile_recs g hg β hβ J π t ht hK]
  simp only [Function.comp_apply]
  rw [decElem_encElem hw]
end CombX.PreSub
end
section
set_option autoImplicit false
namespace CombX.Junk
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Call
variable {w K : ℕ}
noncomputable def fixM (A : ℕ → Prop) (m₂ : Mem w) (t : Trace) (mem : Mem w) : Mem w := by
  classical exact fun a => if A a ∧ (true, a) ∉ t then m₂ a else mem a
theorem map_congr_supp {α β : Type*} (μ : PMF α) (f g : α → β) (h : ∀ x ∈ μ.support, f x = g x) :
    μ.map f = μ.map g := by
  ext y
  simp only [PMF.map_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ μ.support
  · rw [h x hx]
  · rw [(PMF.apply_eq_zero_iff μ x).mpr hx]; simp
noncomputable def fixR (A : ℕ → Prop) (m₂ : Mem w) :
    Option (Regs w K × Mem w × Trace) → Option (Regs w K × Mem w × Trace) :=
  Option.map fun x => (x.1, fixM A m₂ x.2.2 x.2.1, x.2.2)
theorem none_of_inner {α : Type*} (μ : PMF (Option α)) (g : α → α) (h : none ∉ (μ.map (Option.map g)).support) :
    none ∉ μ.support := by
  intro hn; apply h; rw [PMF.support_map]; exact ⟨none, hn, rfl⟩
theorem run_junk (M : Machine w K) (O : Oracle w) (A : ℕ → Prop) :
    ∀ (f : ℕ) (r : Regs w K) (m₁ m₂ : Mem w), (∀ a, ¬ A a → m₁ a = m₂ a) →
      none ∉ (M.run O f r m₁).support →
      (∀ x, some x ∈ (M.run O f r m₁).support → ∀ e ∈ x.2.2, e.1 = false → ¬ A e.2) →
      M.run O f r m₂ = (M.run O f r m₁).map (fixR A m₂) := by
  classical
  intro f
  induction f with
  | zero => intro r m₁ m₂ _ hn _; exact absurd (by simp [Machine.run]) hn
  | succ f ih =>
    intro r m₁ m₂ hag hn hrd
    cases hs : M.step r with
    | halt =>
      rw [run_succ_halt M O f r m₂ hs, run_succ_halt M O f r m₁ hs, PMF.pure_map]
      congr 1
      simp only [fixR, Option.map_some, Prod.mk.injEq, true_and, Option.some.injEq]
      refine ⟨funext fun a => ?_, trivial⟩
      simp only [fixM, List.not_mem_nil, not_false_eq_true, and_true]
      split_ifs with h
      · rfl
      · exact (hag a h).symm
    | read b nx =>
      rw [run_succ_read M O f r m₁ hs] at hn hrd
      rw [run_succ_read M O f r m₂ hs, run_succ_read M O f r m₁ hs]
      have hb : ¬ A b := by
        obtain ⟨o, ho⟩ := (PMF.support_nonempty
          ((M.run O f (nx (m₁ b)) m₁).map
            (Option.map fun x => (x.1, x.2.1, (false, b) :: x.2.2))))
        rcases o with _ | x
        · exact absurd ho hn
        · exact hrd x ho (false, b) (by
            rw [PMF.support_map] at ho
            obtain ⟨y, -, hy⟩ := ho
            rcases y with _ | y
            · cases hy
            · simp only [Option.map_some, Option.some.injEq] at hy
              rw [← hy]; simp) rfl
      rw [← hag b hb]
      have hn' := none_of_inner _ _ hn
      rw [ih _ m₁ m₂ hag hn' (fun x hx e he => hrd _ (by
          rw [PMF.support_map]; exact ⟨some x, hx, rfl⟩) e (List.mem_cons_of_mem _ he)),
        PMF.map_comp, PMF.map_comp]
      congr 1
      funext y
      rcases y with _ | ⟨r1, m1, t1⟩
      · rfl
      · simp only [Function.comp_apply, fixR, Option.map_some, Option.some.injEq, Prod.mk.injEq,
          true_and]
        refine ⟨funext fun a => ?_, trivial⟩
        simp only [fixM, List.mem_cons, Prod.mk.injEq, Bool.true_eq_false, false_and, false_or]
    | write b v nx =>
      rw [run_succ_write M O f r m₁ hs] at hn hrd
      rw [run_succ_write M O f r m₂ hs, run_succ_write M O f r m₁ hs]
      have hag' : ∀ a, ¬ A a → Function.update m₁ b v a = Function.update m₂ b v a := by
        intro a ha
        by_cases e : a = b
        · subst e; simp
        · rw [Function.update_of_ne e, Function.update_of_ne e]; exact hag a ha
      have hn' := none_of_inner _ _ hn
      rw [ih _ _ _ hag' hn' (fun x hx e he => hrd _ (by
          rw [PMF.support_map]; exact ⟨some x, hx, rfl⟩) e (List.mem_cons_of_mem _ he)),
        PMF.map_comp, PMF.map_comp]
      refine map_congr_supp _ _ _ fun y hy => ?_
      rcases y with _ | ⟨r1, m1, t1⟩
      · rfl
      · simp only [Function.comp_apply, fixR, Option.map_some, Option.some.injEq, Prod.mk.injEq,
          true_and]
        refine ⟨funext fun a => ?_, trivial⟩
        simp only [fixM, List.mem_cons, Prod.mk.injEq, true_and]
        by_cases e : a = b
        · subst e
          simp only [true_or, not_true_eq_false, and_false, if_false]
          split_ifs with h
          · have := run_frame M O f nx (Function.update m₁ a v) r1 m1 t1 hy a (by
              intro e he he' hea
              apply h.2
              rcases e with ⟨eb, ea⟩
              simp only at he' hea
              subst he' hea
              exact he)
            rw [this]; simp
          · rfl
        · have hne : ¬ (a = b) := e
          simp only [hne, false_or]
          rw [Function.update_of_ne e]
    | sample k hk nx =>
      rw [run_succ_sample M O f r m₁ hs] at hn hrd
      rw [run_succ_sample M O f r m₂ hs, run_succ_sample M O f r m₁ hs, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun i => ?_)
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      have hsub : ∀ o, o ∈ (M.run O f (nx i) m₁).support → o ∈
          ((PMF.uniformOfFintype (Fin k)).bind fun i => M.run O f (nx i) m₁).support := by
        intro o ho
        rw [PMF.mem_support_bind_iff]
        exact ⟨i, by simp, ho⟩
      exact ih _ _ _ hag (fun h => hn (hsub _ h)) (fun x hx => hrd x (hsub _ hx))
    | query x nx =>
      rw [run_succ_query M O f r m₁ hs] at hn hrd
      rw [run_succ_query M O f r m₂ hs, run_succ_query M O f r m₁ hs]
      exact ih _ _ _ hag hn hrd
theorem run_junk_nw (M : Machine w K) (O : Oracle w) (A : ℕ → Prop) (f : ℕ) (r : Regs w K)
    (m₁ m₂ : Mem w) (hag : ∀ a, ¬ A a → m₁ a = m₂ a) (hn : none ∉ (M.run O f r m₁).support)
    (hacc : ∀ x, some x ∈ (M.run O f r m₁).support → ∀ e ∈ x.2.2, ¬ A e.2) :
    M.run O f r m₂ = (M.run O f r m₁).map
      (Option.map fun x => (x.1, ovJ A m₂ x.2.1, x.2.2)) := by
  classical
  rw [run_junk M O A f r m₁ m₂ hag hn (fun x hx e he _ => hacc x hx e he)]
  refine map_congr_supp _ _ _ fun y hy => ?_
  rcases y with _ | ⟨r1, m1, t1⟩
  · rfl
  · simp only [fixR, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    refine ⟨funext fun a => ?_, trivial⟩
    simp only [fixM, ovJ]
    by_cases ha : A a
    · have : (true, a) ∉ t1 := fun h => hacc _ hy (true, a) h ha
      simp [ha, this]
    · simp [ha]
end CombX.Junk
end
section
set_option autoImplicit false
namespace CombX.Coarse
open OblivRAM OblivHT CombX.Call CombX.RouteAll CombX.RouteB CombX.RoleMem CombX.Roles CombX.FictBins
variable {w : ℕ}
def BR (q : RL) (a : ℕ) : Prop := ∃ j < q.B, ∃ s < 3 * q.μ, a = q.binA + q.st * j + s
theorem upd2_agree (G : ℕ → Prop) (mm mm' : Mem w) (h : ∀ a, G a → mm a = mm' a)
    (x y : ℕ) (v v' u u' : Word w) (hv : G x → v = v') (hu : G y → u = u') :
    ∀ a, G a → Function.update (Function.update mm x v) y u a =
      Function.update (Function.update mm' x v') y u' a := by
  intro a ha
  by_cases e1 : a = y
  · subst e1; simp [hu ha]
  · rw [Function.update_of_ne e1, Function.update_of_ne e1]
    by_cases e2 : a = x
    · subst e2; simp [hv ha]
    · rw [Function.update_of_ne e2, Function.update_of_ne e2]; exact h a ha
section agree
variable (q : RL) (β : ℕ → ℕ) (t : List ℕ) (mem0 mem0' : Mem w)
  (hnw : q.n < 2 ^ w) (hβ : ∀ p, β p < q.B) (hBw : q.B < 2 ^ w)
  (ht : t.length = q.B) (hK : ∀ x ∈ t, x < 2 ^ w) (hst : 3 * q.μ ≤ q.st) (hW : 3 * q.n ≤ q.W0)
  (h1 : ∀ a, 3 * q.n ≤ a → mem0 a = mem0' a)
  (h2 : ∀ p < q.n, ¬ kp q.μ (Lf t) β p → ∀ i < 3, mem0 (3 * p + i) = mem0' (3 * p + i))
include hnw hβ hBw ht hK hW h1 h2 in
theorem mRt_agree : ∀ a, 3 * q.n ≤ a → ¬ BR q a → mRt q β mem0 t a = mRt q β mem0' t a := by
  classical
  set m := mR q β mem0 t with hm
  set m' := mR q β mem0' t with hm'
  have hmm : ∀ a, 3 * q.n ≤ a → m a = m' a := by
    intro a ha
    simp only [hm, hm', mR, CombX.Samp.memL, CombX.RouteA.mA]
    split_ifs <;> first | rfl | exact h1 a ha
  have hbv : ∀ p < q.n, bv q.qB m p = bv q.qB m' p := fun p hp => by
    rw [hm, hm', bv_eq q β mem0 t hnw hβ hBw p hp, bv_eq q β mem0' t hnw hβ hBw p hp]
  have hrv : ∀ p < q.n, rv q.qB m p = rv q.qB m' p := fun p hp => by
    rw [hm, hm', rv_eq q β mem0 t hnw hβ hBw p hp, rv_eq q β mem0' t hnw hβ hBw p hp]
  set G : ℕ → Prop := fun a => 3 * q.n ≤ a ∧ ¬ BR q a with hG
  have step : ∀ p < q.n, ∀ i < 3, ∀ mm mm' : Mem w, (∀ a, G a → mm a = mm' a) →
      ∀ a, G a → wrW q.qB m p i mm a = wrW q.qB m' p i mm' a := by
    intro p hp i hi mm mm' hagr
    have hk := keep_iff q β mem0 t hnw hβ hBw ht hK p hp
    have hk' := keep_iff q β mem0' t hnw hβ hBw ht hK p hp
    unfold wrW
    rw [← hbv p hp, ← hrv p hp]
    refine upd2_agree G mm mm' hagr _ _ _ _ _ _ ?_ ?_
    · intro hx
      by_cases hkp : kp q.μ (Lf t) β p
      · exfalso
        apply hx.2
        refine ⟨bv q.qB m p, ?_, 3 * rv q.qB m p + i, ?_, ?_⟩
        · rw [hm, bv_eq q β mem0 t hnw hβ hBw p hp]; exact hβ p
        · have := hkp.2
          rw [hm, rv_eq q β mem0 t hnw hβ hBw p hp]
          show 3 * CombX.RouteA.cntL β p (β p) + i < 3 * q.μ
          have : rk β p < q.μ := hkp.2
          unfold rk at this; omega
        · unfold bAd
          rw [if_pos (by
            have : rk β p < q.μ := hkp.2
            rw [hm, rv_eq q β mem0 t hnw hβ hBw p hp]; exact this)]
          show q.binA + q.st * bv q.qB m p + 3 * rv q.qB m p + i = _
          omega
      · rw [if_neg (fun h => hkp (hk.mp h)), if_neg (fun h => hkp (hk'.mp h))]
    · intro _
      by_cases hkp : kp q.μ (Lf t) β p
      · rw [if_pos (hk.mpr hkp), if_pos (hk'.mpr hkp)]
      · rw [if_neg (fun h => hkp (hk.mp h)), if_neg (fun h => hkp (hk'.mp h))]
        rw [hm, hm', mR_rec q β mem0 t hW p i hp hi, mR_rec q β mem0' t hW p i hp hi]
        exact h2 p hp hkp i hi
  have hind : ∀ P, P ≤ q.n → ∀ a, G a → mB q.qB m P a = mB q.qB m' P a := by
    intro P
    induction P with
    | zero => intro _ a ha; exact hmm a ha.1
    | succ P ih =>
      intro hP a ha
      have hP' : P < q.n := by omega
      simp only [mB]
      exact step P hP' 2 (by norm_num) _ _ (step P hP' 1 (by norm_num) _ _
        (step P hP' 0 (by norm_num) _ _ (ih (by omega)))) a ha
  intro a ha hb
  exact hind q.n le_rfl a ⟨ha, hb⟩
end agree
theorem coarse_actS {n B μ : ℕ} (ρ : Fin B → Equiv.Perm (Fin μ)) (r : Role n B μ) :
    coarse (actS ρ r) = coarse r := by
  rcases r with ⟨j, s⟩ | q <;> rfl
theorem nk_same {n B μ : ℕ} (L β : ℕ → ℕ) (hβ : ∀ p < n, β p < B)
    (π π' : Equiv.Perm (Fin n))
    (hc : ∀ i, coarse ((rho (μ := μ) L β hβ ∘ ⇑π.symm) i) =
      coarse ((rho (μ := μ) L β hβ ∘ ⇑π'.symm) i))
    (p : Fin n) (hp : ¬ kp μ L β p) : π p = π' p := by
  have h := hc (π p)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
  have hr : rho (μ := μ) L β hβ p = Sum.inr ⟨ovr μ L β p, lt_of_le_of_lt (cntP_le _ _) p.2⟩ := by
    unfold rho; rw [dif_neg hp]
  rw [hr] at h
  have h' : rho (μ := μ) L β hβ (π'.symm (π p)) = rho L β hβ p := by
    rw [hr]
    generalize hx : rho (μ := μ) L β hβ (π'.symm (π p)) = x at h
    rcases x with ⟨j, s⟩ | q
    · simp [coarse] at h
    · simp only [coarse, Sum.inr.injEq] at h
      rw [h]
  have h3 := congrArg π' (rho_inj L β hβ h')
  rw [Equiv.apply_symm_apply] at h3
  exact h3
open CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictRD CombX.PreSub PerfORAM
open OblivCircuit (Rec readRecs)
def BRd (q : RDP) (a : ℕ) : Prop := ∃ j < q.B, ∃ s < 3 * q.μ, a = bb q j + s
theorem withBins_congr (q : RDP) (hst : 3 * q.μ ≤ q.st) (M M' : Mem w)
    (y : ℕ → Fin q.μ → Rec w 3) (hag : ∀ a, ¬ BRd q a → M a = M' a) :
    withBins q M y = withBins q M' y := by
  funext a
  by_cases hin : ∃ j < q.B, bb q j ≤ a ∧ a < bb q j + q.st
  · obtain ⟨j, hj, h1, h2⟩ := hin
    obtain ⟨c, rfl⟩ : ∃ c, a = bb q j + c := ⟨a - bb q j, by omega⟩
    unfold withBins
    rw [setRegs_in q M _ q.B j hj c (by omega), setRegs_in q M' _ q.B j hj c (by omega)]
    unfold regOf
    by_cases hc : c < 3 * q.μ
    · obtain ⟨i, k, rfl⟩ := region_cases (s := 3) (n := q.μ) 0 c ⟨Nat.zero_le _, by omega⟩
      rw [writeRecs_apply_in, writeRecs_apply_in]
    · rw [writeRecs_apply_out _ _ _ _ (Or.inr (by omega)),
        writeRecs_apply_out _ _ _ _ (Or.inr (by omega))]
      simp only [view]
      rw [if_pos (by omega), if_pos (by omega)]
      refine hag _ fun ⟨j', hj', s', hs', e⟩ => ?_
      unfold bb at e
      have := stride_ne q.st j' j s' c (by omega) (by omega) (fun _ => by omega)
      omega
  · push Not at hin
    unfold withBins
    rw [setRegs_out q M _ q.B a (fun j hj => by
        by_cases h : bb q j ≤ a
        · exact Or.inr (hin j hj h)
        · exact Or.inl (by omega)),
      setRegs_out q M' _ q.B a (fun j hj => by
        by_cases h : bb q j ≤ a
        · exact Or.inr (hin j hj h)
        · exact Or.inl (by omega))]
    refine hag a fun ⟨j, hj, s', hs', e⟩ => ?_
    have := hin j hj (by omega)
    omega
theorem mT_agree (g : BG w) (P : ℕ → Prop) (m m' : Mem w) (hag : ∀ a, P a → m a = m' a)
    (hov : ∀ a, g.q.ovA ≤ a → m a = m' a) : ∀ a, P a → mT g m a = mT g m' a := by
  have hv : view g.q.ovA g.SpP m = view g.q.ovA g.SpP m' := by
    funext a; simp only [view]; split_ifs
    · exact hov _ (by omega)
    · rfl
  intro a ha
  unfold mT merge
  rw [hv]
  split_ifs
  · rfl
  · exact hag a ha
section canon
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ) (ht : t.length = g.q.B) (hK : ∀ x ∈ t, x < 2 ^ w)
theorem mC_inv (ρ : Fin g.q.B → Equiv.Perm (Fin g.q.μ)) (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) :
    mC g β hβ J t (⇑(actS ρ) ∘ Ro) = mC g β hβ J t Ro := by
  simp only [mC, Function.comp_apply, coarse_actS]
include hg ht hK in
theorem mC_eq (π : Equiv.Perm (Fin g.q.n)) :
    withBins g.qRD (mC g β hβ J t (RoJ g β hβ π t)) (xN (RoJ g β hβ π t) J) =
      Zm g (mTJ g β J π t) := by
  classical
  set π' := πc g β hβ t (fun i => coarse (RoJ g β hβ π t i)) with hπ'
  have hex : ∃ π₁, (fun i => coarse (RoJ g β hβ π₁ t i)) =
      (fun i => coarse (RoJ g β hβ π t i)) := ⟨π, rfl⟩
  have hc : (fun i => coarse (RoJ g β hβ π' t i)) = (fun i => coarse (RoJ g β hβ π t i)) := by
    rw [hπ']; unfold πc; rw [dif_pos hex]; exact Classical.choose_spec hex
  have hnk : ∀ p : Fin g.q.n, ¬ kp g.q.μ (Lf t) β p → π' p = π p :=
    fun p hp => nk_same (μ := g.q.μ) (Lf t) β (fun p _ => hβ p) π' π (fun i => congrFun hc i) p hp
  have hW := hW3 g hg
  have hagR := mRt_agree g.q β t (loadArr (J ∘ ⇑π')) (loadArr (J ∘ ⇑π)) hg.hnw hβ hg.hBw ht hK hW
    (fun a ha => by unfold loadArr; rw [dif_neg (by omega), dif_neg (by omega)])
    (fun p hp hk i hi => by
      rw [loadArr_rec _ p i hp hi, loadArr_rec _ p i hp hi]
      simp only [Function.comp_apply]
      rw [hnk ⟨p, hp⟩ hk])
  have hagT := mT_agree g (fun a => 3 * g.q.n ≤ a ∧ ¬ BR g.q a) _ _
    (fun a ha => hagR a ha.1 ha.2)
    (fun a ha => hagR a (by simp only [RL.ovA, RL.scr, RL.binA] at ha; omega) (fun ⟨j, hj, s', hs', e⟩ => by
      have := bin_lt g.q j s' hj (by have := hg.hst; omega)
      simp only [RL.ovA] at ha; omega))
  have hZ : ∀ a, ¬ BR g.q a → Zm g (mTJ g β J π' t) a = Zm g (mTJ g β J π t) a := by
    intro a ha
    unfold Zm CombX.Junk.ovJ
    split_ifs with h
    · rfl
    · exact hagT a ⟨by omega, ha⟩
  show withBins g.qRD (Zm g (mTJ g β J π' t)) (xN (RoJ g β hβ π t) J) = Zm g (mTJ g β J π t)
  rw [withBins_congr g.qRD hg.hst _ (Zm g (mTJ g β J π t)) _
    (fun a ha => hZ a (fun ⟨j, hj, s', hs', e⟩ => ha ⟨j, hj, s', hs', e⟩))]
  apply withBins_self _ _ _ hg.hst
  intro j hj
  refine Eq.trans ?_ (pre_recs g hg β hβ J π t ht hK j hj)
  funext s i
  have hb : g.q.W0 ≤ g.q.binA := by simp only [RL.binA]; omega
  simp only [readRecs, Zm, CombX.Junk.ovJ, bb]
  have eA : g.qRD.binA = g.q.binA := rfl
  have hn : ¬ (g.qRD.binA + g.qRD.st * j + 3 * s.val + i.val < 3 * g.q.n) := by rw [eA]; omega
  exact if_neg hn
theorem bind_symm {n : ℕ} {α : Type} (G : Equiv.Perm (Fin n) → PMF α) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π => G π.symm) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind G := by
  have e := OblivRAMLib.uniform_map_equiv (Equiv.inv (Equiv.Perm (Fin n)))
  conv_rhs => rw [← e]
  rw [PMF.bind_map]
  rfl
include hg ht hK in
theorem fict_real (hμ : g.q.μ < 2 ^ w) (hw : 1 ≤ w)
    (hG : ∀ j < g.q.B, Lf t j ≤ CombX.RouteA.cntL β g.q.n j ∧ Lf t j ≤ g.q.μ)
    {α : Type} (F : (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → Mem w → PMF α) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))).bind (fun π =>
      (CombX.PiF.piF g.qRD.B fun _ =>
          PMF.uniformOfFintype (OblivCircuit.Circuit.Tape (ccRD w g.qRD.μ))).bind fun u =>
        F (fun i => coarse (RoJ g β hβ π t i)) (memRD g.qRD (Zm g (mTJ g β J π t)) (ofT g.qRD u))) =
    (PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))).bind (fun π =>
      (CombX.PiF.piF g.qRD.B fun _ => PMF.uniformOfFintype (Equiv.Perm (Fin g.qRD.μ))).bind
        fun ϖ => F (fun i => coarse (RoJ g β hβ π t i)) (withBins g.qRD (mC g β hβ J t (RoJ g β hβ π t)) fun j =>
          if hj : j < g.qRD.B then xN (RoJ g β hβ π t) J j ∘ ⇑(ϖ ⟨j, hj⟩)
          else xN (RoJ g β hβ π t) J j)) := by
  set r₀ : Fin g.q.n → Role g.q.n g.q.B g.q.μ := rho (Lf t) β (fun p _ => hβ p) with hr₀
  have e := CombX.FictInv.fict_rd_inv g.qRD hμ hw (mC g β hβ J t) (mC_inv g β hβ J t)
    (fun Ro j hj a ha1 ha2 => by
      unfold mC Zm CombX.Junk.ovJ
      have hb : 3 * g.q.n ≤ g.q.binA := by have := hW3 g hg; simp only [RL.binA]; omega
      have hn : ¬ (bb g.qRD j + a < 3 * g.q.n) := by
        show ¬ (g.q.binA + g.q.st * j + a < 3 * g.q.n); omega
      rw [if_neg hn]
      exact pre_bscr g β J _ t ht j hj a ha1 ha2 hg.hSpRD (hW3 g hg))
    hg.hSpRD r₀ (rho_inj _ _ _) (Lf t) (range_rho _ _ _ hG) J (fun Ro => F (fun i => coarse (Ro i)))
    (fun ρ Ro => by
      simp only [Function.comp_apply]
      exact congrArg F (funext fun i => coarse_actS ρ (Ro i)))
  have hL : ∀ π : Equiv.Perm (Fin g.q.n), Zm g (mTJ g β J π t) =
      withBins g.qRD (mC g β hβ J t (r₀ ∘ ⇑π.symm)) (xN (r₀ ∘ ⇑π.symm) J) :=
    fun π => (mC_eq g hg β hβ J t ht hK π).symm
  simp only [hL]
  rw [bind_symm (fun σ => (CombX.PiF.piF g.qRD.B fun _ =>
      PMF.uniformOfFintype (OblivCircuit.Circuit.Tape (ccRD w g.qRD.μ))).bind fun u =>
        F (fun i => coarse ((r₀ ∘ ⇑σ) i))
          (memRD g.qRD (withBins g.qRD (mC g β hβ J t (r₀ ∘ ⇑σ)) (xN (r₀ ∘ ⇑σ) J)) (ofT g.qRD u)))]
  refine e.trans ?_
  exact (bind_symm (fun σ => (CombX.PiF.piF g.qRD.B fun _ =>
      PMF.uniformOfFintype (Equiv.Perm (Fin g.qRD.μ))).bind fun ϖ =>
        F (fun i => coarse ((r₀ ∘ ⇑σ) i)) (withBins g.qRD (mC g β hβ J t (r₀ ∘ ⇑σ)) fun j =>
          if hj : j < g.qRD.B then xN (r₀ ∘ ⇑σ) J j ∘ ⇑(ϖ ⟨j, hj⟩)
          else xN (r₀ ∘ ⇑σ) J j))).symm
end canon
end CombX.Coarse
end
section
set_option autoImplicit false
namespace CombX.Canon
open OblivCircuit PerfORAM PerfORAM.Circ CombX.CopyORP CombX.StashPh
open OblivHT (encElem decElem)
variable {w : ℕ}
def cnOut (d N : ℕ) (V : ℕ → Word w) : ℕ → Word w := fun x =>
  if h : d ≤ x ∧ x < d + 3 * N then
    canR (fun c => V (d + 3 * ((x - d) / 3) + c.val)) ⟨(x - d) % 3, Nat.mod_lt _ (by norm_num)⟩
  else V x
def cnUpd (d : ℕ) (l : List ℕ) (V : ℕ → Word w) : ℕ → Word w := fun x =>
  if h : d ≤ x ∧ (x - d) / 3 ∈ l then
    canR (fun c => V (d + 3 * ((x - d) / 3) + c.val)) ⟨(x - d) % 3, Nat.mod_lt _ (by norm_num)⟩
  else V x
theorem cnGate_apply (a : ℕ) (mem : ℕ → Word w) (ρ : Fin (cnGate (w := w) a).m) :
    (cnGate (w := w) a).apply mem ρ = cnUpd a [0] mem := by
  funext x
  unfold cnUpd
  by_cases hx : a ≤ x ∧ x < a + 3
  · obtain ⟨i0, hi0⟩ : ∃ i0 : Fin 3, x = a + i0.val := ⟨⟨x - a, by omega⟩, by simp; omega⟩
    subst hi0
    have hq : (a + i0.val - a) / 3 = 0 := by omega
    rw [dif_pos ⟨by omega, by rw [hq]; simp⟩]
    have hi : a + i0.val = (cnGate (w := w) a).addr i0 := by fin_cases i0 <;> rfl
    conv_lhs => rw [hi]
    refine (gate_apply_addr (cnGate (w := w) a) mem ρ i0).trans ?_
    show canR (fun j => mem ((cnGate (w := w) a).addr j)) i0 = _
    congr 1
    · funext c; rw [hq]; fin_cases c <;> simp [cnGate]
    · ext; simp only; omega
  · rw [dif_neg (by
      rintro ⟨h1, h2⟩
      simp only [List.mem_singleton] at h2
      omega)]
    apply gate_apply_of_not_mem
    intro i hi
    fin_cases i <;> simp [cnGate] at hi <;> omega
theorem cnL_eq (d : ℕ) (l : List ℕ) : cnL (w := w) d l = l.map fun j => cnGate (d + 3 * j) := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [cnL, ih]
theorem cnL_run (d : ℕ) : ∀ (l : List ℕ), l.Nodup → ∀ (t : (cnL (w := w) d l).Tape)
    (V : ℕ → Word w), Circuit.run (cnL d l) t V = cnUpd d l V
  | [], _, _, V => by
      funext x; unfold cnUpd; rw [dif_neg (by simp)]; rfl
  | j :: l, hnd, t, V => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (cnL d l) t ((cnGate (d + 3 * j)).apply V ρ) = _
      have hnd' := List.nodup_cons.mp hnd
      rw [cnL_run d l hnd'.2 t, cnGate_apply]
      funext x
      unfold cnUpd
      by_cases hl : d ≤ x ∧ (x - d) / 3 ∈ l
      · rw [dif_pos hl, dif_pos ⟨hl.1, List.mem_cons_of_mem _ hl.2⟩]
        have hne : (x - d) / 3 ≠ j := fun e => hnd'.1 (e ▸ hl.2)
        congr 1
        funext c
        have := c.2
        rw [dif_neg]
        rintro ⟨h1, h2⟩
        simp only [List.mem_singleton] at h2
        omega
      · rw [dif_neg hl]
        by_cases hj : d ≤ x ∧ (x - d) / 3 = j
        · have h1 : d + 3 * j ≤ x := by omega
          have h2 : (x - (d + 3 * j)) / 3 = 0 := by omega
          rw [dif_pos (show d + 3 * j ≤ x ∧ (x - (d + 3 * j)) / 3 ∈ [0] from ⟨h1, by rw [h2]; simp⟩),
            dif_pos (show d ≤ x ∧ (x - d) / 3 ∈ j :: l from ⟨hj.1, by simp [hj.2]⟩)]
          congr 1
          · funext c; congr 1; omega
          · ext; simp only; omega
        · rw [dif_neg (show ¬ (d ≤ x ∧ (x - d) / 3 ∈ j :: l) by
            rintro ⟨h1, h2⟩
            rcases List.mem_cons.mp h2 with h | h
            · exact hj ⟨h1, h⟩
            · exact hl ⟨h1, h⟩), dif_neg (show ¬ (d + 3 * j ≤ x ∧ (x - (d + 3 * j)) / 3 ∈ [0]) by
            rintro ⟨h1, h2⟩
            simp only [List.mem_singleton] at h2
            omega)]
theorem cnC_run_eq (d N : ℕ) (t : (cnC (w := w) d N).Tape) (V : ℕ → Word w) :
    Circuit.run (cnC d N) t V = cnOut d N V := by
  show Circuit.run (cnL d (List.range N)) t V = _
  rw [cnL_run d _ List.nodup_range t V]
  funext x
  unfold cnUpd cnOut
  by_cases h : d ≤ x ∧ x < d + 3 * N
  · rw [dif_pos ⟨h.1, by simp; omega⟩, dif_pos h]
  · rw [dif_neg (by rintro ⟨h1, h2⟩; simp at h2; omega), dif_neg h]
theorem run_append_ex : ∀ (c₁ c₂ : Circuit (Word w)) (t : (c₁ ++ c₂).Tape) (V : ℕ → Word w),
    ∃ (t₁ : c₁.Tape) (t₂ : c₂.Tape), Circuit.run (c₁ ++ c₂) t V = Circuit.run c₂ t₂ (Circuit.run c₁ t₁ V)
  | [], _, t, V => ⟨PUnit.unit, t, rfl⟩
  | g :: c₁, c₂, t, V => by
      obtain ⟨ρ, t⟩ := t
      obtain ⟨t₁, t₂, h⟩ := run_append_ex c₁ c₂ t (g.apply V ρ)
      exact ⟨(ρ, t₁), t₂, h⟩
theorem cpK_run_eq (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (NA d N : ℕ)
    (hds : ∀ i < NA, ∀ j < NA, dst i ≠ src j) (hinj : ∀ i < NA, ∀ j < NA, dst i = dst j → i = j)
    (t : (cpK (w := w) src dst h NA d N).Tape) (V : ℕ → Word w) :
    Circuit.run (cpK src dst h NA d N) t V = cnOut d N (cpOut src dst NA V) := by
  obtain ⟨t₁, t₂, e⟩ := run_append_ex (cpC (w := w) src dst h NA) (cnC d N) t V
  show Circuit.run (cpC (w := w) src dst h NA ++ cnC d N) t V = _
  rw [e, cpC_run_eq src dst h NA hds hinj, cnC_run_eq]
theorem cnC_cost (d N : ℕ) : (cnC (w := w) d N).cost = 3 * N := by
  simp [cnC, cnL_eq, Circuit.cost, cnGate, Function.comp_def, List.sum_replicate, mul_comm]
theorem cnC_length (d N : ℕ) : (cnC (w := w) d N).length = N := by simp [cnC, cnL_eq]
theorem cpK_cost (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (NA d N : ℕ) :
    (cpK (w := w) src dst h NA d N).cost = 2 * NA + 3 * N := by
  have h1 := cpC_cost (w := w) src dst h NA
  have h2 := cnC_cost (w := w) d N
  simp only [Circuit.cost] at h1 h2 ⊢
  rw [cpK, List.map_append, List.sum_append, h1, h2]
theorem cpK_length (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (NA d N : ℕ) :
    (cpK (w := w) src dst h NA d N).length = NA + N := by
  rw [cpK, List.length_append, cpC_length, cnC_length]
theorem cpK_arity (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (NA d N : ℕ) :
    (cpK (w := w) src dst h NA d N).MaxArity 3 := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact (cpC_arity src dst h NA g hg).trans (by norm_num)
  · simp only [cnC, cnL_eq, List.mem_map] at hg
    obtain ⟨j, -, rfl⟩ := hg; exact le_rfl
theorem cpK_sample (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (NA d N : ℕ) :
    (cpK (w := w) src dst h NA d N).MaxSample (2 ^ w) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · rw [cpC_det src dst h NA g hg]; exact Nat.one_le_two_pow
  · simp only [cnC, cnL_eq, List.mem_map] at hg
    obtain ⟨j, -, rfl⟩ := hg; exact Nat.one_le_two_pow
theorem cpK_addr (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (NA d N Sp : ℕ)
    (hsd : ∀ i < NA, src i < Sp ∧ dst i < Sp) (hd : d + 3 * N ≤ Sp) :
    ∀ g ∈ cpK (w := w) src dst h NA d N, ∀ k, g.addr k < Sp := by
  intro g hg k
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨j, hj, e | e⟩ := cpC_addr src dst h NA g hg k
    · rw [e]; exact (hsd j hj).1
    · rw [e]; exact (hsd j hj).2
  · simp only [cnC, cnL_eq, List.mem_map, List.mem_range] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    fin_cases k <;> simp [cnGate] <;> omega
theorem cnOut_other (d N : ℕ) (V : ℕ → Word w) (x : ℕ) (hx : ¬ (d ≤ x ∧ x < d + 3 * N)) :
    cnOut d N V x = V x := by
  unfold cnOut; rw [dif_neg hx]
end CombX.Canon
end
section
set_option autoImplicit false
namespace CombX.ExtG
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.Place CombX.BuildG SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit readRecs)
variable {w : ℕ}
theorem zx_merge (e : EG w) (b Sp : ℕ) (hb : b + Sp ≤ e.XA) (mem mi : Mem w) (hz : ZX e mem) :
    ZX e (merge b Sp mem mi) := by
  intro a h1 h2; unfold merge; rw [if_neg (by omega)]; exact hz a h1 h2
section tails
variable {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (e : EG w) (hc : ECtl e P ctl0)
  (he : EGOK e)
noncomputable def Λ370 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  PMF.pure (setCnt (fin (sA r 370 cn)) 0, mem, [])
include hc in
theorem t370 (r : Regs w 990) (cn : ℕ) (mem : Mem w) :
    (gM P dn Cm Sm ctl0).run O 2 (sA r 370 cn) mem = (Λ370 r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 370 cn (by norm_num)
  have hsel : selE e (sA r 370 cn) = none := by simp [selE, hpc]
  have hPx : P (sA r 370 cn) = none := by rw [hc.sel _ (by omega) (by omega), hsel]
  have hcx : ctl0 (sA r 370 cn) = .sample 1 Nat.one_pos (fun _ => fin (sA r 370 cn)) := by
    rw [hc.ctl _ (by omega) (by omega) hsel]; simp [ctlE, hpc]
  have hst : (gM P dn Cm Sm ctl0).step (sA r 370 cn) =
      .sample 1 Nat.one_pos (fun _ => setCnt (fin (sA r 370 cn)) 0) := by
    rw [gstep _ hPx, hcx]; simp [guardOp, fixS, dn_fin hw]
  rw [show 2 = 1 + 1 from rfl, run_succ_skip _ _ _ _ _ hst]
  have hz : dn (setCnt (fin (sA r 370 cn)) 0) = true := by rw [dn_setCnt, dn_fin hw]
  rw [run_succ_halt _ _ _ _ _ (by rw [gstep _ (hc.halt _ hz).1, (hc.halt _ hz).2]; rfl)]
  simp [Λ370, PMF.pure_map]
noncomputable def Λ360 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (Λ370 (ext r (setIdx (fun _ => Word.zero w : Regs w 960) e.NO)) (cn + 2 * (2 * e.NO))
    (mCp e.srcO e.dstO e.NO 0 e.SpO mem)).map
    (addT (relT 0 (circTrace (cpC (w := w) e.srcO e.dstO e.hO e.NO))))
include hc he in
theorem t360 (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hb : cn + 2 * (2 * e.NO) ≤ e.g.C) :
    (gM P dn Cm Sm ctl0).run O (F360 e) (sA r 360 cn) mem = (Λ360 e r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 360 cn (by norm_num)
  have hsel : selE e (sA r 360 cn) = none := by simp [selE, hpc]
  have hpc1 := aS_pcv hw (ext r (fun _ => Word.zero w : Regs w 960)) 361 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  have ht := t370 (Cm := Cm) (Sm := Sm) O e hc (ext r (setIdx (fun _ => Word.zero w : Regs w 960) e.NO))
    (cn + 2 * (2 * e.NO)) (mCp e.srcO e.dstO e.NO 0 e.SpO mem)
  have ee := cpPh (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O) (hw := hw)
    (hP := hc.hP) (cl := e.cOut) (hC := he.hC) (pc := 360) (pc1 := 361) (pc2 := 370)
    (hret := fun _ => rfl) (r0 := r) (q := 0) (f := Word.zero w) (k := Word.zero w)
    (b := Word.zero w) (c := Word.zero w) (cn := cn) (hcn := by have := he.hC; omega)
    (f2 := 2) (mem := mem)
    (hPr := by rw [hc.sel _ (by rw [← sA_eq, hpc] <;> omega) (by rw [← sA_eq, hpc] <;> omega)]; exact hsel)
    (hc := by
      rw [← sA_eq, hc.ctl _ (by rw [hpc] <;> omega) (by rw [hpc] <;> omega) hsel]
      simp [ctlE, hpc, entO])
    (hD := dn_of_pcv _ (by rw [hpc1]; norm_num))
    (src := e.srcO) (dst := e.dstO) (h := e.hO) (N := e.NO) (hds := he.hdsO) (hinj := he.hinjO)
    (hM := rfl) (hlen := he.hNO) (hsd := he.hsdO)
    (hPs := by rw [hc.sel _ (by omega) (by omega)]; simp [selE, hpc1])
    (hbud := hb)
    (hnf := by
      show none ∉ ((gM P dn Cm Sm ctl0).run O 2
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) e.NO)) 370 (cn + 2 * (2 * e.NO)))
        (mCp e.srcO e.dstO e.NO 0 e.SpO mem)).support
      rw [ht]; exact none_nmem_map_some _)
  rw [show aS r 360 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 360 cn
    from rfl] at ee
  rw [F360, ee]
  show ((gM P dn Cm Sm ctl0).run O 2
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) e.NO)) 370 (cn + 2 * (2 * e.NO)))
        (mCp e.srcO e.dstO e.NO 0 e.SpO mem)).map
      (Machine.appendOut (relT 0 (circTrace (cpC (w := w) e.srcO e.dstO e.hO e.NO)))) = _
  rw [ht, map_appendOut_some]; rfl
noncomputable def mRD (e : EG w) (mem : Mem w) (t : Circuit.Tape (ccRD w e.g.q.n)) : Mem w :=
  merge e.XA e.SpX mem (Circuit.run (ccRD w e.g.q.n) t (view e.XA e.SpX mem))
noncomputable def Λ350 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (PMF.uniformOfFintype (Circuit.Tape (ccRD w e.g.q.n))).bind fun t =>
    (Λ360 e (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccRD w e.g.q.n).length))
      (cn + KRE e) (mRD e mem t)).map (addT (relT e.XA (circTrace (ccRD w e.g.q.n))))
include hc he in
theorem t350 (r : Regs w 990) (cn : ℕ) (mem : Mem w)
    (hb : cn + KRE e + 2 * (2 * e.NO) ≤ e.g.C) :
    (gM P dn Cm Sm ctl0).run O (F350 e) (sA r 350 cn) mem = (Λ350 e r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 350 cn (by norm_num)
  have hsel : selE e (sA r 350 cn) = none := by simp [selE, hpc]
  have hpc1 := aS_pcv hw (ext r (fun _ => Word.zero w : Regs w 960)) 351 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  unfold KRE at hb
  have hk : (ccRD w e.g.q.n).MaxArity 512 := fun g hg =>
    (placeC_arity (cRD_arity w e.g.q.n) (by norm_num) 3 e.g.q.n g hg).trans (by norm_num)
  have hm : (ccRD w e.g.q.n).MaxSample (2 ^ w) :=
    placeC_sample (cRD_sample w e.g.q.n) Nat.one_le_two_pow 3 e.g.q.n
  have h2k : ∀ g ∈ ccRD w e.g.q.n, 2 * g.k + 2 < 2 ^ w := fun g hg => by
    have := hk g hg
    have : 2 ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have hadr : ∀ g ∈ ccRD w e.g.q.n, ∀ i, g.addr i < e.cRE.Sp := fun g hg i => by
    have := placeC_addr (cRD w e.g.q.n) 3 e.g.q.n g hg i; have := he.hSpR
    simp only [EG.cRE]; omega
  have ht : ∀ t : Circuit.Tape (ccRD w e.g.q.n),
      (gM P dn Cm Sm ctl0).run O (F360 e)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccRD w e.g.q.n).length)) 360
          (cn + 2 * (ccRD w e.g.q.n).cost)) (mRD e mem t) =
      (Λ360 e (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccRD w e.g.q.n).length))
        (cn + 2 * (ccRD w e.g.q.n).cost) (mRD e mem t)).map some :=
    fun t => t360 (Cm := Cm) (Sm := Sm) O e hc he _ _ _ (by omega)
  have ee := circPh (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O)
    (hP := hc.hP) (cl := e.cRE) (hC := he.hC) (cc := ccRD w e.g.q.n) (hM := rfl) (hlen := he.hlR)
    (hk := hk) (hm := hm) (h2k := h2k) (hadr := hadr) (pc := 350) (pc1 := 351) (pc2 := 360)
    (hret := fun _ => rfl) (r0 := r) (q := 0) (f := Word.zero w) (k := Word.zero w)
    (b := Word.zero w) (c := Word.zero w) (cn := cn) (hcn := by have := he.hC; omega)
    (f2 := F360 e) (mem := mem)
    (hPr := by rw [hc.sel _ (by rw [← sA_eq, hpc] <;> omega) (by rw [← sA_eq, hpc] <;> omega)]; exact hsel)
    (hc := by
      rw [← sA_eq, hc.ctl _ (by rw [hpc] <;> omega) (by rw [hpc] <;> omega) hsel]
      simp [ctlE, hpc, entO])
    (hD := dn_of_pcv _ (by rw [hpc1]; norm_num))
    (hPs := by rw [hc.sel _ (by omega) (by omega)]; simp [selE, hpc1])
    (hbud := by show cn + 2 * (ccRD w e.g.q.n).cost ≤ e.g.C; omega)
    (hnf := fun t => by
      show none ∉ ((gM P dn Cm Sm ctl0).run O (F360 e)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccRD w e.g.q.n).length)) 360
          (cn + 2 * (ccRD w e.g.q.n).cost)) (mRD e mem t)).support
      rw [ht t]; exact none_nmem_map_some _)
  rw [show aS r 350 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 350 cn
    from rfl] at ee
  rw [F350, ee]
  show ((PMF.uniformOfFintype (Circuit.Tape (ccRD w e.g.q.n))).bind fun t =>
      ((gM P dn Cm Sm ctl0).run O (F360 e)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccRD w e.g.q.n).length)) 360
          (cn + 2 * (ccRD w e.g.q.n).cost)) (mRD e mem t)).map
      (Machine.appendOut (relT e.XA (circTrace (ccRD w e.g.q.n))))) = _
  simp only [ht]
  rw [bind_map_some]; rfl
noncomputable def mTE (e : EG w) (mem : Mem w) : Mem w :=
  merge e.XA e.SpX mem (writeRecs (view e.XA e.SpX mem) 0
    (readRecs w 3 e.NT 0 (view e.XA e.SpX mem) ∘
      σTC w e.NT (mks (readRecs w 3 e.NT 0 (view e.XA e.SpX mem)))))
noncomputable def Λ340 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (Λ350 e (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccTC w e.NT).length))
    (cn + KTE e) (mTE e mem)).map (addT (relT e.XA (circTrace (ccTC w e.NT))))
include hc he in
theorem t340 (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hz : ZX e mem)
    (hb : cn + K340 e ≤ e.g.C) :
    (gM P dn Cm Sm ctl0).run O (F340 e) (sA r 340 cn) mem = (Λ340 e r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 340 cn (by norm_num)
  have hsel : selE e (sA r 340 cn) = none := by simp [selE, hpc]
  have hpc1 := aS_pcv hw (ext r (fun _ => Word.zero w : Regs w 960)) 341 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  unfold K340 at hb
  have ht := t350 (Cm := Cm) (Sm := Sm) O e hc he (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccTC w e.NT).length))
    (cn + KTE e) (mTE e mem) (by omega)
  have ee := compPh (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O)
    (hP := hc.hP) (cl := e.cTE) (hC := he.hC) (n := e.NT) (hn := he.hNT) (hw := hw) (hM := rfl)
    (hlen := he.hlT) (hSp := he.hSpT) (pc := 340) (pc1 := 341) (pc2 := 350) (hret := fun _ => rfl)
    (r0 := r) (q := 0) (f := Word.zero w) (k := Word.zero w)
    (b := Word.zero w) (c := Word.zero w) (cn := cn) (hcn := by have := he.hC; omega)
    (f2 := F350 e) (mem := mem) (hz := fun a h1 h2 => hz a h1 (by have := he.hSpT; omega))
    (hPr := by rw [hc.sel _ (by rw [← sA_eq, hpc] <;> omega) (by rw [← sA_eq, hpc] <;> omega)]; exact hsel)
    (hc := by
      rw [← sA_eq, hc.ctl _ (by rw [hpc] <;> omega) (by rw [hpc] <;> omega) hsel]
      simp [ctlE, hpc, entO])
    (hD := dn_of_pcv _ (by rw [hpc1]; norm_num))
    (hPs := by rw [hc.sel _ (by omega) (by omega)]; simp [selE, hpc1])
    (hbud := by show cn + 2 * (ccTC w e.NT).cost ≤ e.g.C; unfold KTE at hb; omega)
    (hnf := by
      show none ∉ ((gM P dn Cm Sm ctl0).run O (F350 e)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccTC w e.NT).length)) 350
          (cn + KTE e)) (mTE e mem)).support
      rw [ht]; exact none_nmem_map_some _)
  rw [show aS r 340 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 340 cn
    from rfl] at ee
  rw [F340, ee]
  show ((gM P dn Cm Sm ctl0).run O (F350 e)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccTC w e.NT).length)) 350
          (cn + KTE e)) (mTE e mem)).map
      (Machine.appendOut (relT e.XA (circTrace (ccTC w e.NT)))) = _
  rw [ht, map_appendOut_some]; rfl
noncomputable def mAs (e : EG w) (mem : Mem w) : Mem w :=
  merge e.g.q.binA e.SpA mem
    (Canon.cnOut (e.XA - e.g.q.binA) e.NT (cpOut e.srcA e.dstA e.NA (view e.g.q.binA e.SpA mem)))
theorem mAs_frame (e : EG w) (he : EGOK e) (mem : Mem w) (a : ℕ)
    (ha : ∀ i < e.NA, e.g.q.binA + e.dstA i ≠ a) (hb : ¬ (e.XA ≤ a ∧ a < e.XA + 3 * e.NT)) :
    mAs e mem a = mem a := by
  have := he.hbX
  unfold mAs merge
  split_ifs with h
  · rw [Canon.cnOut_other _ _ _ _ (by omega),
      cpOut_other _ _ _ _ _ (fun i hi he => ha i hi (by omega))]
    simp only [view]; rw [if_pos (by omega)]; congr 1; omega
  · rfl
theorem cAK_cost (e : EG w) : OblivCircuit.Circuit.cost e.cAK = 2 * e.NA + 3 * e.NT :=
  Canon.cpK_cost _ _ _ _ _ _
theorem cAK_length (e : EG w) : e.cAK.length = e.NA + e.NT := Canon.cpK_length _ _ _ _ _ _
noncomputable def Λ330 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (Λ340 e (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (e.NA + e.NT)))
    (cn + 2 * (2 * e.NA + 3 * e.NT)) (mAs e mem)).map
    (addT (relT e.g.q.binA (circTrace e.cAK)))
include hc he in
theorem t330 (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hz : ZX e mem)
    (hb : cn + K330 e ≤ e.g.C) :
    (gM P dn Cm Sm ctl0).run O (F330 e) (sA r 330 cn) mem = (Λ330 e r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 330 cn (by norm_num)
  have hsel : selE e (sA r 330 cn) = none := by simp [selE, hpc]
  have hpc1 := aS_pcv hw (ext r (fun _ => Word.zero w : Regs w 960)) 331 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  unfold K330 at hb
  have hz' : ZX e (mAs e mem) := by
    intro a h1 h2
    rw [mAs_frame e he _ _ (fun i hi => by have := he.hdA i hi; omega) (by omega)]
    exact hz a h1 h2
  have ht := t340 (Cm := Cm) (Sm := Sm) O e hc he
    (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (e.NA + e.NT)))
    (cn + 2 * (2 * e.NA + 3 * e.NT)) _ hz' (by omega)
  have hk : e.cAK.MaxArity 512 := fun g hg =>
    (Canon.cpK_arity _ _ _ _ _ _ g hg).trans (by norm_num)
  have hm : e.cAK.MaxSample (2 ^ w) := Canon.cpK_sample _ _ _ _ _ _
  have h2k : ∀ g ∈ e.cAK, 2 * g.k + 2 < 2 ^ w := fun g hg => by
    have := Canon.cpK_arity _ _ _ _ _ _ g hg
    have : 2 ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have hadr : ∀ g ∈ e.cAK, ∀ i, g.addr i < e.cA.Sp :=
    Canon.cpK_addr _ _ _ _ _ _ _ he.hsdA (by show _ ≤ e.SpA; have := he.hXS; omega)
  have hrun : ∀ t, OblivCircuit.Circuit.run e.cAK t (view e.cA.base e.cA.Sp mem) =
      Canon.cnOut (e.XA - e.g.q.binA) e.NT (cpOut e.srcA e.dstA e.NA (view e.g.q.binA e.SpA mem)) :=
    fun t => Canon.cpK_run_eq _ _ _ _ _ _ he.hdsA he.hinjA t _
  have ee := circPh (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O)
    (hP := hc.hP) (cl := e.cA) (hC := he.hC) (cc := e.cAK) (hM := rfl)
    (hlen := by rw [cAK_length]; exact he.hNAT)
    (hk := hk) (hm := hm) (h2k := h2k) (hadr := hadr) (pc := 330) (pc1 := 331) (pc2 := 340)
    (hret := fun _ => rfl) (r0 := r) (q := 0) (f := Word.zero w) (k := Word.zero w)
    (b := Word.zero w) (c := Word.zero w) (cn := cn) (hcn := by have := he.hC; omega)
    (f2 := F340 e) (mem := mem)
    (hPr := by rw [hc.sel _ (by rw [← sA_eq, hpc] <;> omega) (by rw [← sA_eq, hpc] <;> omega)]; exact hsel)
    (hc := by
      rw [← sA_eq, hc.ctl _ (by rw [hpc] <;> omega) (by rw [hpc] <;> omega) hsel]
      simp [ctlE, hpc, entO])
    (hD := dn_of_pcv _ (by rw [hpc1]; norm_num))
    (hPs := by rw [hc.sel _ (by omega) (by omega)]; simp [selE, hpc1])
    (hbud := by rw [cAK_cost]; show cn + 2 * (2 * e.NA + 3 * e.NT) ≤ e.g.C; omega)
    (hnf := fun t => by
      rw [hrun t, cAK_cost, cAK_length]
      show none ∉ ((gM P dn Cm Sm ctl0).run O (F340 e)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (e.NA + e.NT))) 340
          (cn + 2 * (2 * e.NA + 3 * e.NT))) (mAs e mem)).support
      rw [ht]; exact none_nmem_map_some _)
  rw [show aS r 330 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 330 cn
    from rfl] at ee
  rw [cAK_cost, cAK_length] at ee
  rw [F330, ee]
  simp_rw [hrun]
  rw [PMF.bind_const]
  show ((gM P dn Cm Sm ctl0).run O (F340 e)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (e.NA + e.NT))) 340
          (cn + 2 * (2 * e.NA + 3 * e.NT))) (mAs e mem)).map
      (Machine.appendOut (relT e.g.q.binA (circTrace e.cAK))) = _
  rw [ht, map_appendOut_some]; rfl
noncomputable def Λ320 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (nfLaw dRes (runCE O e mem)).bind fun x =>
    (Λ330 e (ext r x.1) (cn + x.2.2.length) (merge e.g.bC e.g.SpC mem x.2.1)).map
      (addT (relT e.g.bC x.2.2))
include hc he in
theorem t320 (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hz : ZX e mem) (hG : G320 O e cn mem) :
    (gM P dn Cm Sm ctl0).run O (F320 e) (sA r 320 cn) mem = (Λ320 O e r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 320 cn (by norm_num)
  have hsel : selE e (sA r 320 cn) = none := by simp [selE, hpc]
  have hpc1 := aS_pcv hw (ext r We) 321 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  have ht : ∀ x : Res w, some x ∈ (runCE O e mem).support →
      (gM P dn Cm Sm ctl0).run O (F330 e) (sA (ext r x.1) 330 (cn + x.2.2.length))
        (merge e.g.bC e.g.SpC mem x.2.1) =
      (Λ330 e (ext r x.1) (cn + x.2.2.length) (merge e.g.bC e.g.SpC mem x.2.1)).map some :=
    fun x hx => t330 (Cm := Cm) (Sm := Sm) O e hc he _ _ _ (zx_merge e _ _ he.hXA _ _ hz)
      (by have := (hG.2 x hx).2; omega)
  have ee := buildPh (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O)
    (hP := hc.hP) (cl := e.cCE) (hC := he.hC) (pc := 320) (pc1 := 321) (pc2 := 330)
    (hret := fun _ => rfl) (W := We) (r0 := r) (q := 0) (f := Word.zero w) (k := Word.zero w)
    (b := Word.zero w) (c := Word.zero w) (cn := cn) (hcn := by
      have := he.hC; have h1 := hG.1
      obtain ⟨o, ho⟩ := (runCE O e mem).support_nonempty
      cases o with
      | none => exact absurd ho h1
      | some x => have := (hG.2 x ho).2; omega)
    (fu := e.fuCe) (f2 := F330 e) (mem := mem)
    (hPr := by rw [hc.sel _ (by rw [← sA_eq, hpc] <;> omega) (by rw [← sA_eq, hpc] <;> omega)]; exact hsel)
    (hc := by
      rw [← sA_eq, hc.ctl _ (by rw [hpc] <;> omega) (by rw [hpc] <;> omega) hsel]
      simp [ctlE, hpc, entO])
    (hD := dn_of_pcv _ (by rw [hpc1]; norm_num))
    (hPs := by rw [hc.sel _ (by omega) (by omega)]; simp [selE, hpc1])
    (hin := hG.1)
    (hg := fun x hx => ⟨(hG.2 x hx).1, by show cn + x.2.2.length ≤ e.g.C; have := (hG.2 x hx).2; omega,
      by
        show none ∉ ((gM P dn Cm Sm ctl0).run O (F330 e) (sA (ext r x.1) 330 (cn + x.2.2.length))
          (merge e.g.bC e.g.SpC mem x.2.1)).support
        rw [ht x hx]; exact none_nmem_map_some _⟩)
  rw [show aS r 320 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 320 cn
    from rfl] at ee
  rw [F320, ee]
  show ((nfLaw dRes (runCE O e mem)).bind fun x =>
      ((gM P dn Cm Sm ctl0).run O (F330 e) (sA (ext r x.1) 330 (cn + x.2.2.length))
        (merge e.g.bC e.g.SpC mem x.2.1)).map (Machine.appendOut (relT e.g.bC x.2.2))) = _
  rw [CombX.Samp.bcs _ _ (fun x => ((Λ330 e (ext r x.1) (cn + x.2.2.length)
      (merge e.g.bC e.g.SpC mem x.2.1)).map some).map (Machine.appendOut (relT e.g.bC x.2.2)))
    (fun x hx => by rw [ht x (mem_nfLaw dRes _ hG.1 x hx)])]
  rw [bind_map_some]; rfl
noncomputable def Λ310 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (loopLaw (κB e.qBE O mem) (τB e.qBE) e.g.q.B []).bind fun p =>
    (Λ320 O e (baseB r p.1) (cnB cn p.1) (memF e.qBE 0 mem p.1)).map (addT p.2)
theorem memF_frame_hi (q : BLP w) (a : ℕ) :
    ∀ (h : List (Res w)) (k : ℕ) (mem : Mem w), q.bA + q.st * (k + h.length) ≤ a →
      memF q k mem h a = mem a := by
  intro h
  induction h with
  | nil => intro k mem _; rfl
  | cons x h ih =>
    intro k mem ha
    simp only [memF]
    rw [ih (k + 1) _ (by simp only [List.length_cons] at ha; rw [show k + 1 + h.length =
      k + (h.length + 1) by ring]; exact ha)]
    unfold merge
    rw [if_neg]
    intro hc
    have : q.st * (k + 1) ≤ q.st * (k + (h.length + 1)) := Nat.mul_le_mul_left _ (by omega)
    simp only [List.length_cons] at ha
    rw [Nat.mul_succ] at this
    omega
include hc he in
theorem t310 (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hz : ZX e mem) (hG : G310 O e cn mem) :
    (gM P dn Cm Sm ctl0).run O (F310 e) (sA r 310 cn) mem = (Λ310 O e r cn mem).map some := by
  have hw := hc.hw
  obtain ⟨⟨R, hR0, hRin⟩, hfin⟩ := hG
  have hlay : e.g.q.binA + e.g.q.st * e.g.q.B ≤ e.XA := by
    have := ovA_bC e.g; have := he.hXA; simp only [RL.ovA, RL.scr] at *; omega
  have ht : ∀ p ∈ (loopLaw (κB e.qBE O mem) (τB e.qBE) e.g.q.B []).support,
      (gM P dn Cm Sm ctl0).run O (F320 e) (exB e.qBE r cn mem p.1).1 (exB e.qBE r cn mem p.1).2 =
      (Λ320 O e (baseB r p.1) (cnB cn p.1) (memF e.qBE 0 mem p.1)).map some := by
    intro p hp
    have hL : p.1.length = e.g.q.B := by rw [loopLaw_length _ _ _ _ p hp]; simp
    show (gM P dn Cm Sm ctl0).run O (F320 e) (sA (baseB r p.1) 320 (cnB cn p.1))
      (memF e.qBE 0 mem p.1) = _
    exact t320 (Cm := Cm) (Sm := Sm) O e hc he _ _ _
      (fun a h1 h2 => by
        rw [memF_frame_hi e.qBE (e.XA + a) p.1 0 mem
          (by show e.g.q.binA + e.g.q.st * (0 + p.1.length) ≤ e.XA + a; rw [hL, Nat.zero_add]; omega)]
        exact hz a h1 h2)
      (hfin p hp).2
  have ee := binLoop (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O) (q := e.qBE)
    (hw := hw) (hpc := by simp only [EG.qBE]; norm_num) (hP := hc.hP)
    (hD := fun s h => dn_of_pcv s h)
    (hph := fun s hs => by
      simp only [EG.qBE] at hs
      have hs1 : 300 ≤ pcv s := by rcases hs with h | h <;> omega
      have hs2 : pcv s ≤ 370 := by rcases hs with h | h <;> omega
      have hsel : selE e s = none := by rcases hs with h | h <;> simp [selE, h]
      refine ⟨by rw [hc.sel s hs1 hs2, hsel], ?_⟩
      rw [hc.ctl s hs1 hs2 hsel]; rcases hs with h | h <;> simp [ctlE, h])
    (hsel := fun s hs hb => by
      simp only [EG.qBE] at hs; rw [hc.sel s (by omega) (by omega)]
      simp [selE, hs, show (s iR).val < e.g.q.B from hb])
    (hBw := he.hBw) (hCw := he.hC) (r0 := r) (c0 := cn) (m := mem) (R := R) (hRin := hRin)
    (hR0 := hR0) (F := F320 e)
    (hfin := fun p hp => ⟨(hfin p hp).1, by rw [ht p hp]; exact none_nmem_map_some _⟩)
  rw [show aS r e.qBE.p0 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 310 cn
    from rfl] at ee
  rw [F310, ee, CombX.Samp.bcs _ _ (fun p => ((Λ320 O e (baseB r p.1) (cnB cn p.1)
      (memF e.qBE 0 mem p.1)).map some).map (Machine.appendOut p.2)) (fun p hp => by rw [ht p hp])]
  rw [bind_map_some]; rfl
noncomputable def Λ300 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (nfLaw dRes (runPE O e mem)).bind fun x =>
    (Λ310 O e (ext r x.1) (cn + x.2.2.length) (merge e.g.q.ovA e.g.SpP mem x.2.1)).map
      (addT (relT e.g.q.ovA x.2.2))
include hc he in
theorem t300 (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hz : ZX e mem) (hG : G300 O e cn mem) :
    (gM P dn Cm Sm ctl0).run O (F300 e) (sA r 300 cn) mem = (Λ300 O e r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 300 cn (by norm_num)
  have hsel : selE e (sA r 300 cn) = none := by simp [selE, hpc]
  have hpc1 := aS_pcv hw (ext r We) 301 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  have hlay : e.g.q.ovA + e.g.SpP ≤ e.XA := by
    have := he.hXA; simp only [BG.bC] at this; omega
  have ht : ∀ x : Res w, some x ∈ (runPE O e mem).support →
      (gM P dn Cm Sm ctl0).run O (F310 e) (sA (ext r x.1) 310 (cn + x.2.2.length))
        (merge e.g.q.ovA e.g.SpP mem x.2.1) =
      (Λ310 O e (ext r x.1) (cn + x.2.2.length) (merge e.g.q.ovA e.g.SpP mem x.2.1)).map some :=
    fun x hx => t310 (Cm := Cm) (Sm := Sm) O e hc he _ _ _ (zx_merge e _ _ hlay _ _ hz) (hG.2 x hx).2.2
  have ee := buildPh (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O)
    (hP := hc.hP) (cl := e.cPE) (hC := he.hC) (pc := 300) (pc1 := 301) (pc2 := 310)
    (hret := fun _ => rfl) (W := We) (r0 := r) (q := 0) (f := Word.zero w) (k := Word.zero w)
    (b := Word.zero w) (c := Word.zero w) (cn := cn) (hcn := by
      have := he.hC; have h1 := hG.1
      obtain ⟨o, ho⟩ := (runPE O e mem).support_nonempty
      cases o with
      | none => exact absurd ho h1
      | some x => have := (hG.2 x ho).2.1; omega)
    (fu := e.fuPe) (f2 := F310 e) (mem := mem)
    (hPr := by rw [hc.sel _ (by rw [← sA_eq, hpc] <;> omega) (by rw [← sA_eq, hpc] <;> omega)]; exact hsel)
    (hc := by
      rw [← sA_eq, hc.ctl _ (by rw [hpc] <;> omega) (by rw [hpc] <;> omega) hsel]
      simp [ctlE, hpc, entO])
    (hD := dn_of_pcv _ (by rw [hpc1]; norm_num))
    (hPs := by rw [hc.sel _ (by omega) (by omega)]; simp [selE, hpc1])
    (hin := hG.1)
    (hg := fun x hx => ⟨(hG.2 x hx).1, (hG.2 x hx).2.1,
      by
        show none ∉ ((gM P dn Cm Sm ctl0).run O (F310 e) (sA (ext r x.1) 310 (cn + x.2.2.length))
          (merge e.g.q.ovA e.g.SpP mem x.2.1)).support
        rw [ht x hx]; exact none_nmem_map_some _⟩)
  rw [show aS r 300 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 300 cn
    from rfl] at ee
  rw [F300, ee]
  show ((nfLaw dRes (runPE O e mem)).bind fun x =>
      ((gM P dn Cm Sm ctl0).run O (F310 e) (sA (ext r x.1) 310 (cn + x.2.2.length))
        (merge e.g.q.ovA e.g.SpP mem x.2.1)).map (Machine.appendOut (relT e.g.q.ovA x.2.2))) = _
  rw [CombX.Samp.bcs _ _ (fun x => ((Λ310 O e (ext r x.1) (cn + x.2.2.length)
      (merge e.g.q.ovA e.g.SpP mem x.2.1)).map some).map (Machine.appendOut (relT e.g.q.ovA x.2.2)))
    (fun x hx => by rw [ht x (mem_nfLaw dRes _ hG.1 x hx)])]
  rw [bind_map_some]; rfl
include hc in
theorem tE0 (s0 : Regs w 990) (hs0 : pcv s0 = 0) (hd : dn s0 = false)
    (hcmd : s0 0 = wd w 2) (F : ℕ) (mem0 : Mem w) :
    (gM P dn Cm Sm ctl0).run O (1 + F) s0 mem0 =
      (gM P dn Cm Sm ctl0).run O F (sA s0 300 (cnt s0)) mem0 := by
  have hw := hc.hw
  have h := hc.entry s0 hs0 hd hcmd
  have hst : (gM P dn Cm Sm ctl0).step s0 = .sample 1 Nat.one_pos (fun _ => sA s0 300 (cnt s0)) := by
    rw [gstep _ h.1, h.2]
    have hd' : dn (setT s0 300 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w)) = false :=
      dn_of_pcv _ (by
        have := aS_pcv hw s0 300 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) 0
          (by norm_num)
        rw [aS, pcv_setCnt] at this; rw [this]; norm_num)
    simp only [guardOp, fixS, hd', sA, aS]; rfl
  rw [add_comm, run_succ_skip _ _ _ _ _ hst]
include hc he in
theorem extract_eq (s0 : Regs w 990) (hs0 : pcv s0 = 0) (hd : dn s0 = false)
    (hcmd : s0 0 = wd w 2) (mem0 : Mem w) (hz : ZX e mem0) (hG : G300 O e (cnt s0) mem0) :
    (gM P dn Cm Sm ctl0).run O (1 + F300 e) s0 mem0 = (Λ300 O e s0 (cnt s0) mem0).map some := by
  rw [tE0 (Cm := Cm) (Sm := Sm) O e hc s0 hs0 hd hcmd, t300 (Cm := Cm) (Sm := Sm) O e hc he _ _ _ hz hG]
end tails
end CombX.ExtG
end
section
set_option autoImplicit false
namespace CombX.LkB
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.BuildG
variable {w : ℕ}
theorem mem_map_addT (t : Trace) (μ : PMF (R3 w)) (y : R3 w) (hy : y ∈ (μ.map (addT t)).support) :
    ∃ x ∈ μ.support, y = addT t x := by
  rw [PMF.support_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, hx, rfl⟩
theorem loopLaw_inv {α : Type} (κ : List α → PMF α) (τ : List α → α → Trace) (Q : List α → Prop)
    (N : ℕ) (hQ : ∀ h x, Q h → h.length < N → x ∈ (κ h).support → Q (h ++ [x])) :
    ∀ k h p, h.length + k ≤ N → Q h → p ∈ (loopLaw κ τ k h).support → Q p.1 := by
  intro k
  induction k with
  | zero => intro h p _ hh hp; simp [loopLaw] at hp; subst hp; exact hh
  | succ k ih =>
    intro h p hN hh hp
    simp only [loopLaw, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hp
    obtain ⟨x, hx, q, hq, rfl⟩ := hp
    exact ih _ q (by simp; omega) (hQ h x hh (by omega) hx) hq
section dec
variable (O : Oracle w) (g : BG w) (hg : BGOK g)
theorem bins_ovA (g : BG w) : g.q.binA + g.q.st * g.q.B ≤ g.q.ovA := by
  simp only [RL.ovA, RL.scr]; omega
end dec
end CombX.LkB
end
section
set_option autoImplicit false
namespace CombX.SubIn
open OblivRAM OblivHT CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn PerfORAM
open OblivCircuit (Rec readRecs)
variable {w : ℕ}
theorem view_withBins (q : RDP) (hst : 3 * q.μ ≤ q.st) (m : Mem w) (y : ℕ → Fin q.μ → Rec w 3)
    (j : ℕ) (hj : j < q.B) : view (bb q j) q.st (withBins q m y) = regOf q m j (y j) :=
  view_setRegs q m _ q.B j hj (fun a ha => regOf_hi q m j (y j) hst a ha)
theorem regOf_loadArr (q : RDP) (m : Mem w) (j : ℕ) (X : Fin q.μ → Elem w)
    (hz : ∀ a, 3 * q.μ ≤ a → a < q.st → m (bb q j + a) = Word.zero w) :
    regOf q m j (fun s => encElem (X s)) = loadArr X := by
  funext a
  unfold regOf
  by_cases ha : a < 3 * q.μ
  · obtain ⟨s, i, rfl⟩ : ∃ (s : Fin q.μ) (i : Fin 3), a = 0 + 3 * s.val + i.val :=
      ⟨⟨a / 3, by omega⟩, ⟨a % 3, by omega⟩, by simp only [zero_add]; omega⟩
    rw [writeRecs_apply_in, zero_add]
    have := loadArr_rec X s.val i.val s.2 i.2
    rw [this]
  · rw [writeRecs_apply_out _ _ _ _ (Or.inr (by omega))]
    unfold view loadArr
    rw [dif_neg ha]
    split_ifs with h
    · exact hz a (by omega) h
    · rfl
section real
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ) (ht : t.length = g.q.B)
include ht in
theorem pre_bzero (π : Equiv.Perm (Fin g.q.n)) (j : ℕ) (hj : j < g.q.B) (a : ℕ)
    (ha1 : 3 * g.q.μ ≤ a) (ha2 : a < g.q.st) (hW : 3 * g.q.n ≤ g.q.W0) :
    mTJ g β J π t (g.q.binA + g.q.st * j + a) = Word.zero w := by
  have hlt := bin_lt g.q j a hj ha2
  show mT g (mRt g.q β (loadArr (J ∘ ⇑π)) t) (g.q.binA + g.q.st * j + a) = Word.zero w
  rw [mT_lo g _ _ (by simp only [RL.ovA]; omega), m1_bscr β g _ t ht j a hj ha1 ha2]
  unfold loadArr
  rw [dif_neg (by simp only [RL.binA]; omega)]
include hg ht in
theorem mC_bzero (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (j : ℕ) (hj : j < g.q.B) (a : ℕ)
    (ha1 : 3 * g.q.μ ≤ a) (ha2 : a < g.q.st) :
    mC g β hβ J t Ro (bb g.qRD j + a) = Word.zero w := by
  have hW := hW3 g hg
  unfold mC Zm CombX.Junk.ovJ
  have hb : 3 * g.q.n ≤ g.q.binA := by simp only [RL.binA]; omega
  have e : bb g.qRD j + a = g.q.binA + g.q.st * j + a := rfl
  rw [e, if_neg (by omega)]
  exact pre_bzero g β J t ht _ j hj a ha1 ha2 hW
include hg ht in
theorem bin_view (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ)
    (ϖ : Fin g.qRD.B → Equiv.Perm (Fin g.qRD.μ)) (j : ℕ) (hj : j < g.q.B) :
    view (bb g.qRD j) g.qRD.st (withBins g.qRD (mC g β hβ J t Ro) fun j =>
        if hj : j < g.qRD.B then xN Ro J j ∘ ⇑(ϖ ⟨j, hj⟩) else xN Ro J j) =
      loadArr (Xb g J Ro ⟨j, hj⟩ ∘ ⇑(ϖ ⟨j, hj⟩)) := by
  have hst : 3 * g.qRD.μ ≤ g.qRD.st := by
    exact hg.hst
  rw [view_withBins g.qRD hst _ _ j hj]
  have hj' : j < g.qRD.B := hj
  simp only [dif_pos hj']
  have e : xN Ro J j ∘ ⇑(ϖ ⟨j, hj'⟩) = fun s => encElem ((Xb g J Ro ⟨j, hj⟩ ∘ ⇑(ϖ ⟨j, hj'⟩)) s) := by
    funext s
    simp only [xN, dif_pos hj]
    rfl
  rw [e]
  exact regOf_loadArr g.qRD _ j _ (fun a h1 h2 => mC_bzero g hg β hβ J t ht Ro j hj a h1 h2)
end real
theorem view_withBins_hi (q : RDP) (m : Mem w) (y : ℕ → Fin q.μ → Rec w 3) (b Sp : ℕ)
    (hb : q.binA + q.st * q.B ≤ b) : view b Sp (withBins q m y) = view b Sp m := by
  funext a
  unfold view
  split_ifs
  · unfold withBins
    refine setRegs_out q m _ q.B _ fun j hj => Or.inr ?_
    have : q.st * (j + 1) ≤ q.st * q.B := Nat.mul_le_mul_left _ hj
    rw [Nat.mul_add, Nat.mul_one] at this
    simp only [bb]; omega
  · rfl
section real2
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ) (ht : t.length = g.q.B) (hK : ∀ x ∈ t, x < 2 ^ w)
include hg ht hK hβ in
theorem pile_view_latent (hw : 1 ≤ w)
    (hG : ∀ j < g.q.B, Lf t j ≤ CombX.RouteA.cntL β g.q.n j ∧ Lf t j ≤ g.q.μ)
    (hs : t.sum = g.q.nK) (π : Equiv.Perm (Fin g.q.n)) (y : ℕ → Fin g.qRD.μ → Rec w 3) :
    view g.q.ovA g.SpP (withBins g.qRD (mC g β hβ J t (RoJ g β hβ π t)) y) =
      loadArr (pileI (g.q.n - g.q.nK) (Nat.sub_le _ _) (ovE g.q.μ (Lf t) β (J ∘ ⇑π))) := by
  have hov : g.qRD.binA + g.qRD.st * g.qRD.B ≤ g.q.ovA := CombX.LkB.bins_ovA g
  rw [view_withBins_hi g.qRD _ y _ _ hov, ← view_withBins_hi g.qRD _ (xN (RoJ g β hβ π t) J) _ _ hov,
    mC_eq g hg β hβ J t ht hK π]
  have hW := hW3 g hg
  have e : view g.q.ovA g.SpP (Zm g (mTJ g β J π t)) = view g.q.ovA g.SpP (mTJ g β J π t) := by
    funext a; unfold view Zm CombX.Junk.ovJ
    split_ifs with h1 h2 <;> first | rfl | (exfalso; simp only [RL.ovA, RL.scr, RL.binA] at h2; omega)
  rw [e, ← pre_pile g hg β hβ J π t ht hK hw hG hs [] (Nat.zero_le _)]
  rfl
include hg ht in
theorem bin_kappa (O : Oracle w) (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ)
    (ϖ : Fin g.qRD.B → Equiv.Perm (Fin g.qRD.μ)) (xP : Mem w) (h : List (Res w))
    (hh : h.length < g.q.B) :
    κB g.qBL O (merge g.q.ovA g.SpP (withBins g.qRD (mC g β hβ J t Ro) fun j =>
        if hj : j < g.qRD.B then xN Ro J j ∘ ⇑(ϖ ⟨j, hj⟩) else xN Ro J j) xP) h =
      nfLaw dRes (g.MB.run O g.fuBn Wb (loadArr (Xb g J Ro ⟨h.length, hh⟩ ∘ ⇑(ϖ ⟨h.length, hh⟩)))) := by
  unfold κB
  have hfr : view (g.qBL.bA + g.qBL.st * h.length) g.qBL.st (memF g.qBL 0 (merge g.q.ovA g.SpP
      (withBins g.qRD (mC g β hβ J t Ro) fun j =>
        if hj : j < g.qRD.B then xN Ro J j ∘ ⇑(ϖ ⟨j, hj⟩) else xN Ro J j) xP) h) =
      view (bb g.qRD h.length) g.qRD.st (merge g.q.ovA g.SpP
      (withBins g.qRD (mC g β hβ J t Ro) fun j =>
        if hj : j < g.qRD.B then xN Ro J j ∘ ⇑(ϖ ⟨j, hj⟩) else xN Ro J j) xP) := by
    have eA : g.qBL.bA = g.q.binA := rfl
    have eS : g.qBL.st = g.q.st := rfl
    have eRA : g.qRD.binA = g.q.binA := rfl
    have eRS : g.qRD.st = g.q.st := rfl
    simp only [bb, eA, eS, eRA, eRS]
    funext a; unfold view
    split_ifs
    · exact CombX.ExtG.memF_frame_hi g.qBL _ h 0 _ (by rw [eA, eS, Nat.zero_add]; omega)
    · rfl
  have eRA : g.qRD.binA = g.q.binA := rfl
  have eRS : g.qRD.st = g.q.st := rfl
  rw [hfr, view_merge_disj _ _ _ _ (Or.inl (by
    have := CombX.LkB.bins_ovA g
    have : g.q.st * (h.length + 1) ≤ g.q.st * g.q.B := Nat.mul_le_mul_left _ hh
    rw [Nat.mul_add, Nat.mul_one] at this
    simp only [bb, eRA, eRS]; omega))]
  rw [bin_view g hg β hβ J t ht Ro ϖ h.length hh]
  rfl
end real2
end CombX.SubIn
end
section
set_option autoImplicit false
namespace CombX.LoopPi
open OblivRAM CombX.Loop CombX.PiF
variable {α Y : Type}
theorem loopLaw_congr (κ κ' : List α → PMF α) (τ τ' : List α → α → Trace) :
    ∀ (k : ℕ) (h₁ : List α), (∀ h, h₁.length ≤ h.length → h.length < h₁.length + k →
      κ h = κ' h ∧ τ h = τ' h) → loopLaw κ τ k h₁ = loopLaw κ' τ' k h₁ := by
  intro k
  induction k with
  | zero => intro h₁ _; rfl
  | succ k ih =>
    intro h₁ hag
    simp only [loopLaw]
    rw [(hag h₁ le_rfl (by omega)).1, (hag h₁ le_rfl (by omega)).2]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    rw [ih (h₁ ++ [x]) (fun h hh hh' => hag h (by simp at hh; omega) (by simp at hh'; omega))]
def extF {k : ℕ} (y0 : Y) (ϖ : Fin k → Y) (i : ℕ) : Y := if hi : i < k then ϖ ⟨i, hi⟩ else y0
theorem ext_cons_succ {k : ℕ} (y0 a : Y) (ϖ : Fin k → Y) (i : ℕ) :
    extF y0 (Fin.cons a ϖ : Fin (k + 1) → Y) (i + 1) = extF y0 ϖ i := by
  unfold extF
  by_cases hi : i < k
  · rw [dif_pos (by omega), dif_pos hi]
    exact Fin.cons_succ (α := fun _ => Y) a ϖ ⟨i, hi⟩
  · rw [dif_neg (by omega), dif_neg hi]
theorem ext_cons_zero {k : ℕ} (y0 a : Y) (ϖ : Fin k → Y) :
    extF y0 (Fin.cons a ϖ : Fin (k + 1) → Y) 0 = a := by
  unfold extF; rw [dif_pos (by omega)]; rfl
theorem loop_piF {γ : Type} (y0 : Y) (ν : PMF Y) (K : List α → Y → PMF α)
    (τ : List α → α → Trace) :
    ∀ (k : ℕ) (h₀ : List α) (G : List α × Trace → PMF γ),
      (piF k fun _ => ν).bind (fun ϖ =>
          (loopLaw (fun h => K h (extF y0 ϖ (h.length - h₀.length))) τ k h₀).bind G) =
        (loopLaw (fun h => ν.bind (K h)) τ k h₀).bind G := by
  intro k
  induction k with
  | zero =>
    intro h₀ G
    simp only [piF_zero, PMF.pure_bind, loopLaw]
  | succ k ih =>
    intro h₀ G
    rw [piF_succ, PMF.bind_bind]
    simp only [loopLaw, Nat.sub_self, PMF.bind_map, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun a => ?_)
    simp only [Function.comp_def, ext_cons_zero]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    have e : ∀ ϖ : Fin k → Y,
        loopLaw (fun h => K h (extF y0 (Fin.cons a ϖ : Fin (k + 1) → Y) (h.length - h₀.length))) τ k
          (h₀ ++ [x]) =
        loopLaw (fun h => K h (extF y0 ϖ (h.length - (h₀ ++ [x]).length))) τ k (h₀ ++ [x]) := by
      intro ϖ
      refine loopLaw_congr _ _ _ _ k _ fun h hh _ => ⟨?_, rfl⟩
      simp only [List.length_append, List.length_singleton] at hh ⊢
      have : h.length - h₀.length = (h.length - (h₀.length + 1)) + 1 := by omega
      rw [this, ext_cons_succ]
    simp only [e]
    exact ih (h₀ ++ [x]) (fun p => G (p.1, τ h₀ x ++ p.2))
end CombX.LoopPi
end
section
set_option autoImplicit false
namespace CombX.Junk2
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Junk
variable {w K n : ℕ}
theorem bind_congr_supp {α β : Type*} (μ : PMF α) (f g : α → PMF β)
    (h : ∀ x ∈ μ.support, f x = g x) : μ.bind f = μ.bind g := by
  ext y
  simp only [PMF.bind_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ μ.support
  · rw [h x hx]
  · rw [(PMF.apply_eq_zero_iff μ x).mpr hx]; simp
theorem ovJ_ovJ' (A : ℕ → Prop) (X m m' : Mem w) : ovJ A (ovJ A X m) m' = ovJ A X m' := by
  classical
  funext a; simp only [ovJ]; split_ifs <;> rfl
theorem ovJ_off (A : ℕ → Prop) (X m : Mem w) (a : ℕ) (ha : ¬ A a) : ovJ A X m a = m a := by
  classical
  simp only [ovJ, if_neg ha]
theorem ovJ_self (A : ℕ → Prop) (m₁ m₂ : Mem w) (hag : ∀ a, ¬ A a → m₁ a = m₂ a) :
    ovJ A m₂ m₁ = m₂ := by
  classical
  funext a; simp only [ovJ]; split_ifs with h
  · rfl
  · exact hag a h
noncomputable def pJ (A : ℕ → Prop) (X : Mem w) :
    Option (Regs w K × Mem w × LHist w) → Option (Regs w K × Mem w × LHist w) :=
  Option.map fun x => (x.1, ovJ A X x.2.1, x.2.2)
theorem pJ_ovJ (A : ℕ → Prop) (X m : Mem w) :
    (pJ A (ovJ A X m) : Option (Regs w K × Mem w × LHist w) → _) = pJ A X := by
  funext y; rcases y with _ | ⟨r, m', h⟩
  · rfl
  · simp only [pJ, Option.map_some, ovJ_ovJ']
theorem lookups_junk {m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (A : ℕ → Prop)
    (Q : Regs w K → Mem w → LHist w → Prop)
    (hQ : ∀ r mem h, Q r mem h →
      none ∉ (M.run O fuel (setIn r (lookupCmdX S₁ S₂ (a.next h))) mem).support ∧
      ∀ x, some x ∈ (M.run O fuel (setIn r (lookupCmdX S₁ S₂ (a.next h))) mem).support →
        (∀ e ∈ x.2.2, ¬ A e.2) ∧
        Q x.1 x.2.1 (h ++ [(combAnswer S₁ S₂ (a.next h) (answer x.1), x.2.2)])) :
    ∀ (T : ℕ) (r : Regs w K) (mem₁ mem₂ : Mem w) (h : LHist w), Q r mem₁ h →
      (∀ a, ¬ A a → mem₁ a = mem₂ a) →
      realLookupsX M fuel O a S₁ S₂ T r mem₂ h =
        (realLookupsX M fuel O a S₁ S₂ T r mem₁ h).map (pJ A mem₂) := by
  intro T
  induction T with
  | zero =>
    intro r mem₁ mem₂ h _ hag
    simp only [realLookupsX, PMF.pure_map, pJ, Option.map_some, ovJ_self A mem₁ mem₂ hag]
  | succ T ih =>
    intro r mem₁ mem₂ h hq hag
    obtain ⟨hn, hx⟩ := hQ r mem₁ h hq
    simp only [realLookupsX]
    rw [run_junk_nw M O A fuel _ mem₁ mem₂ hag hn (fun x hx' => (hx x hx').1), PMF.bind_map,
      PMF.map_bind]
    refine bind_congr_supp _ _ _ fun y hy => ?_
    rcases y with _ | ⟨r', m', tr⟩
    · exact absurd hy hn
    · simp only [Function.comp_apply, Option.map_some]
      obtain ⟨-, hq'⟩ := hx _ hy
      rw [ih r' m' (ovJ A mem₂ m') _ hq' (fun a ha => (ovJ_off A mem₂ m' a ha).symm), pJ_ovJ]
theorem readArrAt_congr (A : ℕ → Prop) (base m : ℕ) (hA : ∀ a, base ≤ a → ¬ A a)
    (mem₁ mem₂ : Mem w) (hag : ∀ a, ¬ A a → mem₁ a = mem₂ a) :
    readArrAt base m mem₁ = readArrAt base m mem₂ := by
  funext i
  simp only [readArrAt]
  congr 1; funext j
  exact hag _ (hA _ (by omega))
theorem post_junk (m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (T : ℕ) (A : ℕ → Prop) (hA : ∀ x, 3 * n ≤ x → ¬ A x)
    (r1 : Regs w K) (mem1 mem1' : Mem w) (tb : Trace) (hag : ∀ x, ¬ A x → mem1 x = mem1' x)
    (Q : Regs w K → Mem w → LHist w → Prop)
    (hQ : ∀ r mem h, Q r mem h →
      none ∉ (M.run O fuel (setIn r (lookupCmdX (readArrAt (3 * n) m₁ mem1)
        (readArrAt (3 * n + 3 * m₁) m₂ mem1) (a.next h))) mem).support ∧
      ∀ x, some x ∈ (M.run O fuel (setIn r (lookupCmdX (readArrAt (3 * n) m₁ mem1)
          (readArrAt (3 * n + 3 * m₁) m₂ mem1) (a.next h))) mem).support →
        (∀ e ∈ x.2.2, ¬ A e.2) ∧
        Q x.1 x.2.1 (h ++ [(combAnswer (readArrAt (3 * n) m₁ mem1)
          (readArrAt (3 * n + 3 * m₁) m₂ mem1) (a.next h) (answer x.1), x.2.2)]))
    (hQ0 : Q r1 mem1 [])
    (hE : ∀ x, some x ∈ (realLookupsX M fuel O a (readArrAt (3 * n) m₁ mem1)
        (readArrAt (3 * n + 3 * m₁) m₂ mem1) T r1 mem1 []).support →
      ∀ m', (∀ c, ¬ A c → x.2.1 c = m' c) →
        M.run O fuel (setIn x.1 extractCmd) m' = M.run O fuel (setIn x.1 extractCmd) x.2.1) :
    postB m₁ m₂ M fuel O a T r1 mem1' tb = postB m₁ m₂ M fuel O a T r1 mem1 tb := by
  have hS1 : readArrAt (3 * n) m₁ mem1' = readArrAt (3 * n) m₁ mem1 :=
    (readArrAt_congr A _ _ (fun x hx => hA x hx) mem1 mem1' hag).symm
  have hS2 : readArrAt (3 * n + 3 * m₁) m₂ mem1' = readArrAt (3 * n + 3 * m₁) m₂ mem1 :=
    (readArrAt_congr A _ _ (fun x hx => hA x (by omega)) mem1 mem1' hag).symm
  simp only [postB, hS1, hS2]
  rw [lookups_junk M fuel O a _ _ A Q hQ T r1 mem1 mem1' [] hQ0 hag, PMF.bind_map]
  refine bind_congr_supp _ _ _ fun y hy => ?_
  rcases y with _ | ⟨r2, m2, h⟩
  · rfl
  · simp only [Function.comp_apply, pJ, Option.map_some]
    rw [hE _ hy (ovJ A mem1' m2) (fun x hx => (ovJ_off A mem1' m2 x hx).symm)]
end CombX.Junk2
end
section
set_option autoImplicit false
namespace CombX.BinLat
open OblivRAM OblivHT OblivHT2 CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF PerfORAM
open OblivCircuit (Rec readRecs)
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem memF_agree (q : BLP w) :
    ∀ (h : List (Res w)) (k : ℕ) (m m' : Mem w),
      (∀ a, a < q.bA + q.st * k ∨ q.bA + q.st * (k + h.length) ≤ a → m a = m' a) →
      memF q k m h = memF q k m' h := by
  intro h
  induction h with
  | nil =>
    intro k m m' hag
    funext a
    exact hag a (by
      by_cases ha : a < q.bA + q.st * k
      · left; exact ha
      · right; simp only [List.length_nil, Nat.add_zero]; omega)
  | cons x h ih =>
    intro k m m' hag
    simp only [memF]
    refine ih (k + 1) _ _ fun a ha => ?_
    simp only [merge]
    split_ifs with h1
    · rfl
    · refine hag a ?_
      simp only [List.length_cons]
      have e1 : q.st * (k + 1) = q.st * k + q.st := by ring
      have e2 : q.st * (k + 1 + h.length) = q.st * (k + (h.length + 1)) := by ring_nf
      rcases ha with ha | ha
      · left; omega
      · right; omega
theorem withBins_out (q : RDP) (m : Mem w) (y : ℕ → Fin q.μ → Rec w 3) (a : ℕ)
    (ha : a < q.binA ∨ q.binA + q.st * q.B ≤ a) : withBins q m y a = m a := by
  unfold withBins
  refine setRegs_out q m _ q.B a fun j hj => ?_
  have : q.st * (j + 1) ≤ q.st * q.B := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_add, Nat.mul_one] at this
  simp only [bb]
  rcases ha with ha | ha
  · left; have := Nat.zero_le (q.st * j); omega
  · right; omega
section lat
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ) (ht : t.length = g.q.B)
theorem memL_out (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (xP : Mem w)
    (ϖ ϖ' : Fin g.qRD.B → Equiv.Perm (Fin g.qRD.μ)) (a : ℕ)
    (ha : a < g.q.binA ∨ g.q.binA + g.q.st * g.q.B ≤ a) :
    memL g β hβ J t Ro xP ϖ a = memL g β hβ J t Ro xP ϖ' a := by
  unfold memL merge
  split_ifs
  · rfl
  · rw [withBins_out g.qRD _ _ a ha, withBins_out g.qRD _ _ a ha]
end lat
end CombX.BinLat
end
section
set_option autoImplicit false
namespace CombX.PileLat
open OblivRAM OblivHT OblivHT2 CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat PerfORAM CombX.Wrap SmallX.EmbedR960
open OblivCircuit (Rec readRecs Circuit)
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem lawRD_eq (g : BG w) :
    lawRD g = (piF g.qRD.B fun _ => PMF.uniformOfFintype (Circuit.Tape (ccRD w g.qRD.μ))).map
      fun u => (ofT g.qRD u, tRD g) := by
  unfold lawRD
  rw [loopLaw_unif (fun i => relT (g.qRD.binA + g.qRD.st * i) (circTrace (ccRD w g.qRD.μ)))
    g.qRD.B []]
  rfl
theorem baseRD_ofT (g : BG w) (r : Regs w 990)
    (u : Fin g.qRD.B → Circuit.Tape (ccRD w g.qRD.μ)) : baseRD g.qRD r (ofT g.qRD u) = rB g r := by
  unfold baseRD rB ofT
  by_cases hB : g.qRD.B = 0
  · rw [if_pos hB, if_pos (List.ofFn_eq_nil_iff.mpr hB)]
  · rw [if_neg hB, if_neg (fun h => hB (List.ofFn_eq_nil_iff.mp h))]
section lat
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ) (ht : t.length = g.q.B) (hK : ∀ x ∈ t, x < 2 ^ w)
noncomputable def Yv (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ)
    (ϖ : Fin g.qRD.B → Equiv.Perm (Fin g.qRD.μ)) : ℕ → Fin g.qRD.μ → Rec w 3 :=
  fun j => if hj : j < g.qRD.B then xN Ro J j ∘ ⇑(ϖ ⟨j, hj⟩) else xN Ro J j
end lat
theorem pIn_distinct (g : BG w) (β : ℕ → ℕ) (J : Fin g.q.n → Elem w) (t : List ℕ)
    (π : Equiv.Perm (Fin g.q.n)) (hJ : DistinctKeys J) : DistinctKeys (pIn g β J t π) := by
  have hJπ : DistinctKeys (J ∘ ⇑π) := fun i j k v v' hi hj =>
    π.injective (hJ (π i) (π j) k v v' hi hj)
  exact pileI_distinct _ _ _ (ovE_distinct _ _ _ _ hJπ)
theorem cuckoo_build_law {K n fuel j m s : ℕ} {M : Machine w K}
    {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
    {St : (Fin n → Option (OblivHTSpec.Bins j)) → Finset (Fin n)} {tb te : Trace}
    {LT : OblivHTSpec.Bins j → Trace}
    (S : OblivHTSpec.CuckooSpec M Hk fuel j m s Rep St tb te LT)
    (O : Oracle w) (I : Fin n → Elem w) (hI : DistinctKeys I) (hG : OblivHTSpec.GoodC j s (Hk O) I)
    (d : Regs w K × Mem w × Trace) :
    ∃ μ : PMF (Regs w K × Mem w),
      nfLaw d (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr I)) =
        μ.map (fun x => (x.1, x.2, tb)) ∧
      ∀ x ∈ μ.support, Rep O (OblivHTSpec.dropS (St (OblivHTSpec.hvec (OblivHTSpec.hsh j (Hk O)) I)) I)
          x.1 x.2 ∧
        ∃ A : Fin m → Option (Fin n), (∀ p q i, A p = some i → A q = some i → p = q) ∧
          (∀ i, i ∈ St (OblivHTSpec.hvec (OblivHTSpec.hsh j (Hk O)) I) ↔ ∃ p, A p = some i) ∧
          readArrAt (3 * n) m x.2 = placeArr I A := by
  obtain ⟨μ, h1, h2⟩ := S.build O I 1 hI hG
  refine ⟨μ, ?_, h2⟩
  have e : I ∘ ⇑(1 : Equiv.Perm (Fin n)) = I := rfl
  rw [e] at h1
  rw [h1]
  unfold nfLaw
  rw [PMF.map_comp]
  rfl
end CombX.PileLat
end
section
namespace OblivRAMLib.CuckooHT
open OblivRAM OblivHT OblivRAMLib.TwoChoice OptBins
open OblivCircuit (uprob)
variable {w n : ℕ}
def keyOf : Elem w → Word w
  | some (k, _) => k
  | none => Word.zero w
theorem goodC_bound (hw : 1 ≤ w) {j s : ℕ} (hj : j ≤ w) (hn : 0 < n) (hm : 16 * n ≤ 2 ^ j)
    (I : Fin n → Elem w) (hI : DistinctKeys I) :
    ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure {O | ¬ GoodC j s O I}).toReal ≤
      4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  classical
  have hu := uniform_prob_eq (α := Oracle w) (fun O => ¬ GoodC j s O I)
  rw [hu]
  set R := Finset.univ.filter fun i => I i ≠ none with hR
  set n' := R.card
  let e : Fin n' ≃ R := R.equivFin.symm
  let kt : Fin n' → Word w := fun t => keyOf (I (e t))
  have hreal : ∀ t, ∃ v, I (e t) = some (kt t, v) := by
    intro t
    have := (Finset.mem_filter.mp (e t).2).2
    rcases h : I (e t) with _ | ⟨k, v⟩
    · exact absurd h this
    · exact ⟨v, by simp [kt, h, keyOf]⟩
  have hz : Word.zero w ≠ Word.ofNat w 1 := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
    exact absurd this (by norm_num)
  have hkt : Function.Injective kt := by
    intro t t' h
    obtain ⟨v, hv⟩ := hreal t
    obtain ⟨v', hv'⟩ := hreal t'
    rw [h] at hv
    exact e.injective (Subtype.ext (hI _ _ _ _ _ hv hv'))
  have hinj : Function.Injective (Sum.elim (fun t => hp0 (kt t)) (fun t => hp1 (kt t))) := by
    rintro (x | x) (y | y) hxy
    · have := congrFun hxy 0; simp [hp0] at this; rw [hkt this]
    · have := congrFun hxy 1; simp [hp0, hp1] at this; exact absurd this hz
    · have := congrFun hxy 1; simp [hp0, hp1] at this; exact absurd this.symm hz
    · have := congrFun hxy 0; simp [hp1] at this; rw [hkt this]
  have hnn : n' ≤ n := by
    calc n' ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := by simp
  have hb := oracle_cuckoo_fail_le (s := s) (k := n - n') hj (by omega)
    (by rw [Nat.add_sub_cancel' hnn]; exact hm) _ _ hinj
  rw [Nat.add_sub_cancel' hnn] at hb
  refine le_trans (uprob_mono ?_) hb
  intro O hG hV
  apply hG
  obtain ⟨a, h1, h2, h3⟩ := hV
  refine ⟨fun i => if h : I i ≠ none then a (e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩) else none, ?_, ?_, ?_⟩
  · intro i k v hi
    have hne : I i ≠ none := by rw [hi]; simp
    simp only [dif_pos hne]
    set t := e.symm ⟨i, _⟩
    have het : (e t : Fin n) = i := by simp [t]
    have hk : kt t = k := by simp only [kt, het, hi, keyOf]
    rcases h1 t with h | h | h
    · exact Or.inl h
    · right; left; rw [h]; simp [hsh, hk]
    · right; right; rw [h]; simp [hsh, hk]
  · intro i i' hne heq
    have hi : I i ≠ none := by intro h; apply hne; simp [h]
    have hi' : I i' ≠ none := by intro h; rw [heq] at hne; apply hne; simp [h]
    simp only [dif_pos hi, dif_pos hi'] at hne heq
    have := h2 _ _ hne heq
    have := congrArg (fun t => (e t : Fin n)) this
    simpa using this
  · refine le_trans ?_ h3
    rcases Nat.eq_zero_or_pos n' with h0 | hpos
    · have hRe : R = ∅ := Finset.card_eq_zero.mp h0
      have : (Finset.univ.filter fun i => I i ≠ none ∧
          (if h : I i ≠ none then a (e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
            else none) = none) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro hne
        have : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hRe] at this; simp at this
      rw [this]; simp
    refine Finset.card_le_card_of_injOn
      (fun i => if h : I i ≠ none then e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ else ⟨0, hpos⟩) ?_ ?_
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
      obtain ⟨hne, hnone⟩ := hi
      simp only [dif_pos hne] at hnone
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, dif_pos hne]
      exact hnone
    · intro i hi i' hi' heq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
      simp only [dif_pos hi.1, dif_pos hi'.1] at heq
      have := congrArg (fun t => (e t : Fin n)) heq
      simpa using this
end OblivRAMLib.CuckooHT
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
def GoodH {j : ℕ} (s : ℕ) (F : Word w → Fin (2 ^ j) × Fin (2 ^ j)) (I : Fin n → Elem w) : Prop :=
  ∃ asg : Fin n → Option (Fin (2 ^ j)),
    (∀ i k v, I i = some (k, v) → asg i = none ∨ asg i = some (F k).1 ∨ asg i = some (F k).2) ∧
    (∀ i i', asg i ≠ none → asg i = asg i' → i = i') ∧
    (Finset.univ.filter fun i => I i ≠ none ∧ asg i = none).card ≤ s
theorem goodC_tag_prob (hw : 1 ≤ w) {j s : ℕ} (hj : j ≤ w) (τ b : ℕ) (hb : b + 2 ≤ 2 ^ w)
    (I : Fin n → Elem w) :
    ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure {O | ¬ GoodC j s (O ∘ tagF τ b) I}).toReal =
      ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure {O | ¬ GoodC j s O I}).toReal := by
  have e1 : {O : Oracle w | ¬ GoodC j s (O ∘ tagF τ b) I} =
      hshT j τ b ⁻¹' {F | ¬ GoodH s F I} := rfl
  have e2 : {O : Oracle w | ¬ GoodC j s O I} = hsh j ⁻¹' {F | ¬ GoodH s F I} := rfl
  rw [e1, e2, ← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply,
    hshT_uniform τ b hw hj hb, hsh_uniform hw hj]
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
theorem uniform_prod_bind' {α β ε : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (g : α × β → PMF ε) :
    (PMF.uniformOfFintype (α × β)).bind g =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind fun b => g (a, b) := by
  rw [uniform_prod, PMF.bind_bind]
  congr 1; funext a; rw [PMF.bind_map]; rfl
noncomputable def swapQ (q : Fin n → D) (hq : Function.Injective q) :
    (D → X) × (Fin n → X) ≃ (D → X) × (Fin n → X) where
  toFun x := (updM q x.1 x.2, x.1 ∘ q)
  invFun x := (updM q x.1 x.2, x.1 ∘ q)
  left_inv x := by
    rcases x with ⟨O, v⟩
    simp only [Prod.mk.injEq]
    constructor
    · funext d
      by_cases hd : ∃ p, q p = d
      · obtain ⟨p, rfl⟩ := hd
        rw [updM_q q hq]; rfl
      · simp only [not_exists] at hd
        rw [updM_other q _ _ d hd, updM_other q _ _ d hd]
    · funext p; simp [updM_q q hq]
  right_inv x := by
    rcases x with ⟨O, v⟩
    simp only [Prod.mk.injEq]
    constructor
    · funext d
      by_cases hd : ∃ p, q p = d
      · obtain ⟨p, rfl⟩ := hd
        rw [updM_q q hq]; rfl
      · simp only [not_exists] at hd
        rw [updM_other q _ _ d hd, updM_other q _ _ d hd]
    · funext p; simp [updM_q q hq]
theorem oracle_resample {β : Type} (q : Fin n → D) (hq : Function.Injective q)
    (F : (D → X) → PMF β) :
    (PMF.uniformOfFintype (D → X)).bind F =
      (PMF.uniformOfFintype (Fin n → X)).bind (fun v =>
        (PMF.uniformOfFintype (D → X)).bind (fun O => F (updM q O v))) := by
  have e0 : (PMF.uniformOfFintype (D → X)).bind F =
      (PMF.uniformOfFintype ((D → X) × (Fin n → X))).bind (fun x => F x.1) := by
    rw [uniform_prod_bind']
    congr 1; funext O
    exact (PMF.bind_const _ _).symm
  have e1 : (PMF.uniformOfFintype ((D → X) × (Fin n → X))).bind (fun x => F x.1) =
      (PMF.uniformOfFintype ((D → X) × (Fin n → X))).bind (fun x => F (swapQ q hq x).1) := by
    conv_lhs => rw [← uniform_map_equiv (swapQ q hq), PMF.bind_map]
    rfl
  rw [e0, e1, uniform_prod_bind', PMF.bind_comm]
  rfl
end CombX.Fact0
end
section
set_option autoImplicit false
namespace CombX.BadG
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.Retag
open OblivCircuit (uprob)
variable {w : ℕ}
def splitE {D X : Type} (S : Set D) [DecidablePred (· ∈ S)] :
    (D → X) ≃ ({d // d ∈ S} → X) × ({d // d ∉ S} → X) where
  toFun O := (fun a => O a.1, fun b => O b.1)
  invFun p d := if h : d ∈ S then p.1 ⟨d, h⟩ else p.2 ⟨d, h⟩
  left_inv O := by funext d; by_cases h : d ∈ S <;> simp [h]
  right_inv p := by
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · simp [a.2]
    · simp [b.2]
theorem uprob_prod_le {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (F : α → β → Prop) (ε : ℝ) (h : ∀ b, uprob (fun a => F a b) ≤ ε) :
    uprob (fun x : α × β => F x.1 x.2) ≤ ε := by
  classical
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hb : ∀ b, ((Finset.univ.filter fun a => F a b).card : ℝ) ≤ ε * Fintype.card α := by
    intro b
    have := h b
    rw [OptBinsSol.uprob_eq] at this
    rwa [div_le_iff₀ hα] at this
  rw [OptBinsSol.uprob_eq]
  have hc : (Finset.univ.filter fun x : α × β => F x.1 x.2).card =
      ∑ b : β, (Finset.univ.filter fun a => F a b).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_filter]
  rw [hc, Fintype.card_prod, div_le_iff₀ (by push_cast; positivity)]
  push_cast
  calc (∑ b : β, ((Finset.univ.filter fun a => F a b).card : ℝ))
      ≤ ∑ _b : β, ε * Fintype.card α := Finset.sum_le_sum fun b _ => hb b
    _ = ε * (Fintype.card α * Fintype.card β) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
theorem bad_split {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X] (S : Set D)
    [DecidablePred (· ∈ S)] (Bad : (D → X) → Prop) (ε : ℝ)
    (h : ∀ O : D → X, uprob (fun O' : D → X => Bad (fun d => if d ∈ S then O' d else O d)) ≤ ε) :
    uprob Bad ≤ ε := by
  classical
  set e := splitE (X := X) S
  have hne1 : Nonempty ({d // d ∈ S} → X) := inferInstance
  have hne2 : Nonempty ({d // d ∉ S} → X) := inferInstance
  have e1 : uprob Bad = uprob (fun p : ({d // d ∈ S} → X) × ({d // d ∉ S} → X) => Bad (e.symm p)) := by
    rw [← uprob_equiv e.symm Bad]
  rw [e1]
  refine uprob_prod_le (fun a b => Bad (e.symm (a, b))) ε fun b => ?_
  set O0 : D → X := e.symm (Classical.arbitrary _, b)
  have hO0 : ∀ O' : D → X, (fun d => if d ∈ S then O' d else O0 d) = e.symm ((e O').1, b) := by
    intro O'
    funext d
    by_cases hd : d ∈ S
    · simp [e, splitE, O0, hd]
    · simp [e, splitE, O0, hd]
  have := h O0
  simp only [hO0] at this
  have h2 := uprob_equiv e (fun p => Bad (e.symm (p.1, b)))
  have h3 := uprob_fst (β := {d // d ∉ S} → X) (fun a => Bad (e.symm (a, b)))
  rw [← h3, ← h2]
  exact this
theorem tagF_mem (τ b : ℕ) (x : Fin 3 → Word w) : tagF τ b x ∈ tagS (w := w) τ b := by
  refine ⟨rfl, ?_⟩
  show Word.ofNat w (b + if x 1 = Word.zero w then 0 else 1) = Word.ofNat w b ∨
    Word.ofNat w (b + if x 1 = Word.zero w then 0 else 1) = Word.ofNat w (b + 1)
  split_ifs
  · left; rfl
  · right; rfl
theorem goodC_zero {j s : ℕ} (O : Oracle w) (I : Fin 0 → Elem w) : CuckooHT.GoodC j s O I :=
  ⟨fun _ => none, fun i => i.elim0, fun i => i.elim0, by simp⟩
theorem goodC_tag_bad (hw : 1 ≤ w) {n j s : ℕ} (hj : j ≤ w) (τ b : ℕ) (hb : b + 2 ≤ 2 ^ w)
    (hm : 16 * n ≤ 2 ^ j) (I : Oracle w → Fin n → Elem w)
    (hI : ∀ O O' : Oracle w, (∀ x, x ∉ tagS τ b → O x = O' x) → I O = I O')
    (hD : ∀ O, DistinctKeys (I O)) :
    uprob (fun O : Oracle w => ¬ CuckooHT.GoodC j s (O ∘ tagF τ b) (I O)) ≤
      4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [OptBinsSol.uprob_eq_zero fun O h => h (goodC_zero _ _)]
    simp
  refine bad_split (tagS τ b) _ _ fun O => ?_
  have e : ∀ O' : Oracle w, ((fun d => if d ∈ tagS τ b then O' d else O d) ∘ tagF τ b) =
      O' ∘ tagF τ b := fun O' => funext fun x => by
    simp only [Function.comp_apply, if_pos (tagF_mem τ b x)]
  have e2 : ∀ O' : Oracle w, I (fun d => if d ∈ tagS τ b then O' d else O d) = I O :=
    fun O' => hI _ _ fun x hx => by simp only [if_neg hx]
  simp only [e, e2]
  rw [← uniform_prob_eq, goodC_tag_prob hw hj τ b hb]
  exact CuckooHT.goodC_bound hw hj hn hm (I O) (hD O)
theorem upd_tag {N : ℕ} (τ b : ℕ) (q : Fin N → (Fin 3 → Word w)) (hq : ∀ p, q p ∉ tagS τ b)
    (O : Oracle w) (v : Fin N → Word w) :
    CombX.Fact0.updM q O v ∘ tagF τ b = O ∘ tagF τ b :=
  funext fun x => CombX.Fact0.updM_other q O v _ fun p hp => hq p (hp ▸ tagF_mem τ b x)
theorem goodC_tag_bad_upd (hw : 1 ≤ w) {n j s N : ℕ} (hj : j ≤ w) (τ b : ℕ) (hb : b + 2 ≤ 2 ^ w)
    (hm : 16 * n ≤ 2 ^ j) (q : Fin N → (Fin 3 → Word w)) (hq : ∀ p, q p ∉ tagS τ b)
    (v : Fin N → Word w) (I : Fin n → Elem w) (hD : DistinctKeys I) :
    uprob (fun O : Oracle w => ¬ CuckooHT.GoodC j s (CombX.Fact0.updM q O v ∘ tagF τ b) I) ≤
      4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  simp only [upd_tag τ b q hq]
  exact goodC_tag_bad hw hj τ b hb hm (fun _ => I) (fun _ _ _ => rfl) (fun _ => hD)
open CombX.BuildG CombX.PileLat CombX.SubIn CombX.FictBins CombX.Roles
theorem pile_bad (hw : 1 ≤ w) (g : BG w) (β : ℕ → ℕ) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
    (t : List ℕ) (π : Equiv.Perm (Fin g.q.n)) {j s N : ℕ} (hj : j ≤ w) (τ b : ℕ)
    (hb : b + 2 ≤ 2 ^ w) (hm : 16 * (g.q.n - g.q.nK) ≤ 2 ^ j)
    (q : Fin N → (Fin 3 → Word w)) (hq : ∀ p, q p ∉ tagS τ b) (v : Fin N → Word w) :
    uprob (fun O : Oracle w =>
        ¬ CuckooHT.GoodC j s (CombX.Fact0.updM q O v ∘ tagF τ b) (pIn g β J t π)) ≤
      4 * ((s + 1).factorial : ℝ) / (32 * ((g.q.n - g.q.nK : ℕ) : ℝ)) ^ (s + 1) :=
  goodC_tag_bad_upd hw hj τ b hb hm q hq v _ (pIn_distinct g β J t π hJ)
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
theorem bins_bad (hw : 1 ≤ w) (g : BG w) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
    (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) {j s N : ℕ} (hj : j ≤ w) (τ b : ℕ)
    (hb : b + 2 ≤ 2 ^ w) (hm : 16 * g.q.μ ≤ 2 ^ j)
    (q : Fin N → (Fin 3 → Word w)) (hq : ∀ p, q p ∉ tagS τ b) (v : Fin N → Word w) :
    uprob (fun O : Oracle w => ∃ i : Fin g.q.B,
        ¬ CuckooHT.GoodC j s (CombX.Fact0.updM q O v ∘ tagF τ b) (Xb g J Ro i)) ≤
      g.q.B * (4 * ((s + 1).factorial : ℝ) / (32 * (g.q.μ : ℝ)) ^ (s + 1)) := by
  refine le_trans (OptBinsSol.uprob_exists_le _) ?_
  calc (∑ i : Fin g.q.B, uprob (fun O : Oracle w =>
          ¬ CuckooHT.GoodC j s (CombX.Fact0.updM q O v ∘ tagF τ b) (Xb g J Ro i)))
      ≤ ∑ _i : Fin g.q.B, 4 * ((s + 1).factorial : ℝ) / (32 * (g.q.μ : ℝ)) ^ (s + 1) :=
        Finset.sum_le_sum fun i _ =>
          goodC_tag_bad_upd hw hj τ b hb hm q hq v _ (Xb_distinct g J hJ Ro i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
end CombX.BadG
end
section
set_option autoImplicit false
namespace CombX.CombSIn
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildPh CombX.BuildG CombX.StashPh CombX.SubIn CombX.FictBins CombX.Roles
variable {w : ℕ}
theorem memF_at (q : BLP w) (m : Mem w) :
    ∀ (h : List (Res w)) (j : ℕ) (hj : j < h.length) (a : ℕ), a < q.st →
      memF q 0 m h (q.bA + q.st * j + a) = (h[j]'hj).2.1 a := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro j hj; simp at hj
  | append_singleton h x ih =>
    intro j hj a ha
    rw [memF_snoc, Nat.zero_add]
    have hj' : j < h.length + 1 := by simpa using hj
    unfold merge
    rcases Nat.lt_or_ge j h.length with hjl | hjl
    · have hle : q.st * j + q.st ≤ q.st * h.length := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hjl
      rw [if_neg (by omega), ih j hjl a ha, List.getElem_append_left hjl]
    · have hje : j = h.length := by omega
      subst hje
      have ex : (h ++ [x])[h.length]'hj = x := by simp
      rw [if_pos ⟨by omega, by omega⟩, ex, Nat.add_sub_cancel_left]
theorem cpOut_at (src dst : ℕ → ℕ) (N : ℕ) (V : ℕ → Word w)
    (hinj : ∀ i < N, ∀ j < N, dst i = dst j → i = j) (a : ℕ) (ha : a < N) :
    cpOut src dst N V (dst a) = V (src a) := by
  classical
  unfold cpOut
  have hex : ∃ i, i < N ∧ dst i = dst a := ⟨a, ha, rfl⟩
  rw [dif_pos hex]
  have hs := Nat.find_spec hex
  rw [hinj _ hs.1 a ha hs.2]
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
theorem dstC_inj (cOff N : ℕ) : ∀ i < N, ∀ j < N, dstC cOff i = dstC cOff j → i = j := by
  intro i _ j _ h; unfold dstC at h; omega
theorem srcdst_lt (μ mb st cOff B SpI : ℕ) (hst : 3 * μ + 3 * mb ≤ st) (hcO : st * B ≤ cOff)
    (hSpI : cOff + 3 * (B * mb) ≤ SpI) :
    ∀ i < 3 * (B * mb), srcC μ mb st cOff B i < SpI ∧ dstC cOff i < SpI := by
  intro i hi
  have := srcC_lt μ mb st cOff B hst i hi
  unfold dstC; omega
theorem combS_view (binA cOff SpI SpC μ mb st B : ℕ) (mem : Mem w) (S : Fin B → Fin mb → Elem w)
    (hst : 3 * μ + 3 * mb ≤ st) (hcO : st * B ≤ cOff) (hSpI : cOff + 3 * (B * mb) ≤ SpI)
    (hSpC : 3 * (B * mb) ≤ SpC)
    (hS : ∀ (j : Fin B) (i : Fin mb) (c : Fin 3),
      mem (binA + st * j.val + 3 * μ + 3 * i.val + c.val) = encElem (S j i) c)
    (hz : ∀ a, 3 * (B * mb) ≤ a → a < SpC → mem (binA + cOff + a) = Word.zero w) :
    view (binA + cOff) SpC (mCp (srcC μ mb st cOff B) (dstC cOff) (3 * (B * mb)) binA SpI mem) =
      loadArr (combI S) := by
  funext a
  unfold view loadArr
  by_cases ha : a < 3 * (B * mb)
  · have hmb : 0 < mb := Nat.pos_of_ne_zero fun h => by rw [h] at ha; simp at ha
    rw [if_pos (by omega), dif_pos ha]
    unfold mCp merge
    rw [if_pos (by omega)]
    have e1 : binA + cOff + a - binA = dstC cOff a := by unfold dstC; omega
    rw [e1, cpOut_at _ _ _ _ (dstC_inj cOff _) a ha]
    unfold view
    rw [if_pos (srcdst_lt μ mb st cOff B SpI hst hcO hSpI a ha).1]
    unfold srcC
    rw [if_pos ha]
    set j := a / (3 * mb) with hjd
    set r := a % (3 * mb) with hrd
    have hj : j < B := Nat.div_lt_of_lt_mul (by
      calc a < 3 * (B * mb) := ha
        _ = 3 * mb * B := by ring)
    have hr : r < 3 * mb := Nat.mod_lt _ (by omega)
    have h0 := Nat.div_add_mod a (3 * mb)
    have ha' : a = 3 * (mb * j) + r := by rw [← h0]; ring
    have hi : r / 3 < mb := by omega
    have hS' := hS ⟨j, hj⟩ ⟨r / 3, hi⟩ ⟨r % 3, Nat.mod_lt _ (by norm_num)⟩
    simp only at hS'
    have e2 : binA + (st * j + 3 * μ + r) = binA + st * j + 3 * μ + 3 * (r / 3) + r % 3 := by omega
    rw [e2, hS']
    have e3 : a / 3 = mb * j + r / 3 := by omega
    have e4 : a % 3 = r % 3 := by omega
    unfold combI
    congr 1
    · congr 1
      · apply Fin.ext; simp only
        rw [e3, Nat.add_comm, Nat.add_mul_div_left _ _ hmb, Nat.div_eq_of_lt hi, Nat.zero_add]
      · apply Fin.ext; simp only
        rw [e3, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    · apply Fin.ext; simp only; exact e4.symm
  · rw [dif_neg ha]
    split_ifs with h1
    · rw [mCp_frame _ _ _ _ _ _ _ (fun i hi he => by unfold dstC at he; omega)]
      exact hz a (by omega) h1
    · rfl
theorem bins_hS (q : BLP w) (m : Mem w) (μ mb : ℕ) (hst : 3 * μ + 3 * mb ≤ q.st)
    (h : List (Res w)) (hB : h.length = q.B) (S : Fin q.B → Fin mb → Elem w)
    (hx : ∀ (j : Fin q.B) (i : Fin mb) (c : Fin 3),
      (h[j.val]'(by rw [hB]; exact j.2)).2.1 (3 * μ + 3 * i.val + c.val) = encElem (S j i) c) :
    ∀ (j : Fin q.B) (i : Fin mb) (c : Fin 3),
      memF q 0 m h (q.bA + q.st * j.val + 3 * μ + 3 * i.val + c.val) = encElem (S j i) c := by
  intro j i c
  have e : q.bA + q.st * j.val + 3 * μ + 3 * i.val + c.val =
      q.bA + q.st * j.val + (3 * μ + 3 * i.val + c.val) := by ring
  rw [e, memF_at q m h j.val (by rw [hB]; exact j.2) _ (by have := i.2; have := c.2; omega)]
  exact hx j i c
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
theorem combS_bad (hw : 1 ≤ w) (g : BG w) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
    (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) {Λ : Type} {jB mb jC sC N : ℕ}
    (stp : (Fin g.q.μ → Option (SmallX.Bins jB)) → Λ → Fin mb → Option (Fin g.q.μ))
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
    (l : Fin g.q.B → Λ) (σ : Fin g.q.B → Equiv.Perm (Fin mb))
    (hjC : jC ≤ w) (τB bB τC bC : ℕ) (hbC : bC + 2 ≤ 2 ^ w)
    (hdisj : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hm : 16 * (g.q.B * mb) ≤ 2 ^ jC)
    (q : Fin N → (Fin 3 → Word w)) (hqB : ∀ p, q p ∉ tagS τB bB) (hqC : ∀ p, q p ∉ tagS τC bC)
    (v : Fin N → Word w) :
    uprob (fun O : Oracle w => ¬ CuckooHT.GoodC jC sC (CombX.Fact0.updM q O v ∘ tagF τC bC)
        (combI (fun j => placeArr (Xb g J Ro j)
          (stp (SmallX.hvec (OblivRAMLib.TwoChoice.hsh jB (CombX.Fact0.updM q O v ∘ tagF τB bB))
            (Xb g J Ro j)) (l j) ∘ ⇑(σ j))))) ≤
      4 * ((sC + 1).factorial : ℝ) / (32 * ((g.q.B * mb : ℕ) : ℝ)) ^ (sC + 1) := by
  simp only [upd_tag τC bC q hqC, upd_tag τB bB q hqB]
  refine goodC_tag_bad hw hjC τC bC hbC hm _ (fun O O' hOO => ?_) (fun O => ?_)
  · have e : O ∘ tagF τB bB = O' ∘ tagF τB bB :=
      funext fun x => hOO _ (hdisj _ (tagF_mem τB bB x))
    rw [e]
  · exact combI_distinct g J hJ Ro _ fun j p p' i h1 h2 => (σ j).injective (hstp _ _ _ _ i h1 h2)
end CombX.CombSIn
end
section
set_option autoImplicit false
namespace CombX.JunkB
open OblivRAM OblivHT OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.Ctl CombX.RDLoop CombX.BuildPh CombX.RouteAll CombX.Loop CombX.BuildG CombX.LkB CombX.Look
variable {w : ℕ}
def PT (a0 : ℕ) (t : Trace) : Prop := ∀ e ∈ t, a0 ≤ e.2
theorem PT_nil (a0 : ℕ) : PT a0 [] := fun _ h => absurd h (List.not_mem_nil)
theorem PT_append {a0 : ℕ} {t t' : Trace} (h : PT a0 t) (h' : PT a0 t') : PT a0 (t ++ t') := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h e he
  · exact h' e he
theorem PT_relT (a0 b : ℕ) (hb : a0 ≤ b) (t : Trace) : PT a0 (relT b t) := by
  intro e he
  simp only [relT, List.mem_map] at he
  obtain ⟨e', -, rfl⟩ := he
  simp only; omega
theorem PT_addT {a0 : ℕ} {t : Trace} (x : R3 w) (h : PT a0 t) (hx : PT a0 x.2.2) :
    PT a0 (addT t x).2.2 := PT_append h hx
theorem loopLaw_PT {α : Type} (κ : List α → PMF α) (τ : List α → α → Trace) (a0 : ℕ)
    (hτ : ∀ h x, PT a0 (τ h x)) :
    ∀ k h p, p ∈ (loopLaw κ τ k h).support → PT a0 p.2 := by
  intro k
  induction k with
  | zero => intro h p hp; simp [loopLaw] at hp; subst hp; exact PT_nil a0
  | succ k ih =>
    intro h p hp
    simp only [loopLaw, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hp
    obtain ⟨x, -, q, hq, rfl⟩ := hp
    exact PT_append (hτ h x) (ih _ q hq)
section tails
variable (O : Oracle w) (g : BG w) (hg : BGOK g)
include hg in
theorem n3_W0 : 3 * g.q.n ≤ g.q.W0 := by
  have := hg.hW0; simp only [BG.zA] at this; omega
include hg in
theorem n3_binA : 3 * g.q.n ≤ g.q.binA := by
  have := n3_W0 g hg; simp only [RL.binA]; omega
include hg in
theorem n3_ovA : 3 * g.q.n ≤ g.q.ovA := by
  have := n3_binA g hg; simp only [RL.ovA, RL.scr]; omega
theorem hi240 (r : Regs w 990) (cn : ℕ) (mem : Mem w) :
    ∀ y ∈ (Λ240 r cn mem).support, PT (3 * g.q.n) y.2.2 := by
  intro y hy
  simp only [Λ240, PMF.support_pure, Set.mem_singleton_iff] at hy
  subst hy; exact PT_nil _
theorem hi230 (r : Regs w 990) (cn : ℕ) (mem : Mem w) :
    ∀ y ∈ (Λ230 g r cn mem).support, PT (3 * g.q.n) y.2.2 := by
  intro y hy
  simp only [Λ230, PMF.mem_support_bind_iff] at hy
  obtain ⟨π, -, hy⟩ := hy
  obtain ⟨x, hx, rfl⟩ := mem_map_addT _ _ _ hy
  exact PT_addT x (PT_relT _ _ (by omega) _) (hi240 g _ _ _ x hx)
theorem hi220 (r : Regs w 990) (cn : ℕ) (mem : Mem w) :
    ∀ y ∈ (Λ220 g r cn mem).support, PT (3 * g.q.n) y.2.2 := by
  intro y hy
  simp only [Λ220, PMF.mem_support_bind_iff] at hy
  obtain ⟨π, -, hy⟩ := hy
  obtain ⟨x, hx, rfl⟩ := mem_map_addT _ _ _ hy
  exact PT_addT x (PT_relT _ _ le_rfl _) (hi230 g _ _ _ x hx)
theorem hi200 (r : Regs w 990) (cn : ℕ) (mem : Mem w) :
    ∀ y ∈ (Λ200 g r cn mem).support, PT (3 * g.q.n) y.2.2 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map_addT _ _ _ hy
  exact PT_addT x (PT_relT _ _ le_rfl _) (hi220 g _ _ _ x hx)
include hg in
theorem hi190 (r : Regs w 990) (cn : ℕ) (mem : Mem w) :
    ∀ y ∈ (Λ190 O g r cn mem).support, PT (3 * g.q.n) y.2.2 := by
  intro y hy
  simp only [Λ190, PMF.mem_support_bind_iff] at hy
  obtain ⟨x, -, hy⟩ := hy
  obtain ⟨z, hz, rfl⟩ := mem_map_addT _ _ _ hy
  exact PT_addT z (PT_relT _ _ (by have := n3_ovA g hg; simp only [BG.bC]; omega) _)
    (hi200 g _ _ _ z hz)
include hg in
theorem hi180 (r : Regs w 990) (cn : ℕ) (mem : Mem w) :
    ∀ y ∈ (Λ180 O g r cn mem).support, PT (3 * g.q.n) y.2.2 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map_addT _ _ _ hy
  exact PT_addT x (PT_relT _ _ (n3_binA g hg) _) (hi190 O g hg _ _ _ x hx)
end tails
end CombX.JunkB
end
section
set_option autoImplicit false
namespace CombX.Real140
open OblivRAM OblivHT OblivHT2 CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.Ctl CombX.LkB CombX.Look OblivRAMLib OblivRAMLib.Machine PerfORAM CombX.Wrap SmallX.EmbedR960
open OblivCircuit (Rec readRecs Circuit)
variable {w : ℕ}
theorem view_Zm (g : BG w) (hg : BGOK g) (m : Mem w) :
    view g.q.ovA g.SpP (Zm g m) = view g.q.ovA g.SpP m := by
  funext a
  unfold view Zm CombX.Junk.ovJ
  have := CombX.JunkB.n3_ovA g hg
  simp only
  split_ifs with h1 h2 <;> first | rfl | omega
theorem mT_Zm (g : BG w) (hg : BGOK g) (m : Mem w) : mT g (Zm g m) = Zm g (mT g m) := by
  unfold mT
  rw [view_Zm g hg]
  funext a
  unfold merge Zm CombX.Junk.ovJ
  have := CombX.JunkB.n3_ovA g hg
  simp only
  split_ifs <;> first | rfl | omega
theorem Zm_ag (g : BG w) (m : Mem w) : ∀ a, 3 * g.q.n ≤ a → Zm g m a = m a := by
  intro a ha
  unfold Zm CombX.Junk.ovJ
  rw [if_neg (by omega)]
end CombX.Real140
end
section
set_option autoImplicit false
namespace CombX.SubLaw
open OblivRAM OblivRAMLib OblivRAMLib.Machine
open scoped ENNReal
variable {w K : ℕ}
theorem run_some_mono (M : Machine w K) (O : Oracle w) :
    ∀ (f e : ℕ) (r : Regs w K) (m : Mem w) (y : Regs w K × Mem w × Trace),
      M.run O f r m (some y) ≤ M.run O (f + e) r m (some y) := by
  intro f
  induction f with
  | zero => intro e r m y; simp [Machine.run]
  | succ f ih =>
    intro e r m y
    rw [show f + 1 + e = (f + e) + 1 by omega]
    cases hs : M.step r with
    | halt => rw [run_succ_halt M O f r m hs, run_succ_halt M O (f + e) r m hs]
    | read a nx =>
      rw [run_succ_read M O f r m hs, run_succ_read M O (f + e) r m hs, PMF.map_apply,
        PMF.map_apply]
      refine ENNReal.tsum_le_tsum fun o => ?_
      rcases o with _ | x
      · simp
      · split_ifs
        · exact ih e _ m x
        · exact le_rfl
    | write a v nx =>
      rw [run_succ_write M O f r m hs, run_succ_write M O (f + e) r m hs, PMF.map_apply,
        PMF.map_apply]
      refine ENNReal.tsum_le_tsum fun o => ?_
      rcases o with _ | x
      · simp
      · split_ifs
        · exact ih e _ _ x
        · exact le_rfl
    | sample k hk nx =>
      rw [run_succ_sample M O f r m hs, run_succ_sample M O (f + e) r m hs, PMF.bind_apply,
        PMF.bind_apply]
      exact ENNReal.tsum_le_tsum fun i => by gcongr; exact ih e _ m y
    | query x nx =>
      rw [run_succ_query M O f r m hs, run_succ_query M O (f + e) r m hs]
      exact ih e _ m y
theorem run_some_mono' (M : Machine w K) (O : Oracle w) (f f' : ℕ) (hf : f ≤ f') (r : Regs w K)
    (m : Mem w) (y : Regs w K × Mem w × Trace) :
    M.run O f r m (some y) ≤ M.run O f' r m (some y) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hf
  exact run_some_mono M O f e r m y
theorem tsum_lower_le_one {α : Type*} (P : PMF α) (R : α → ℝ≥0∞) (hP : ∀ a, R a ≤ P a) :
    ∑' a, R a ≤ 1 := by
  rw [← PMF.tsum_coe P]; exact ENNReal.tsum_le_tsum hP
theorem outer_le_of_lower {α : Type*} (P Q : PMF α) (R : α → ℝ≥0∞) (hP : ∀ a, R a ≤ P a)
    (hQ : ∀ a, R a ≤ Q a) (E : Set α) :
    P.toOuterMeasure E ≤ Q.toOuterMeasure E + (1 - ∑' a, R a) := by
  classical
  have hfin : ∑' a, R a ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_lower_le_one P R hP)
  have hsub : ∑' a, (P a - R a) = 1 - ∑' a, R a := by
    have hc : ∀ a, P a - R a + R a = P a := fun a => tsub_add_cancel_of_le (hP a)
    refine ENNReal.eq_sub_of_add_eq hfin ?_
    rw [← ENNReal.tsum_add]; simp only [hc]; exact PMF.tsum_coe P
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← hsub, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => ?_
  unfold Set.indicator
  split_ifs
  · calc P a = R a + (P a - R a) := (add_tsub_cancel_of_le (hP a)).symm
      _ ≤ Q a + (P a - R a) := by gcongr; exact hQ a
  · exact zero_le
theorem close_of_lower {α : Type*} (P Q : PMF α) (R : α → ℝ≥0∞) (hP : ∀ a, R a ≤ P a)
    (hQ : ∀ a, R a ≤ Q a) (δ : ℝ) (hδ : 0 ≤ δ) (hR : 1 - ENNReal.ofReal δ ≤ ∑' a, R a) :
    Close P Q δ := by
  have hd : (1 - ∑' a, R a) ≤ ENNReal.ofReal δ := by
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞) ≤ (1 - ENNReal.ofReal δ) + ENNReal.ofReal δ := le_tsub_add
      _ ≤ (∑' a, R a) + ENNReal.ofReal δ := by gcongr
      _ = ENNReal.ofReal δ + ∑' a, R a := add_comm _ _
  have hdt : (1 - ∑' a, R a).toReal ≤ δ := by
    calc (1 - ∑' a, R a).toReal ≤ (ENNReal.ofReal δ).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
      _ = δ := ENNReal.toReal_ofReal hδ
  have hdne : (1 - ∑' a, R a) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have key : ∀ (P Q : PMF α), (∀ a, R a ≤ P a) → (∀ a, R a ≤ Q a) → ∀ E : Set α,
      (P.toOuterMeasure E).toReal ≤ (Q.toOuterMeasure E).toReal + δ := by
    intro P Q hP hQ E
    have hQne : Q.toOuterMeasure E ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (by
        rw [PMF.toOuterMeasure_apply, ← PMF.tsum_coe Q]
        exact ENNReal.tsum_le_tsum fun a => Set.indicator_le_self E Q a)
    calc (P.toOuterMeasure E).toReal ≤ (Q.toOuterMeasure E + (1 - ∑' a, R a)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hQne, hdne⟩) (outer_le_of_lower P Q R hP hQ E)
      _ = (Q.toOuterMeasure E).toReal + (1 - ∑' a, R a).toReal := ENNReal.toReal_add hQne hdne
      _ ≤ (Q.toOuterMeasure E).toReal + δ := by linarith
  intro E
  rw [abs_le]
  have h1 := key P Q hP hQ E
  have h2 := key Q P hQ hP E
  constructor <;> linarith
theorem bind_lower {α β : Type*} (μ : PMF α) (K : α → PMF β) (R : α → ℝ≥0∞) (hR : ∀ a, R a ≤ μ a)
    (S : α → β → ℝ≥0∞) (hS : ∀ a b, S a b ≤ K a b) (b : β) :
    ∑' a, R a * S a b ≤ μ.bind K b := by
  rw [PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul' (hR a) (hS a b)
theorem tsum_bind_lower {α β : Type*} (R : α → ℝ≥0∞) (S : α → β → ℝ≥0∞) :
    ∑' b, ∑' a, R a * S a b = ∑' a, R a * ∑' b, S a b := by
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun a => ENNReal.tsum_mul_left
end CombX.SubLaw
end
section
set_option autoImplicit false
namespace CombX.CallGe
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.SubLaw
variable {w : ℕ}
def LeS {X : Type*} (p q : PMF (Option X)) : Prop := ∀ y, p (some y) ≤ q (some y)
theorem leS_refl {X : Type*} (p : PMF (Option X)) : LeS p p := fun _ => le_rfl
theorem leS_trans {X : Type*} {p q s : PMF (Option X)} (h1 : LeS p q) (h2 : LeS q s) : LeS p s :=
  fun y => (h1 y).trans (h2 y)
theorem leS_none {X : Type*} (q : PMF (Option X)) : LeS (PMF.pure none) q := fun y => by
  rw [PMF.pure_apply, if_neg (by simp)]; exact zero_le
theorem leS_bind {α X : Type*} (μ : PMF α) (F G : α → PMF (Option X)) (h : ∀ a, LeS (F a) (G a)) :
    LeS (μ.bind F) (μ.bind G) := fun y => by
  rw [PMF.bind_apply, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun a => by gcongr; exact h a y
theorem leS_map {X Y : Type*} (p q : PMF (Option X)) (h : LeS p q) (f : X → Y) :
    LeS (p.map (Option.map f)) (q.map (Option.map f)) := fun y => by
  rw [PMF.map_apply, PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun o => ?_
  rcases o with _ | x
  · simp
  · split_ifs
    · exact h x
    · exact le_rfl
noncomputable def contK (N : Machine w 990) (O : Oracle w) (f2 : ℕ) (c : CallS w)
    (r : Regs w 990) (mem : Mem w) :
    Option (Regs w 960 × Mem w × Trace) → PMF (Option (Regs w 990 × Mem w × Trace))
  | none => PMF.pure none
  | some (ri, mi, ti) =>
    if (∀ e ∈ ti, e.2 < c.Sp) ∧ cnt r + ti.length ≤ c.C then
      (N.run O f2 (post c r ri ti.length) (merge c.base c.Sp mem mi)).map
        (Machine.appendOut (relT c.base ti))
    else PMF.pure none
section run
variable (P : Regs w 990 → Option (CallS w)) (ctl : Regs w 990 → Op w 990) (O : Oracle w)
theorem contK_cons (c : CallS w) (f2 : ℕ) (r r1 : Regs w 990)
    (mem mem1 : Mem w) (b : Bool) (a : ℕ) (ha : a < c.Sp)
    (hc1 : cnt r1 = cnt r + 1) (hpost : ∀ ri k, post c r1 ri k = post c r ri (k + 1))
    (hmg : ∀ mi, merge c.base c.Sp mem1 mi = merge c.base c.Sp mem mi)
    (o : Option (Regs w 960 × Mem w × Trace)) :
    contK (callM P ctl) O f2 c r mem (o.map fun x => (x.1, x.2.1, (b, a) :: x.2.2)) =
      (contK (callM P ctl) O f2 c r1 mem1 o).map
        (Option.map fun x => (x.1, x.2.1, (b, c.base + a) :: x.2.2)) := by
  rcases o with _ | ⟨ri, mi, ti⟩
  · simp [contK, PMF.pure_map]
  · simp only [Option.map_some, contK, List.length_cons]
    have hiff : ((∀ e ∈ (b, a) :: ti, e.2 < c.Sp) ∧ cnt r + (ti.length + 1) ≤ c.C) ↔
        ((∀ e ∈ ti, e.2 < c.Sp) ∧ cnt r1 + ti.length ≤ c.C) := by
      rw [hc1]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun e he => h1 e (List.mem_cons_of_mem _ he), by omega⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun e he => ?_, by omega⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact ha
        · exact h1 e he
    by_cases hb : (∀ e ∈ ti, e.2 < c.Sp) ∧ cnt r1 + ti.length ≤ c.C
    · rw [if_pos (hiff.mpr hb), if_pos hb, hpost, hmg, PMF.map_comp]
      congr 1; funext z; rcases z with _ | ⟨a', b', c'⟩ <;> simp [Machine.appendOut, relT]
    · rw [if_neg (fun h => hb (hiff.mp h)), if_neg hb, PMF.pure_map]; rfl
theorem run_call_ge (hP : CtlDep P) (c : CallS w) (hC : c.C < 2 ^ w * 2 ^ w) (f2 : ℕ) :
    ∀ (f : ℕ) (r : Regs w 990) (mem : Mem w), P r = some c →
      LeS ((c.M.run O f (rd h960 r) (view c.base c.Sp mem)).bind
          (contK (callM P ctl) O f2 c r mem))
        ((callM P ctl).run O (f + 1 + f2) r mem) := by
  intro f
  induction f with
  | zero =>
    intro r mem _
    simp only [Machine.run, PMF.pure_bind, contK]
    exact leS_none _
  | succ f ih =>
    intro r mem hr
    have hst := callM_step P ctl r c hr
    rw [show f + 1 + 1 + f2 = (f + 1 + f2) + 1 by omega]
    cases hs : c.M.step (rd h960 r) with
    | halt =>
      have hop : callOp c r = .sample 1 Nat.one_pos (fun _ => c.ret r) := by
        simp only [callOp, hs]
      rw [run_succ_halt c.M O f _ _ hs, PMF.pure_bind, run_succ_skip _ O _ r mem (hst.trans hop)]
      simp only [contK, List.length_nil, Nat.add_zero, post, ext_rd, setCnt_cnt, merge_view, relT,
        List.map_nil, appendOut_nil, PMF.map_id]
      split_ifs
      · exact fun y => run_some_mono' _ O f2 (f + 1 + f2) (by omega) _ _ y
      · exact leS_none _
    | read a nx =>
      rw [run_succ_read c.M O f _ _ hs, PMF.bind_map]
      by_cases hb : a < c.Sp ∧ cnt r < c.C
      · have hop : callOp c r =
            .read (c.base + a) (fun v => setCnt (ext r (nx v)) (cnt r + 1)) := by
          simp only [callOp, hs, if_pos hb]
        obtain ⟨r1, hr1⟩ : ∃ r1, r1 = setCnt (ext r (nx (mem (c.base + a)))) (cnt r + 1) :=
          ⟨_, rfl⟩
        have hva : view c.base c.Sp mem a = mem (c.base + a) := by simp [view, hb.1]
        have hrd : rd h960 r1 = nx (mem (c.base + a)) := by rw [hr1, rd_setCnt, rd_ext]
        have hhi : HiEq r1 r := by rw [hr1]; exact hiEq_trans (hiEq_setCnt _ _) (hiEq_ext _ _)
        have hc1 : cnt r1 = cnt r + 1 := by rw [hr1]; exact cnt_setCnt _ _ (by omega)
        have hpost : ∀ ri k, post c r1 ri k = post c r ri (k + 1) := by
          intro ri k; simp only [post]; rw [setCnt_ext_congr hhi, hc1]; congr 2; omega
        have hP1 : P r1 = some c := (hP _ _ hhi).trans hr
        rw [run_succ_read _ O _ r mem (hst.trans hop), ← hr1, hva]
        have e : (fun o => contK (callM P ctl) O f2 c r mem
            (Option.map (fun x => (x.1, x.2.1, (false, a) :: x.2.2)) o)) =
            fun o => (contK (callM P ctl) O f2 c r1 mem o).map
              (Option.map fun x => (x.1, x.2.1, (false, c.base + a) :: x.2.2)) :=
          funext fun o => contK_cons P ctl O c f2 r r1 mem mem false a hb.1 hc1 hpost
            (fun _ => rfl) o
        rw [Function.comp_def, e, ← PMF.map_bind, ← hrd]
        exact leS_map _ _ (ih r1 mem hP1) _
      ·
        have e : ∀ o, contK (callM P ctl) O f2 c r mem
            (Option.map (fun x : Regs w 960 × Mem w × Trace => (x.1, x.2.1, (false, a) :: x.2.2)) o) =
              PMF.pure none := by
          intro o
          rcases o with _ | ⟨ri, mi, ti⟩
          · rfl
          · simp only [Option.map_some, contK, List.length_cons]
            rw [if_neg]
            rintro ⟨h1, h2⟩
            exact hb ⟨h1 (false, a) (by simp), by omega⟩
        simp only [Function.comp_def, e, PMF.bind_const]
        exact leS_none _
    | write a v nx =>
      rw [run_succ_write c.M O f _ _ hs, PMF.bind_map]
      by_cases hb : a < c.Sp ∧ cnt r < c.C
      · have hop : callOp c r = .write (c.base + a) v (setCnt (ext r nx) (cnt r + 1)) := by
          simp only [callOp, hs, if_pos hb]
        obtain ⟨r1, hr1⟩ : ∃ r1, r1 = setCnt (ext r nx) (cnt r + 1) := ⟨_, rfl⟩
        have hrd : rd h960 r1 = nx := by rw [hr1, rd_setCnt, rd_ext]
        have hhi : HiEq r1 r := by rw [hr1]; exact hiEq_trans (hiEq_setCnt _ _) (hiEq_ext _ _)
        have hc1 : cnt r1 = cnt r + 1 := by rw [hr1]; exact cnt_setCnt _ _ (by omega)
        have hpost : ∀ ri k, post c r1 ri k = post c r ri (k + 1) := by
          intro ri k; simp only [post]; rw [setCnt_ext_congr hhi, hc1]; congr 2; omega
        have hP1 : P r1 = some c := (hP _ _ hhi).trans hr
        obtain ⟨mem1, hm1⟩ : ∃ m1, m1 = Function.update mem (c.base + a) v := ⟨_, rfl⟩
        have hvw : view c.base c.Sp mem1 = Function.update (view c.base c.Sp mem) a v :=
          by rw [hm1]; exact view_update _ _ _ hb.1 _ _
        have hmg : ∀ mi, merge c.base c.Sp mem1 mi = merge c.base c.Sp mem mi :=
          fun mi => by rw [hm1]; exact merge_update _ _ _ hb.1 _ _ _
        rw [run_succ_write _ O _ r mem (hst.trans hop), ← hr1, ← hm1]
        have e : (fun o => contK (callM P ctl) O f2 c r mem
            (Option.map (fun x => (x.1, x.2.1, (true, a) :: x.2.2)) o)) =
            fun o => (contK (callM P ctl) O f2 c r1 mem1 o).map
              (Option.map fun x => (x.1, x.2.1, (true, c.base + a) :: x.2.2)) :=
          funext fun o => contK_cons P ctl O c f2 r r1 mem mem1 true a hb.1 hc1 hpost hmg o
        rw [Function.comp_def, e, ← PMF.map_bind, ← hvw, ← hrd]
        exact leS_map _ _ (ih r1 mem1 hP1) _
      · have e : ∀ o, contK (callM P ctl) O f2 c r mem
            (Option.map (fun x : Regs w 960 × Mem w × Trace => (x.1, x.2.1, (true, a) :: x.2.2)) o) =
              PMF.pure none := by
          intro o
          rcases o with _ | ⟨ri, mi, ti⟩
          · rfl
          · simp only [Option.map_some, contK, List.length_cons]
            rw [if_neg]
            rintro ⟨h1, h2⟩
            exact hb ⟨h1 (true, a) (by simp), by omega⟩
        simp only [Function.comp_def, e, PMF.bind_const]
        exact leS_none _
    | sample k hk nx =>
      have hop : callOp c r = .sample k hk (fun i => ext r (nx i)) := by simp only [callOp, hs]
      rw [run_succ_sample c.M O f _ _ hs, run_succ_sample _ O _ r mem (hst.trans hop),
        PMF.bind_bind]
      refine leS_bind _ _ _ fun i => ?_
      have hhi : HiEq (ext r (nx i)) r := hiEq_ext _ _
      have hpost : ∀ ri k, post c (ext r (nx i)) ri k = post c r ri k := by
        intro ri k; simp only [post]; rw [setCnt_ext_congr hhi, cnt_ext]
      have e : contK (callM P ctl) O f2 c r mem = contK (callM P ctl) O f2 c (ext r (nx i)) mem := by
        funext o; rcases o with _ | ⟨ri, mi, ti⟩
        · rfl
        · simp only [contK, hpost, cnt_ext]
      have := ih (ext r (nx i)) mem ((hP _ _ hhi).trans hr)
      rw [rd_ext] at this
      rw [e]; exact this
    | query x nx =>
      have hop : callOp c r = .query x (fun v => ext r (nx v)) := by simp only [callOp, hs]
      rw [run_succ_query c.M O f _ _ hs, run_succ_query _ O _ r mem (hst.trans hop)]
      have hhi : HiEq (ext r (nx (O x))) r := hiEq_ext _ _
      have hpost : ∀ ri k, post c (ext r (nx (O x))) ri k = post c r ri k := by
        intro ri k; simp only [post]; rw [setCnt_ext_congr hhi, cnt_ext]
      have e : contK (callM P ctl) O f2 c r mem =
          contK (callM P ctl) O f2 c (ext r (nx (O x))) mem := by
        funext o; rcases o with _ | ⟨ri, mi, ti⟩
        · rfl
        · simp only [contK, hpost, cnt_ext]
      have := ih (ext r (nx (O x))) mem ((hP _ _ hhi).trans hr)
      rw [rd_ext] at this
      rw [e]; exact this
theorem run_call_ge_map {α : Type*} (hP : CtlDep P) (c : CallS w) (hC : c.C < 2 ^ w * 2 ^ w)
    (f f2 : ℕ) (r : Regs w 990) (mem : Mem w) (hr : P r = some c) (μ : PMF α)
    (g : α → Regs w 960 × Mem w × Trace)
    (he : c.M.run O f (rd h960 r) (view c.base c.Sp mem) = μ.map (fun x => some (g x))) :
    LeS (μ.bind fun x => if (∀ e ∈ (g x).2.2, e.2 < c.Sp) ∧ cnt r + (g x).2.2.length ≤ c.C then
        ((callM P ctl).run O f2 (post c r (g x).1 (g x).2.2.length)
          (merge c.base c.Sp mem (g x).2.1)).map (Machine.appendOut (relT c.base (g x).2.2))
        else PMF.pure none)
      ((callM P ctl).run O (f + 1 + f2) r mem) := by
  have := run_call_ge P ctl O hP c hC f2 f r mem hr
  rw [he, PMF.bind_map] at this
  exact this
end run
end CombX.CallGe
end
section
set_option autoImplicit false
namespace CombX.SetCallGe
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.CallGe
variable {w : ℕ}
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w)
theorem setcall_ge_map {α : Type*} (hP : CtlDep P) (c : CallS w) (hC : c.C < 2 ^ w * 2 ^ w)
    (f f2 : ℕ) (r : Regs w 990) (mem : Mem w) (s : Regs w 990) (hPr : P r = none)
    (hc : ctl0 r = .sample 1 Nat.one_pos (fun _ => s)) (hD : D s = false) (hPs : P s = some c)
    (ri0 : Regs w 960) (hs : rd h960 s = ri0) (μ : PMF α) (g : α → Regs w 960 × Mem w × Trace)
    (he : c.M.run O f ri0 (view c.base c.Sp mem) = μ.map (fun x => some (g x))) :
    LeS (μ.bind fun x => if (∀ e ∈ (g x).2.2, e.2 < c.Sp) ∧ cnt r + (g x).2.2.length ≤ c.C then
        ((gM P D Cm Sm ctl0).run O f2 (retS c s (g x).1 (cnt r + (g x).2.2.length))
          (merge c.base c.Sp mem (g x).2.1)).map (Machine.appendOut (relT c.base (g x).2.2))
        else PMF.pure none)
      ((gM P D Cm Sm ctl0).run O (1 + (f + 1 + f2)) r mem) := by
  have hcl := cnt_lt r
  rw [run_enter O _ r mem s hPr hc hD]
  have hP1 : P (setCnt s (cnt r)) = some c := (hP _ _ (hiEq_setCnt s _)).trans hPs
  have hrd : rd h960 (setCnt s (cnt r)) = ri0 := by rw [rd_setCnt, hs]
  have := run_call_ge_map P (fun r => guardOp D Cm Sm r (ctl0 r)) O hP c hC f f2
    (setCnt s (cnt r)) mem hP1 μ g (by rw [hrd]; exact he)
  simp only [post_setCnt c s _ hcl, cnt_setCnt _ _ hcl] at this
  exact this
end CombX.SetCallGe
end
section
set_option autoImplicit false
namespace CombX.LoopGe
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Loop CombX.LoopNF CombX.BuildPh CombX.CallGe CombX.SetCallGe
variable {w K : ℕ}
theorem loopLaw_prefix {α : Type} (κ : List α → PMF α) (τ : List α → α → Trace) :
    ∀ k h p, p ∈ (loopLaw κ τ k h).support → ∃ s, p.1 = h ++ s := by
  intro k
  induction k with
  | zero => intro h p hp; simp [loopLaw] at hp; subst hp; exact ⟨[], by simp⟩
  | succ k ih =>
    intro h p hp
    simp only [loopLaw, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hp
    obtain ⟨x, -, q, hq, rfl⟩ := hp
    obtain ⟨s, hs⟩ := ih _ _ hq
    exact ⟨x :: s, by rw [hs]; simp⟩
def GoodFrom {α : Type} (G : List α → α → Prop) : List α → List α → Prop
  | _, [] => True
  | h, x :: s => G h x ∧ GoodFrom G (h ++ [x]) s
theorem appendOut_map_map (t t' : Trace) (μ : PMF (Option (Regs w K × Mem w × Trace))) :
    (μ.map (Machine.appendOut t')).map (Machine.appendOut t) = μ.map (Machine.appendOut (t ++ t')) := by
  rw [PMF.map_comp]
  congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
theorem leS_bind_supp {α X : Type*} (μ : PMF α) (F G : α → PMF (Option X))
    (h : ∀ a ∈ μ.support, LeS (F a) (G a)) : LeS (μ.bind F) (μ.bind G) := fun y => by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · gcongr; exact h a ha y
  · rw [(PMF.apply_eq_zero_iff μ a).mpr ha]; simp
open Classical in
theorem run_loop_ge {α : Type} (N : Machine w K) (O : Oracle w) (st : List α → Regs w K × Mem w)
    (κ : List α → PMF α) (τ : List α → α → Trace) (c : ℕ) (G : List α → α → Prop)
    (hstep : ∀ h F, LeS ((κ h).bind fun x => if G h x then
        (N.run O F (st (h ++ [x])).1 (st (h ++ [x])).2).map (Machine.appendOut (τ h x))
        else PMF.pure none) (N.run O (c + F) (st h).1 (st h).2)) :
    ∀ k h F, LeS ((loopLaw κ τ k h).bind fun p => if GoodFrom G h (p.1.drop h.length) then
        (N.run O F (st p.1).1 (st p.1).2).map (Machine.appendOut p.2) else PMF.pure none)
      (N.run O (k * c + F) (st h).1 (st h).2) := by
  intro k
  induction k with
  | zero =>
    intro h F
    simp only [Nat.zero_mul, Nat.zero_add, loopLaw, PMF.pure_bind, List.drop_length, GoodFrom,
      if_true]
    intro y
    rw [show (N.run O F (st h).1 (st h).2).map (Machine.appendOut []) = N.run O F (st h).1 (st h).2
      from by
        conv_rhs => rw [← PMF.map_id (N.run O F (st h).1 (st h).2)]
        congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]]
  | succ k ih =>
    intro h F
    rw [show (k + 1) * c + F = c + (k * c + F) by ring]
    refine leS_trans ?_ (hstep h (k * c + F))
    rw [loopLaw, PMF.bind_bind]
    refine leS_bind _ _ _ fun x => ?_
    rw [PMF.bind_map]
    by_cases hG : G h x
    · rw [if_pos hG]
      have e : ∀ p ∈ (loopLaw κ τ k (h ++ [x])).support,
          ((fun p : List α × Trace => if GoodFrom G h (p.1.drop h.length) then
            (N.run O F (st p.1).1 (st p.1).2).map (Machine.appendOut p.2) else PMF.pure none) ∘
            (fun p => (p.1, τ h x ++ p.2))) p =
          (if GoodFrom G (h ++ [x]) (p.1.drop (h ++ [x]).length) then
            (N.run O F (st p.1).1 (st p.1).2).map (Machine.appendOut p.2) else PMF.pure none).map
            (Machine.appendOut (τ h x)) := by
        intro p hp
        obtain ⟨s, hs⟩ := loopLaw_prefix κ τ k _ p hp
        have h1 : p.1.drop h.length = x :: s := by rw [hs]; simp
        have h2 : p.1.drop (h ++ [x]).length = s := by rw [hs]; simp
        simp only [Function.comp_apply, h1, h2, GoodFrom, hG, true_and]
        split_ifs
        · rw [appendOut_map_map]
        · rw [PMF.pure_map]; rfl
      rw [bcs' _ _ _ e, ← PMF.map_bind]
      exact leS_map _ _ (ih (h ++ [x]) F) _
    · rw [if_neg hG]
      have e : ∀ p ∈ (loopLaw κ τ k (h ++ [x])).support,
          ((fun p : List α × Trace => if GoodFrom G h (p.1.drop h.length) then
            (N.run O F (st p.1).1 (st p.1).2).map (Machine.appendOut p.2) else PMF.pure none) ∘
            (fun p => (p.1, τ h x ++ p.2))) p = PMF.pure none := by
        intro p hp
        obtain ⟨s, hs⟩ := loopLaw_prefix κ τ k _ p hp
        have h1 : p.1.drop h.length = x :: s := by rw [hs]; simp
        simp only [Function.comp_apply, h1, GoodFrom, hG, false_and, if_false]
      rw [bcs' _ _ _ e, PMF.bind_const]
      exact leS_refl _
section call
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w)
theorem callPh_ge {α : Type*} (hP : CtlDep P) (cl : CallS w) (hC : cl.C < 2 ^ w * 2 ^ w)
    (pc pc1 pc2 : ℕ) (hret : ∀ x, cl.ret x = setPc x pc2) (W : Regs w 960)
    (r0 : Regs w 990) (q : ℕ) (f k b c : Word w) (cn : ℕ) (hcn : cn < 2 ^ w * 2 ^ w)
    (fu f2 : ℕ) (mem : Mem w)
    (hPr : P (aS r0 pc q f k b c cn) = none)
    (hc : ctl0 (aS r0 pc q f k b c cn) =
      .sample 1 Nat.one_pos (fun _ => winS (aS r0 pc q f k b c cn) W pc1))
    (hD : D (aS (ext r0 W) pc1 q f k b c cn) = false)
    (hPs : P (aS (ext r0 W) pc1 q f k b c cn) = some cl)
    (μ : PMF α) (g : α → Regs w 960 × Mem w × Trace)
    (he : cl.M.run O fu W (view cl.base cl.Sp mem) = μ.map (fun x => some (g x))) :
    LeS (μ.bind fun x => if (∀ e ∈ (g x).2.2, e.2 < cl.Sp) ∧ cn + (g x).2.2.length ≤ cl.C then
        ((gM P D Cm Sm ctl0).run O f2
          (aS (ext r0 (g x).1) pc2 q f k b c (cn + (g x).2.2.length))
          (merge cl.base cl.Sp mem (g x).2.1)).map (Machine.appendOut (relT cl.base (g x).2.2))
        else PMF.pure none)
      ((gM P D Cm Sm ctl0).run O (1 + (fu + 1 + f2)) (aS r0 pc q f k b c cn) mem) := by
  have hcnt : cnt (aS r0 pc q f k b c cn) = cn := aS_cnt _ _ _ _ _ _ _ _ hcn
  have hwin := winS_aS r0 W pc pc1 q f k b c cn
  rw [hwin] at hc
  have hs : rd h960 (aS (ext r0 W) pc1 q f k b c cn) = W := by
    rw [show aS (ext r0 W) pc1 q f k b c cn = setCnt (setT (ext r0 W) pc1 q f k b c) cn from rfl,
      rd_setCnt, ← ext_setT, rd_ext']
  have := setcall_ge_map (D := D) (Cm := Cm) (Sm := Sm) O hP cl hC fu f2 _ mem _ hPr hc hD hPs W
    hs μ g he
  simp only [hcnt, retS_aS cl pc2 hret] at this
  exact this
end call
def GB (q : BLP w) (O : Oracle w) (m : Mem w) (c0 : ℕ) (h : List (Res w)) (x : Res w) : Prop :=
  h.length < q.B ∧
    none ∉ (q.M.run O q.fu q.W (view (q.bA + q.st * h.length) q.st (memF q 0 m h))).support ∧
    (∀ e ∈ x.2.2, e.2 < q.st) ∧ cnB c0 h + x.2.2.length < q.C
section loop
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (q : BLP w) (hw : 16 ≤ w)
  (hpc : q.p0 < 65536 ∧ q.p1 < 65536 ∧ q.p2 < 65536 ∧ q.pe < 65536 ∧ q.p0 ≠ q.p2 ∧ q.p1 ≠ 0 ∧
    q.p0 ≠ 0 ∧ q.pe ≠ 0)
  (hP : CtlDep P) (hD : ∀ s, pcv s ≠ 0 → D s = false)
  (hph : ∀ s, (pcv s = q.p0 ∨ pcv s = q.p2) → P s = none ∧ ctl0 s = ctlBL q s)
  (hsel : ∀ s, pcv s = q.p1 → (s iR).val < q.B → P s = some (binCall q (s iR).val))
  (hBw : q.B < 2 ^ w) (hCw : q.C < 2 ^ w * 2 ^ w)
  (r0 : Regs w 990) (c0 : ℕ) (m : Mem w)
include hw hpc hP hD hph hsel hBw hCw
open Classical in
theorem iterB_ge (h : List (Res w)) (F : ℕ) :
    LeS ((κB q O m h).bind fun x => if GB q O m c0 h x then
        ((gM P D Cm Sm ctl0).run O F
          (stB q r0 c0 m (h ++ [x])).1 (stB q r0 c0 m (h ++ [x])).2).map
          (Machine.appendOut (τB q h x)) else PMF.pure none)
      ((gM P D Cm Sm ctl0).run O (fuB q + F) (stB q r0 c0 m h).1 (stB q r0 c0 m h).2) := by
  by_cases hpre : h.length < q.B ∧
      none ∉ (q.M.run O q.fu q.W (view (q.bA + q.st * h.length) q.st (memF q 0 m h))).support ∧
      cnB c0 h < q.C
  swap
  · have e : ∀ x, (if GB q O m c0 h x then
        ((gM P D Cm Sm ctl0).run O F
          (stB q r0 c0 m (h ++ [x])).1 (stB q r0 c0 m (h ++ [x])).2).map
          (Machine.appendOut (τB q h x)) else PMF.pure none) = PMF.pure none := by
      intro x
      rw [if_neg]
      rintro ⟨h1, h2, -, h4⟩
      exact hpre ⟨h1, h2, by omega⟩
    simp only [e, PMF.bind_const]
    exact leS_none _
  obtain ⟨hh, hin, hcn⟩ := hpre
  set j := h.length with hj
  set cn := cnB c0 h with hcnd
  set r := baseB r0 h with hr
  set z := Word.zero w with hz
  have hjv : (wd w j).val = j := Nat.mod_eq_of_lt (by omega)
  have hP0 := hph (aS r q.p0 j z z z z cn) (Or.inl (pcv_aS hw q.p0 hpc.1 _ _ _ _ _ _ _))
  have hc : ctl0 (aS r q.p0 j z z z z cn) =
      .sample 1 Nat.one_pos (fun _ => winS (aS r q.p0 j z z z z cn) q.W q.p1) := by
    rw [hP0.2]; unfold ctlBL
    simp only [pcv_aS hw q.p0 hpc.1, (aS_get _ _ _ _ _ _ _ _).2.1, hjv, eq_self_iff_true, if_true,
      if_pos hh]
  have hD1 : D (aS (ext r q.W) q.p1 j z z z z cn) = false :=
    hD _ (by rw [pcv_aS hw q.p1 hpc.2.1]; exact hpc.2.2.2.2.2.1)
  have hPs : P (aS (ext r q.W) q.p1 j z z z z cn) = some (binCall q j) := by
    rw [hsel _ (pcv_aS hw q.p1 hpc.2.1 _ _ _ _ _ _ _)
      (by rw [(aS_get _ _ _ _ _ _ _ _).2.1, hjv]; omega), (aS_get _ _ _ _ _ _ _ _).2.1, hjv]
  have hskip : ∀ (x : Res w) (m' : Mem w) (F' : ℕ), cn + x.2.2.length < q.C →
      (gM P D Cm Sm ctl0).run O (1 + F') (aS (ext r x.1) q.p2 j z z z z (cn + x.2.2.length)) m' =
      (gM P D Cm Sm ctl0).run O F' (aS (ext r x.1) q.p0 (j + 1) z z z z (cn + x.2.2.length)) m' := by
    intro x m' F' hle
    have hP2 := hph (aS (ext r x.1) q.p2 j z z z z (cn + x.2.2.length))
      (Or.inr (pcv_aS hw q.p2 hpc.2.2.1 _ _ _ _ _ _ _))
    have e : ctl0 (aS (ext r x.1) q.p2 j z z z z (cn + x.2.2.length)) =
        .sample 1 Nat.one_pos (fun _ => setT (aS (ext r x.1) q.p2 j z z z z
          (cn + x.2.2.length)) q.p0 (j + 1) z z z z) := by
      rw [hP2.2]; unfold ctlBL
      simp only [pcv_aS hw q.p2 hpc.2.2.1, (aS_get _ _ _ _ _ _ _ _).2.1, hjv,
        if_neg (Ne.symm hpc.2.2.2.2.1), eq_self_iff_true, if_true]
      rfl
    have d := stepS (Cm := Cm) (Sm := Sm) O hw hD (ext r x.1) q.p2 j z z z z
      (cn + x.2.2.length) m' q.p0 (j + 1) hpc.1 hpc.2.2.2.2.2.2.1 hP2.1 (by omega)
      z z z z e
    rw [run_det d]
    conv_rhs => rw [← PMF.map_id ((gM P D Cm Sm ctl0).run O F' _ m')]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
  have hnext : ∀ x, stB q r0 c0 m (h ++ [x]) =
      (aS (ext r x.1) q.p0 (j + 1) z z z z (cn + x.2.2.length),
        merge (q.bA + q.st * j) q.st (memF q 0 m h) x.2.1) := by
    intro x
    unfold stB
    rw [baseB_snoc, cnB_snoc, memF_snoc]
    simp only [List.length_append, List.length_singleton, Nat.zero_add]
    rfl
  have hb := callPh_ge (Cm := Cm) (Sm := Sm) O hP (binCall q j) hCw q.p0 q.p1 q.p2 (fun x => rfl)
    q.W r j z z z z cn (by omega) q.fu (1 + F) (memF q 0 m h) hP0.1 hc hD1 hPs
    (κB q O m h) id (by unfold κB; exact nf_eq dRes _ hin)
  unfold fuB
  rw [show 1 + (q.fu + 1 + 1) + F = 1 + (q.fu + 1 + (1 + F)) by ring]
  have h0 : stB q r0 c0 m h = (aS r q.p0 j z z z z cn, memF q 0 m h) := rfl
  rw [h0]
  refine leS_trans ?_ hb
  refine leS_bind _ _ _ fun x => ?_
  by_cases hG : GB q O m c0 h x
  · obtain ⟨-, -, h3, h4⟩ := hG
    rw [if_pos ⟨hh, hin, h3, h4⟩, if_pos ⟨h3, h4.le⟩]
    simp only [id]
    rw [hskip x _ _ h4, hnext]
    exact leS_refl _
  · rw [if_neg hG]; exact leS_none _
open Classical in
theorem binLoop_ge (F : ℕ) :
    LeS ((loopLaw (κB q O m) (τB q) q.B []).bind fun p =>
        if GoodFrom (GB q O m c0) [] p.1 ∧ cnB c0 p.1 + 1 < 2 ^ w * 2 ^ w then
          ((gM P D Cm Sm ctl0).run O F (exB q r0 c0 m p.1).1 (exB q r0 c0 m p.1).2).map
            (Machine.appendOut p.2)
        else PMF.pure none)
      ((gM P D Cm Sm ctl0).run O (q.B * fuB q + (1 + F))
        (aS r0 q.p0 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) c0) m) := by
  have hL : ∀ p ∈ (loopLaw (κB q O m) (τB q) q.B []).support, p.1.length = q.B := fun p hp => by
    rw [loopLaw_length _ _ _ _ p hp]; simp
  have := run_loop_ge (gM P D Cm Sm ctl0) O (stB q r0 c0 m) (κB q O m) (τB q) (fuB q)
    (GB q O m c0) (fun h F => iterB_ge O q hw hpc hP hD hph hsel hBw hCw r0 c0 m h F)
    q.B [] (1 + F)
  have h0 : stB q r0 c0 m [] = (aS r0 q.p0 0 (Word.zero w) (Word.zero w) (Word.zero w)
      (Word.zero w) c0, m) := by simp [stB, baseB, cnB, memF]
  rw [h0] at this
  refine leS_trans ?_ this
  refine leS_bind_supp _ _ _ fun p hp => ?_
  simp only [List.length_nil, List.drop_zero]
  by_cases hc : GoodFrom (GB q O m c0) [] p.1 ∧ cnB c0 p.1 + 1 < 2 ^ w * 2 ^ w
  · rw [if_pos hc, if_pos hc.1,
      exitB O q hw hpc hP hD hph hsel hBw hCw r0 c0 m (fun _ => False) (fun _ hR => hR.elim) p.1
        (hL p hp) hc.2]
    exact leS_refl _
  · rw [if_neg hc]; exact leS_none _
end loop
end CombX.LoopGe
end
section
set_option autoImplicit false
namespace CombX.BuildGe
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.BuildPh CombX.Loop CombX.BuildG CombX.CallGe CombX.LoopGe
variable {w : ℕ}
open Classical in
noncomputable def L170 (O : Oracle w) (g : BG w) (r : Regs w 990) (cn : ℕ) (mem : Mem w) :
    PMF (Option (R3 w)) :=
  (loopLaw (κB g.qBL O mem) (τB g.qBL) g.q.B []).bind fun p =>
    if GoodFrom (GB g.qBL O mem cn) [] p.1 ∧ cnB cn p.1 + 1 < 2 ^ w * 2 ^ w ∧
        G180 O g (cnB cn p.1) (memF g.qBL 0 mem p.1) then
      ((Λ180 O g (baseB r p.1) (cnB cn p.1) (memF g.qBL 0 mem p.1)).map (addT p.2)).map some
    else PMF.pure none
section tails
variable {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (g : BG w) (hc : BCtl g P ctl0 Cm Sm)
  (hg : BGOK g)
include hc hg in
theorem t170_ge (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hz : Zr g mem) :
    LeS (L170 O g r cn mem) ((gM P dn Cm Sm ctl0).run O (F170 g) (sA r 170 cn) mem) := by
  classical
  have hw := hc.hw
  have hzb := zr_binA g hg
  have e := binLoop_ge (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O) (q := g.qBL)
    (hw := hw) (hpc := by simp only [BG.qBL]; norm_num) (hP := hc.hP)
    (hD := fun s h => dn_of_pcv s h)
    (hph := fun s hs => by
      simp only [BG.qBL] at hs
      have hs1 : 100 ≤ pcv s := by rcases hs with h | h <;> omega
      have hs2 : pcv s ≤ 240 := by rcases hs with h | h <;> omega
      have hsel : selG g s = none := by rcases hs with h | h <;> simp [selG, h]
      refine ⟨by rw [hc.sel s hs1 hs2, hsel], ?_⟩
      rw [hc.ctl s hs1 hs2 hsel]; rcases hs with h | h <;> simp [ctlG, h])
    (hsel := fun s hs hb => by
      simp only [BG.qBL] at hs; rw [hc.sel s (by omega) (by omega)]
      simp [selG, hs, show (s iR).val < g.q.B from hb])
    (hBw := hg.hBw) (hCw := hg.hC) (r0 := r) (c0 := cn) (m := mem) (F := F180 g)
  rw [show aS r g.qBL.p0 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 170 cn
    from rfl] at e
  rw [F170]
  refine leS_trans ?_ e
  unfold L170
  refine leS_bind_supp _ _ _ fun p _ => ?_
  by_cases hcnd : GoodFrom (GB g.qBL O mem cn) [] p.1 ∧ cnB cn p.1 + 1 < 2 ^ w * 2 ^ w ∧
      G180 O g (cnB cn p.1) (memF g.qBL 0 mem p.1)
  · rw [if_pos hcnd, if_pos ⟨hcnd.1, hcnd.2.1⟩]
    show LeS _ (((gM P dn Cm Sm ctl0).run O (F180 g) (sA (baseB r p.1) 180 (cnB cn p.1))
      (memF g.qBL 0 mem p.1)).map (Machine.appendOut p.2))
    rw [t180 O g hc hg _ _ _
      (fun a h1 h2 => by rw [memF_frame g.qBL a (by show a < g.q.binA; omega)]; exact hz a h1 h2)
      hcnd.2.2, map_appendOut_some]
    exact leS_refl _
  · rw [if_neg hcnd]; exact leS_none _
include hc hg in
theorem t160_ge (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hz : Zr g mem)
    (hcn : cn < 2 ^ w * 2 ^ w) {α : Type*} (μ : PMF α) (gx : α → Res w)
    (he : runP O g mem = μ.map (fun x => some (gx x))) :
    LeS (μ.bind fun x => if (∀ e ∈ (gx x).2.2, e.2 < g.SpP) ∧ cn + (gx x).2.2.length ≤ g.C then
        (L170 O g (ext r (gx x).1) (cn + (gx x).2.2.length)
          (merge g.q.ovA g.SpP mem (gx x).2.1)).map (Option.map (addT (relT g.q.ovA (gx x).2.2)))
        else PMF.pure none)
      ((gM P dn Cm Sm ctl0).run O (F160 g) (sA r 160 cn) mem) := by
  classical
  have hw := hc.hw
  have hpc := pcv_sA hw r 160 cn (by norm_num)
  have hsel : selG g (sA r 160 cn) = none := by simp [selG, hpc]
  have hpc1 := aS_pcv hw (ext r Wb) 161 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  have hz' : ∀ mi : Mem w, Zr g (merge g.q.ovA g.SpP mem mi) := fun mi =>
    zr_merge g _ _ (by have := zr_binA g hg; have := binA_ovA g; omega) _ _ hz
  have e := callPh_ge (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) O
    hc.hP g.cP hg.hC 160 161 170 (fun _ => rfl) Wb r 0 (Word.zero w) (Word.zero w)
    (Word.zero w) (Word.zero w) cn hcn g.fuP (F170 g) mem
    (by rw [hc.sel _ (by rw [← sA_eq, hpc]; omega) (by rw [← sA_eq, hpc]; omega)]; exact hsel)
    (by
      rw [← sA_eq, hc.ctl _ (by rw [hpc]; omega) (by rw [hpc]; omega) hsel]
      simp [ctlG, hpc, entO])
    (dn_of_pcv _ (by rw [hpc1]; norm_num))
    (by rw [hc.sel _ (by omega) (by omega)]; simp [selG, hpc1])
    μ gx he
  rw [show aS r 160 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 160 cn
    from rfl] at e
  rw [F160]
  refine leS_trans ?_ e
  refine leS_bind _ _ _ fun x => ?_
  by_cases hcnd : (∀ e ∈ (gx x).2.2, e.2 < g.SpP) ∧ cn + (gx x).2.2.length ≤ g.C
  · rw [if_pos hcnd, if_pos (show (∀ e ∈ (gx x).2.2, e.2 < g.cP.Sp) ∧
        cn + (gx x).2.2.length ≤ g.cP.C from hcnd)]
    exact leS_map _ _ (t170_ge O g hc hg _ _ _ (hz' _)) _
  · rw [if_neg hcnd]; exact leS_none _
end tails
end CombX.BuildGe
end
section
set_option autoImplicit false
namespace CombX.LatGe
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.Roles CombX.RoleMem CombX.BuildPh CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.LoopGe CombX.BuildGe CombX.FictRD CombX.Coarse
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem bin_nf {K n fuel j m s L : ℕ} {M : Machine w K} {Λ : Type} [Fintype Λ] [Nonempty Λ]
    {act : Equiv.Perm (Fin n) → Equiv.Perm Λ}
    {lay : (Fin n → Option (OblivHTSpec.Bins j)) → Λ → Fin L → Option (Fin n)}
    {stp : (Fin n → Option (OblivHTSpec.Bins j)) → Λ → Fin m → Option (Fin n)}
    {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
    {θ' : (Fin L → Bool) → Z → Fin n → Option (Fin L)}
    {Rep : Oracle w → (Fin L → Option (Fin n)) → (Fin n → Elem w) → Regs w K → Mem w → Prop}
    {te : Trace} {LT : OblivHTSpec.Bins j → Trace}
    (S : OblivHTSpec.BinSpec M Hk fuel j m s L Λ act lay stp ν Z κE θ' Rep te LT)
    (O : Oracle w) (I : Fin n → Elem w) (hI : DistinctKeys I) (hG : OblivHTSpec.GoodC j s (Hk O) I)
    (π : Equiv.Perm (Fin n)) :
    none ∉ (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ ⇑π))).support := by
  obtain ⟨μ, h1, -, -⟩ := S.build O I hI hG
  intro hn
  have hmem : none ∈ ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π =>
      M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π)))).support := by
    rw [PMF.mem_support_bind_iff]
    exact ⟨π, by simp [PMF.support_uniformOfFintype], hn⟩
  rw [h1, PMF.support_map] at hmem
  obtain ⟨x, -, hx⟩ := hmem
  cases hx
section lat
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ) (ht : t.length = g.q.B)
include hg ht in
theorem view_memL (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (xP : Mem w)
    (ϖ : Fin g.qRD.B → Equiv.Perm (Fin g.qRD.μ)) (h : List (Res w)) (hh : h.length < g.q.B) :
    view (g.qBL.bA + g.qBL.st * h.length) g.qBL.st (memF g.qBL 0 (memL g β hβ J t Ro xP ϖ) h) =
      loadArr (Xb g J Ro ⟨h.length, hh⟩ ∘ ⇑(ϖ ⟨h.length, hh⟩)) := by
  unfold memL
  have hfr : view (g.qBL.bA + g.qBL.st * h.length) g.qBL.st (memF g.qBL 0 (merge g.q.ovA g.SpP
      (withBins g.qRD (mC g β hβ J t Ro) fun j =>
        if hj : j < g.qRD.B then xN Ro J j ∘ ⇑(ϖ ⟨j, hj⟩) else xN Ro J j) xP) h) =
      view (bb g.qRD h.length) g.qRD.st (merge g.q.ovA g.SpP
      (withBins g.qRD (mC g β hβ J t Ro) fun j =>
        if hj : j < g.qRD.B then xN Ro J j ∘ ⇑(ϖ ⟨j, hj⟩) else xN Ro J j) xP) := by
    have eA : g.qBL.bA = g.q.binA := rfl
    have eS : g.qBL.st = g.q.st := rfl
    have eRA : g.qRD.binA = g.q.binA := rfl
    have eRS : g.qRD.st = g.q.st := rfl
    simp only [bb, eA, eS, eRA, eRS]
    funext a; unfold view
    split_ifs
    · exact CombX.ExtG.memF_frame_hi g.qBL _ h 0 _ (by rw [eA, eS, Nat.zero_add]; omega)
    · rfl
  have eRA : g.qRD.binA = g.q.binA := rfl
  have eRS : g.qRD.st = g.q.st := rfl
  rw [hfr, view_merge_disj _ _ _ _ (Or.inl (by
    have := CombX.LkB.bins_ovA g
    have : g.q.st * (h.length + 1) ≤ g.q.st * g.q.B := Nat.mul_le_mul_left _ hh
    rw [Nat.mul_add, Nat.mul_one] at this
    simp only [bb, eRA, eRS]; omega))]
  rw [bin_view g hg β hβ J t ht Ro ϖ h.length hh]
def GBL (g : BG w) (cn : ℕ) (h : List (Res w)) (x : Res w) : Prop :=
  h.length < g.q.B ∧ (∀ e ∈ x.2.2, e.2 < g.q.st) ∧ cnB cn h + x.2.2.length < g.C
include hg ht in
theorem gb_eq (O : Oracle w) (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (xP : Mem w)
    (ϖ : Fin g.qRD.B → Equiv.Perm (Fin g.qRD.μ)) (cn : ℕ)
    (hNF : ∀ (j : Fin g.q.B) (σ : Equiv.Perm (Fin g.q.μ)),
      none ∉ (g.MB.run O g.fuBn Wb (loadArr (Xb g J Ro j ∘ ⇑σ))).support) :
    GB g.qBL O (memL g β hβ J t Ro xP ϖ) cn = GBL g cn := by
  funext h x
  apply propext
  unfold GB GBL
  constructor
  · rintro ⟨h1, -, h3, h4⟩; exact ⟨h1, h3, h4⟩
  · rintro ⟨h1, h3, h4⟩
    refine ⟨h1, ?_, h3, h4⟩
    have hv := view_memL g hg β hβ J t ht Ro xP ϖ h h1
    rw [hv]
    exact hNF _ _
open Classical in
noncomputable def L170L (O : Oracle w) (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (xP : Mem w)
    (r : Regs w 990) (cn : ℕ) : PMF (Option (R3 w)) :=
  (loopLaw (fun h => (PMF.uniformOfFintype (Equiv.Perm (Fin g.qRD.μ))).bind
      (KB g J O Ro h)) (τB g.qBL) g.q.B []).bind fun p =>
    if GoodFrom (GBL g cn) [] p.1 ∧ cnB cn p.1 + 1 < 2 ^ w * 2 ^ w ∧
        G180 O g (cnB cn p.1) (memF g.qBL 0 (memL g β hβ J t Ro xP fun _ => 1) p.1) then
      ((Λ180 O g (baseB r p.1) (cnB cn p.1)
        (memF g.qBL 0 (memL g β hβ J t Ro xP fun _ => 1) p.1)).map (addT p.2)).map some
    else PMF.pure none
include hg ht in
theorem lam170_latent_ge (O : Oracle w) (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (xP : Mem w)
    (r : Regs w 990) (cn : ℕ)
    (hNF : ∀ (j : Fin g.q.B) (σ : Equiv.Perm (Fin g.q.μ)),
      none ∉ (g.MB.run O g.fuBn Wb (loadArr (Xb g J Ro j ∘ ⇑σ))).support) :
    (piF g.qRD.B fun _ => PMF.uniformOfFintype (Equiv.Perm (Fin g.qRD.μ))).bind (fun ϖ =>
        L170 O g r cn (memL g β hβ J t Ro xP ϖ)) =
      L170L g β hβ J t O Ro xP r cn := by
  classical
  have hcont : ∀ ϖ : Fin g.qRD.B → Equiv.Perm (Fin g.qRD.μ),
      L170 O g r cn (memL g β hβ J t Ro xP ϖ) =
      (loopLaw (fun h => KB g J O Ro h (extF 1 ϖ (h.length - ([] : List (Res w)).length)))
          (τB g.qBL) g.q.B []).bind (fun p =>
        if GoodFrom (GBL g cn) [] p.1 ∧ cnB cn p.1 + 1 < 2 ^ w * 2 ^ w ∧
            G180 O g (cnB cn p.1) (memF g.qBL 0 (memL g β hβ J t Ro xP fun _ => 1) p.1) then
          ((Λ180 O g (baseB r p.1) (cnB cn p.1)
            (memF g.qBL 0 (memL g β hβ J t Ro xP fun _ => 1) p.1)).map (addT p.2)).map some
        else PMF.pure none) := by
    intro ϖ
    unfold L170
    rw [loopLaw_congr _ (fun h => KB g J O Ro h (extF 1 ϖ (h.length - ([] : List (Res w)).length)))
      _ _ g.q.B [] (fun h _ hh => ⟨?_, rfl⟩)]
    · refine CombX.Junk2.bind_congr_supp _ _ _ fun p hp => ?_
      have hl := loopLaw_length _ _ g.q.B [] p hp
      simp only [List.length_nil, Nat.zero_add] at hl
      have hm : memF g.qBL 0 (memL g β hβ J t Ro xP ϖ) p.1 =
          memF g.qBL 0 (memL g β hβ J t Ro xP fun _ => 1) p.1 :=
        memF_agree g.qBL p.1 0 _ _ fun a ha => memL_out g β hβ J t Ro xP ϖ _ a (by
          have eA : g.qBL.bA = g.q.binA := rfl
          have eS : g.qBL.st = g.q.st := rfl
          rw [eA, eS, hl, Nat.zero_add, Nat.mul_zero, Nat.add_zero] at ha; exact ha)
      have hG := gb_eq g hg β hβ J t ht O Ro xP ϖ cn hNF
      by_cases hc : GoodFrom (GBL g cn) [] p.1 ∧ cnB cn p.1 + 1 < 2 ^ w * 2 ^ w ∧
          G180 O g (cnB cn p.1) (memF g.qBL 0 (memL g β hβ J t Ro xP fun _ => 1) p.1)
      · rw [if_pos hc, if_pos (by rw [hG, hm]; exact hc), hm]
      · rw [if_neg hc, if_neg (by rw [hG, hm]; exact hc)]
    · simp only [List.length_nil, Nat.zero_add] at hh
      simp only [List.length_nil, Nat.sub_zero, KB, dif_pos hh, extF]
      have hh' : h.length < g.qRD.B := hh
      rw [dif_pos hh']
      exact bin_kappa g hg β hβ J t ht O Ro ϖ xP h hh
  simp only [hcont]
  unfold L170L
  exact loop_piF 1 _ (KB g J O Ro) (τB g.qBL) g.q.B [] _
end lat
end CombX.LatGe
end
section
set_option autoImplicit false
namespace CombX.PreGe
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Place CombX.Compact CombX.RDLoop CombX.Loop CombX.LoopNF SmallX.EmbedR960 PerfORAM CombX.CallGe CombX.LoopGe CombX.BuildG CombX.BuildPh
open OblivCircuit (Circuit Rec readRecs loadRecs)
variable {w : ℕ}
section call
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w)
theorem circPh_ge (hP : CtlDep P) (cl : CallS w) (hC : cl.C < 2 ^ w * 2 ^ w) (cc : Circ w)
    (hM : cl.M = embedR cc) (hlen : cc.length < 2 ^ w * 2 ^ w)
    (hk : OblivCircuit.Circuit.MaxArity cc 512) (hm : OblivCircuit.Circuit.MaxSample cc (2 ^ w))
    (h2k : ∀ g ∈ cc, 2 * g.k + 2 < 2 ^ w) (hadr : ∀ g ∈ cc, ∀ i, g.addr i < cl.Sp)
    (pc pc1 pc2 : ℕ) (hret : ∀ x, cl.ret x = setPc x pc2)
    (r0 : Regs w 990) (q : ℕ) (f k b c : Word w) (cn : ℕ) (hcn : cn < 2 ^ w * 2 ^ w)
    (f2 : ℕ) (mem : Mem w)
    (hPr : P (aS r0 pc q f k b c cn) = none)
    (hc : ctl0 (aS r0 pc q f k b c cn) =
      .sample 1 Nat.one_pos (fun _ => winS (aS r0 pc q f k b c cn) (fun _ => Word.zero w : Regs w 960) pc1))
    (hD : D (aS (ext r0 (fun _ => Word.zero w : Regs w 960)) pc1 q f k b c cn) = false)
    (hPs : P (aS (ext r0 (fun _ => Word.zero w : Regs w 960)) pc1 q f k b c cn) = some cl)
    (hbud : cn + 2 * OblivCircuit.Circuit.cost cc ≤ cl.C) :
    LeS ((PMF.uniformOfFintype (OblivCircuit.Circuit.Tape cc)).bind fun t =>
        ((gM P D Cm Sm ctl0).run O f2
          (aS (ext r0 (setIdx (fun _ => Word.zero w : Regs w 960) cc.length)) pc2 q f k b c
            (cn + 2 * OblivCircuit.Circuit.cost cc))
          (merge cl.base cl.Sp mem (OblivCircuit.Circuit.run cc t (view cl.base cl.Sp mem)))).map
          (Machine.appendOut (relT cl.base (SmallX.EmbedR960.circTrace cc))))
      ((gM P D Cm Sm ctl0).run O
        (1 + ((2 * OblivCircuit.Circuit.cost cc + 2 * cc.length + 1) + 1 + f2))
        (aS r0 pc q f k b c cn) mem) := by
  classical
  have hlenT : (circTrace cc).length = 2 * OblivCircuit.Circuit.cost cc := circTrace_length cc
  have he : cl.M.run O (2 * OblivCircuit.Circuit.cost cc + 2 * cc.length + 1)
      (fun _ => Word.zero w : Regs w 960) (view cl.base cl.Sp mem) =
      (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape cc)).map fun t =>
        some ((fun t => (setIdx (fun _ => Word.zero w : Regs w 960) cc.length,
          OblivCircuit.Circuit.run cc t (view cl.base cl.Sp mem), circTrace cc)) t) := by
    rw [hM]; exact CircCall.embedR_run cc O hlen hk hm h2k _
  have := callPh_ge (Cm := Cm) (Sm := Sm) O hP cl hC pc pc1 pc2 hret
    (fun _ => Word.zero w : Regs w 960) r0 q f k b c cn hcn _ f2 mem hPr hc hD hPs _ _ he
  refine leS_trans ?_ this
  refine leS_bind _ _ _ fun t => ?_
  have hcond : (∀ e ∈ circTrace cc, e.2 < cl.Sp) ∧ cn + (circTrace cc).length ≤ cl.C := by
    refine ⟨fun e he' => ?_, by rw [hlenT]; exact hbud⟩
    simp only [circTrace, List.mem_flatMap] at he'
    obtain ⟨g, hg, he'⟩ := he'
    simp only [gateTrace, List.mem_append, List.mem_map, List.mem_range] at he'
    rcases he' with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
      · simp only [addrN, dif_pos hi]; exact hadr g hg _
  dsimp only
  rw [if_pos hcond, hlenT]
  exact leS_refl _
theorem compPh_ge (hP : CtlDep P) (cl : CallS w) (hC : cl.C < 2 ^ w * 2 ^ w) (n : ℕ)
    (hn : n < 2 ^ w) (hw : 16 ≤ w)
    (hM : cl.M = embedR (ccTC w n)) (hlen : (ccTC w n).length < 2 ^ w * 2 ^ w)
    (hSp : 3 * n + (cTC w n).cost ≤ cl.Sp)
    (pc pc1 pc2 : ℕ) (hret : ∀ x, cl.ret x = setPc x pc2)
    (r0 : Regs w 990) (q : ℕ) (f k b c : Word w) (cn : ℕ) (hcn : cn < 2 ^ w * 2 ^ w)
    (f2 : ℕ) (mem : Mem w)
    (hz : ∀ a, 3 * n ≤ a → a < 3 * n + (cTC w n).cost → mem (cl.base + a) = Word.zero w)
    (hPr : P (aS r0 pc q f k b c cn) = none)
    (hc : ctl0 (aS r0 pc q f k b c cn) =
      .sample 1 Nat.one_pos (fun _ => winS (aS r0 pc q f k b c cn) (fun _ => Word.zero w) pc1))
    (hD : D (aS (ext r0 (fun _ => Word.zero w : Regs w 960)) pc1 q f k b c cn) = false)
    (hPs : P (aS (ext r0 (fun _ => Word.zero w : Regs w 960)) pc1 q f k b c cn) = some cl)
    (hbud : cn + 2 * (ccTC w n).cost ≤ cl.C) :
    LeS (((gM P D Cm Sm ctl0).run O f2
          (aS (ext r0 (setIdx (fun _ => Word.zero w) (ccTC w n).length)) pc2 q f k b c
            (cn + 2 * (ccTC w n).cost))
          (merge cl.base cl.Sp mem (writeRecs (view cl.base cl.Sp mem) 0
            (readRecs w 3 n 0 (view cl.base cl.Sp mem) ∘
              σTC w n (mks (readRecs w 3 n 0 (view cl.base cl.Sp mem))))))).map
        (Machine.appendOut (relT cl.base (SmallX.EmbedR960.circTrace (ccTC w n)))))
      ((gM P D Cm Sm ctl0).run O
        (1 + ((2 * (ccTC w n).cost + 2 * (ccTC w n).length + 1) + 1 + f2))
        (aS r0 pc q f k b c cn) mem) := by
  have hzv : ∀ a, 3 * n ≤ a → a < 3 * n + (cTC w n).cost →
      view cl.base cl.Sp mem a = Word.zero w := by
    intro a h1 h2; unfold view; rw [if_pos (by omega)]; exact hz a h1 h2
  have hrun : ∀ t, (ccTC w n).run t (view cl.base cl.Sp mem) =
      writeRecs (view cl.base cl.Sp mem) 0 (readRecs w 3 n 0 (view cl.base cl.Sp mem) ∘
        σTC w n (mks (readRecs w 3 n 0 (view cl.base cl.Sp mem)))) :=
    fun t => ccTC_run n hn t _ hzv
  have hadr : ∀ g ∈ ccTC w n, ∀ i, g.addr i < cl.Sp := fun g hg i => by
    have := placeC_addr (cTC w n) 3 n g hg i; omega
  have hk : (ccTC w n).MaxArity 512 := fun g hg =>
    (placeC_arity (cTC_arity w n) (by norm_num) 3 n g hg).trans (by norm_num)
  have hm : (ccTC w n).MaxSample (2 ^ w) := fun g hg => by
    have := (placeC_sample (M := 1) (fun g hg => (cTC_det w n g hg).le) le_rfl 3 n) g hg
    exact this.trans Nat.one_le_two_pow
  have h2k : ∀ g ∈ ccTC w n, 2 * g.k + 2 < 2 ^ w := fun g hg => by
    have := hk g hg
    have : 2 ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have := circPh_ge (Cm := Cm) (Sm := Sm) O hP cl hC (ccTC w n) hM hlen hk hm h2k hadr pc pc1 pc2 hret r0 q f k b c cn hcn
    f2 mem hPr hc hD hPs hbud
  simp_rw [hrun] at this
  rw [PMF.bind_const] at this
  exact this
end call
theorem goodFrom_len {α : Type} (N : ℕ) :
    ∀ (s h : List α), h.length + s.length ≤ N → GoodFrom (fun (h : List α) (_ : α) => h.length < N) h s := by
  intro s
  induction s with
  | nil => intro h _; trivial
  | cons x s ih =>
    intro h hl
    simp only [List.length_cons] at hl
    exact ⟨by omega, ih _ (by simp; omega)⟩
section loop
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (q : RDP) (hw : 16 ≤ w)
  (hP : CtlDep P) (hD : ∀ s, pcv s ≠ 0 → D s = false)
  (hph : ∀ s, (pcv s = 150 ∨ pcv s = 152) → P s = none ∧ ctl0 s = ctlRD q s)
  (hsel : ∀ s, pcv s = 151 → (s iR).val < q.B → P s = some (rdCall q (s iR).val))
  (hBw : q.B < 2 ^ w) (hCw : q.C < 2 ^ w * 2 ^ w)
  (hlen : (ccRD w q.μ).length < 2 ^ w * 2 ^ w)
  (hSp : 3 * q.μ + (cRD w q.μ).cost ≤ q.st)
  (r0 : Regs w 990) (c0 : ℕ) (hbud : c0 + q.B * (2 * (ccRD w q.μ).cost) < q.C)
include hw hP hD hph hsel hBw hCw hlen hSp hbud
theorem iterRD_ge (m : Mem w) (h : List (OblivCircuit.Circuit.Tape (ccRD w q.μ)))
    (hh : h.length < q.B) (F : ℕ) :
    LeS ((PMF.uniformOfFintype (OblivCircuit.Circuit.Tape (ccRD w q.μ))).bind fun x =>
        ((gM P D Cm Sm ctl0).run O F (stRD q r0 c0 m (h ++ [x])).1
          (stRD q r0 c0 m (h ++ [x])).2).map
          (Machine.appendOut (relT (q.binA + q.st * h.length) (circTrace (ccRD w q.μ)))))
      ((gM P D Cm Sm ctl0).run O (fuRD w q.μ + F) (stRD q r0 c0 m h).1 (stRD q r0 c0 m h).2) := by
  set j := h.length with hj
  set cn := c0 + j * (2 * (ccRD w q.μ).cost) with hcn
  set r := baseRD q r0 h with hr
  set z := Word.zero w with hz
  have hcost : j * (2 * (ccRD w q.μ).cost) + 2 * (ccRD w q.μ).cost ≤
      q.B * (2 * (ccRD w q.μ).cost) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hh
  have hcnw : cn < 2 ^ w * 2 ^ w := by omega
  have hjv : (wd w j).val = j := Nat.mod_eq_of_lt (by omega)
  have hpc : ∀ pc : ℕ, pc < 65536 → ∀ (r' : Regs w 990) (q' : ℕ) (f k b c : Word w) (cn : ℕ),
      pcv (aS r' pc q' f k b c cn) = pc := fun pc h r' q' f k b c cn => aS_pcv hw _ _ _ _ _ _ _ _ h
  have g := aS_get (w := w)
  have hk : (ccRD w q.μ).MaxArity 512 := fun g hg =>
    (placeC_arity (cRD_arity w q.μ) (by norm_num) 3 q.μ g hg).trans (by norm_num)
  have hm : (ccRD w q.μ).MaxSample (2 ^ w) :=
    placeC_sample (cRD_sample w q.μ) Nat.one_le_two_pow 3 q.μ
  have h2k : ∀ g ∈ ccRD w q.μ, 2 * g.k + 2 < 2 ^ w := fun g hg => by
    have := hk g hg
    have : 2 ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have hadr : ∀ g ∈ ccRD w q.μ, ∀ i, g.addr i < (rdCall (w := w) q j).Sp := fun g hg i => by
    have := placeC_addr (cRD w q.μ) 3 q.μ g hg i; simp only [rdCall]; omega
  have hP0 := hph (aS r 150 j z z z z cn) (Or.inl (hpc 150 (by norm_num) _ _ _ _ _ _ _))
  have hc : ctl0 (aS r 150 j z z z z cn) =
      .sample 1 Nat.one_pos (fun _ => winS (aS r 150 j z z z z cn) (fun _ => Word.zero w) 151) := by
    rw [hP0.2]; unfold ctlRD
    simp only [hpc 150 (by norm_num), (g _ _ _ _ _ _ _ _).2.1, hjv, if_true, if_pos hh]
  have hD1 : D (aS (ext r (fun _ => Word.zero w : Regs w 960)) 151 j z z z z cn) = false :=
    hD _ (by rw [hpc 151 (by norm_num)]; norm_num)
  have hPs : P (aS (ext r (fun _ => Word.zero w : Regs w 960)) 151 j z z z z cn) =
      some (rdCall q j) := by
    rw [hsel _ (hpc 151 (by norm_num) _ _ _ _ _ _ _) (by rw [(g _ _ _ _ _ _ _ _).2.1, hjv]; omega),
      (g _ _ _ _ _ _ _ _).2.1, hjv]
  have hskip : ∀ (m' : Mem w) (F' : ℕ),
      (gM P D Cm Sm ctl0).run O (1 + F')
        (aS (ext r (riRD w q.μ)) 152 j z z z z (cn + 2 * (ccRD w q.μ).cost)) m' =
      (gM P D Cm Sm ctl0).run O F'
        (aS (ext r (riRD w q.μ)) 150 (j + 1) z z z z (cn + 2 * (ccRD w q.μ).cost)) m' := by
    intro m' F'
    have hP2 := hph (aS (ext r (riRD w q.μ)) 152 j z z z z (cn + 2 * (ccRD w q.μ).cost))
      (Or.inr (hpc 152 (by norm_num) _ _ _ _ _ _ _))
    have e : ctl0 (aS (ext r (riRD w q.μ)) 152 j z z z z (cn + 2 * (ccRD w q.μ).cost)) =
        .sample 1 Nat.one_pos (fun _ => setT (aS (ext r (riRD w q.μ)) 152 j z z z z
          (cn + 2 * (ccRD w q.μ).cost)) 150 (j + 1) z z z z) := by
      rw [hP2.2]; unfold ctlRD
      simp only [hpc 152 (by norm_num), (g _ _ _ _ _ _ _ _).2.1, hjv]
      rfl
    have d := stepS (Cm := Cm) (Sm := Sm) O hw hD (ext r (riRD w q.μ)) 152 j z z z z
      (cn + 2 * (ccRD w q.μ).cost) m' 150 (j + 1) (by norm_num) (by norm_num) hP2.1 (by omega)
      z z z z e
    rw [run_det d]
    conv_rhs => rw [← PMF.map_id ((gM P D Cm Sm ctl0).run O F' _ m')]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
  have hnext : ∀ x, stRD q r0 c0 m (h ++ [x]) =
      (aS (ext r (riRD w q.μ)) 150 (j + 1) z z z z (cn + 2 * (ccRD w q.μ).cost),
        stepM q j x (memRD q m h)) := by
    intro x
    rw [stRD_def, memRD_snoc, ← baseRD_snoc q r0 h x]
    simp only [List.length_append, List.length_singleton, Prod.mk.injEq, and_true]
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    exact ⟨rfl, rfl⟩
  have hri : (setIdx (fun _ => Word.zero w) (ccRD w q.μ).length : Regs w 960) = riRD w q.μ := rfl
  have hcp := circPh_ge (Cm := Cm) (Sm := Sm) O hP (rdCall q j) hCw (ccRD w q.μ) rfl hlen hk hm h2k
    hadr 150 151 152 (fun x => rfl) r j z z z z cn hcnw (1 + F) (memRD q m h) hP0.1 hc hD1 hPs
    (by simp only [rdCall]; omega)
  unfold fuRD
  rw [show 1 + ((2 * (ccRD w q.μ).cost + 2 * (ccRD w q.μ).length + 1) + 1 + 1) + F =
    1 + ((2 * (ccRD w q.μ).cost + 2 * (ccRD w q.μ).length + 1) + 1 + (1 + F)) by ring]
  have h0 : stRD q r0 c0 m h = (aS r 150 j z z z z cn, memRD q m h) := stRD_def q r0 c0 m h
  rw [h0]
  refine leS_trans ?_ hcp
  refine leS_bind _ _ _ fun x => ?_
  rw [hri, hskip, hnext]
  exact leS_refl _
theorem rdPhase_ge (m : Mem w) (F : ℕ) :
    LeS ((loopLaw (fun _ => PMF.uniformOfFintype (OblivCircuit.Circuit.Tape (ccRD w q.μ)))
        (fun h _ => relT (q.binA + q.st * h.length) (circTrace (ccRD w q.μ))) q.B []).bind
        fun p => ((gM P D Cm Sm ctl0).run O F (exRD q r0 c0 m p.1).1
          (exRD q r0 c0 m p.1).2).map (Machine.appendOut p.2))
      ((gM P D Cm Sm ctl0).run O (q.B * fuRD w q.μ + (1 + F))
        (aS r0 150 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) c0) m) := by
  classical
  have hL : ∀ p ∈ (loopLaw (fun _ => PMF.uniformOfFintype (OblivCircuit.Circuit.Tape (ccRD w q.μ)))
      (fun h _ => relT (q.binA + q.st * h.length) (circTrace (ccRD w q.μ))) q.B []).support,
      p.1.length = q.B := fun p hp => by
    rw [loopLaw_length _ _ _ _ p hp]; simp
  have := run_loop_ge (gM P D Cm Sm ctl0) O (stRD q r0 c0 m)
    (fun _ => PMF.uniformOfFintype (OblivCircuit.Circuit.Tape (ccRD w q.μ)))
    (fun h _ => relT (q.binA + q.st * h.length) (circTrace (ccRD w q.μ))) (fuRD w q.μ)
    (fun h _ => h.length < q.B) (fun h F' => by
      by_cases hh : h.length < q.B
      · simp only [if_pos hh]
        exact iterRD_ge O q hw hP hD hph hsel hBw hCw hlen hSp r0 c0 hbud m h hh F'
      · simp only [if_neg hh, PMF.bind_const]
        exact leS_none _) q.B [] (1 + F)
  have h0 : stRD q r0 c0 m [] = (aS r0 150 0 (Word.zero w) (Word.zero w) (Word.zero w)
      (Word.zero w) c0, m) := by simp [stRD_def, baseRD, memRD]
  rw [h0] at this
  refine leS_trans ?_ this
  refine leS_bind_supp _ _ _ fun p hp => ?_
  simp only [List.length_nil, List.drop_zero]
  rw [if_pos (goodFrom_len q.B p.1 [] (by simp [hL p hp])),
    rdExit O q hw hP hD hph hsel hBw hCw hlen hSp r0 c0 hbud m p.1 (hL p hp)]
  exact leS_refl _
end loop
section tails
variable {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (g : BG w) (hc : BCtl g P ctl0 Cm Sm)
  (hg : BGOK g)
include hc hg in
theorem t150_ge (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hb : cn + KRD g < g.C)
    (K : List (OblivCircuit.Circuit.Tape (ccRD w g.qRD.μ)) → PMF (Option (R3 w)))
    (hK : ∀ p ∈ (lawRD g).support, LeS (K p.1) ((gM P dn Cm Sm ctl0).run O (F160 g)
      (sA (baseRD g.qRD r p.1) 160 (cn + KRD g)) (memRD g.qRD mem p.1))) :
    LeS ((lawRD g).bind fun p => (K p.1).map (Option.map (addT p.2)))
      ((gM P dn Cm Sm ctl0).run O (F150 g) (sA r 150 cn) mem) := by
  have hw := hc.hw
  have e := rdPhase_ge (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O) (q := g.qRD)
    (hw := hw) (hP := hc.hP) (hD := fun s h => dn_of_pcv s h)
    (hph := fun s hs => by
      have hs1 : 100 ≤ pcv s := by rcases hs with h | h <;> omega
      have hs2 : pcv s ≤ 240 := by rcases hs with h | h <;> omega
      have hsel : selG g s = none := by rcases hs with h | h <;> simp [selG, h]
      refine ⟨by rw [hc.sel s hs1 hs2, hsel], ?_⟩
      rw [hc.ctl s hs1 hs2 hsel]; rcases hs with h | h <;> simp [ctlG, h])
    (hsel := fun s hs hb => by
      rw [hc.sel s (by omega) (by omega)]; simp [selG, hs, show (s iR).val < g.q.B from hb])
    (hBw := hg.hBw) (hCw := hg.hC) (hlen := hg.hlRD) (hSp := hg.hSpRD) (r0 := r) (c0 := cn)
    (hbud := hb) (m := mem) (F := F160 g)
  rw [show aS r 150 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 150 cn
    from rfl] at e
  rw [F150]
  refine leS_trans ?_ e
  refine leS_bind_supp _ _ _ fun p hp => ?_
  exact leS_map _ _ (hK p hp) _
include hc hg in
theorem t140_ge (r : Regs w 990) (cn : ℕ) (mem : Mem w)
    (hz0 : ∀ a, 3 * g.q.n ≤ a → a < 3 * g.q.n + (cTC w g.q.n).cost → mem (g.q.ovA + a) = Word.zero w)
    (hb : cn + 2 * (ccTC w g.q.n).cost ≤ g.C) (K : PMF (Option (R3 w)))
    (hK : LeS K ((gM P dn Cm Sm ctl0).run O (F150 g)
      (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccTC w g.q.n).length)) 150
        (cn + 2 * (ccTC w g.q.n).cost)) (mT g mem))) :
    LeS (K.map (Option.map (addT (relT g.q.ovA (circTrace (ccTC w g.q.n))))))
      ((gM P dn Cm Sm ctl0).run O (F140 g) (sA r 140 cn) mem) := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 140 cn (by norm_num)
  have hsel : selG g (sA r 140 cn) = none := by simp [selG, hpc]
  have hpc1 := aS_pcv hw (ext r (fun _ => Word.zero w : Regs w 960)) 141 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  have e := compPh_ge (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) O
    hc.hP g.cT hg.hC g.q.n hg.hnw hw rfl hg.hlT hg.hSpT 140 141 150 (fun _ => rfl)
    r 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn
    (by have := hg.hC; omega) (F150 g) mem hz0
    (by rw [hc.sel _ (by rw [← sA_eq, hpc]; omega) (by rw [← sA_eq, hpc]; omega)]; exact hsel)
    (by
      rw [← sA_eq, hc.ctl _ (by rw [hpc]; omega) (by rw [hpc]; omega) hsel]
      simp [ctlG, hpc, entO])
    (dn_of_pcv _ (by rw [hpc1]; norm_num))
    (by rw [hc.sel _ (by omega) (by omega)]; simp [selG, hpc1])
    hb
  rw [show aS r 140 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 140 cn
    from rfl] at e
  rw [F140]
  refine leS_trans ?_ e
  exact leS_map _ _ hK _
end tails
end CombX.PreGe
end
section
set_option autoImplicit false
namespace CombX.LatGe2
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.CallGe CombX.LoopGe CombX.BuildGe CombX.LatGe CombX.PreGe SmallX.EmbedR960 OblivRAMLib.Machine CombX.Wrap CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall
open OblivCircuit (Rec readRecs Circuit)
variable {w : ℕ}
section lat
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ) (ht : t.length = g.q.B) (hK : ∀ x ∈ t, x < 2 ^ w)
def NFL (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) : Prop :=
  none ∉ (g.MP.run O g.fuP Wb (loadArr (pIn g β J t π))).support ∧
  ∀ (j : Fin g.q.B) (σ : Equiv.Perm (Fin g.q.μ)),
    none ∉ (g.MB.run O g.fuBn Wb (loadArr (Xb g J (RoJ g β hβ π t) j ∘ ⇑σ))).support
open Classical in
noncomputable def L160L (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (r : Regs w 990) (cn : ℕ) :
    PMF (Option (R3 w)) :=
  if NFL g β hβ J t O π then
  (nfLaw dRes (g.MP.run O g.fuP Wb (loadArr (pIn g β J t π)))).bind fun x =>
    if (∀ e ∈ x.2.2, e.2 < g.SpP) ∧ cn + x.2.2.length ≤ g.C then
      (L170L g β hβ J t O (RoJ g β hβ π t) x.2.1 (ext r x.1) (cn + x.2.2.length)).map
        (Option.map (addT (relT g.q.ovA x.2.2)))
    else PMF.pure none
  else PMF.pure none
theorem zr_withBins (hg : BGOK g) (m : Mem w) (y : ℕ → Fin g.qRD.μ → Rec w 3) (hz : Zr g m) :
    Zr g (withBins g.qRD m y) := by
  intro a h1 h2
  rw [withBins_out g.qRD m y a (Or.inl (by
    have := zr_binA g hg; show a < g.q.binA; omega))]
  exact hz a h1 h2
section tails
variable {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (hc : BCtl g P ctl0 Cm Sm)
include hc hg ht hK in
theorem lam160_latent_ge (hw : 1 ≤ w)
    (hG : ∀ j < g.q.B, Lf t j ≤ CombX.RouteA.cntL β g.q.n j ∧ Lf t j ≤ g.q.μ)
    (hs : t.sum = g.q.nK) (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (r : Regs w 990) (cn : ℕ)
    (hcn : cn < 2 ^ w * 2 ^ w) (hZ : Zr g (mC g β hβ J t (RoJ g β hβ π t))) :
    LeS (L160L g β hβ J t O π r cn)
      ((piF g.qRD.B fun _ => PMF.uniformOfFintype (Equiv.Perm (Fin g.qRD.μ))).bind (fun ϖ =>
        (gM P dn Cm Sm ctl0).run O (F160 g) (sA r 160 cn)
          (withBins g.qRD (mC g β hβ J t (RoJ g β hβ π t)) (Yv g J (RoJ g β hβ π t) ϖ)))) := by
  classical
  by_cases hnf : NFL g β hβ J t O π
  swap
  · unfold L160L; rw [if_neg hnf]; exact leS_none _
  obtain ⟨hPnf, hNF⟩ := hnf
  have hv : ∀ ϖ, view g.q.ovA g.SpP (withBins g.qRD (mC g β hβ J t (RoJ g β hβ π t))
      (Yv g J (RoJ g β hβ π t) ϖ)) = loadArr (pIn g β J t π) := fun ϖ =>
    pile_view_latent g hg β hβ J t ht hK hw hG hs π _
  have hrun : ∀ ϖ, runP O g (withBins g.qRD (mC g β hβ J t (RoJ g β hβ π t))
      (Yv g J (RoJ g β hβ π t) ϖ)) =
      (nfLaw dRes (g.MP.run O g.fuP Wb (loadArr (pIn g β J t π)))).map (fun x => some (id x)) := by
    intro ϖ
    unfold runP
    rw [hv ϖ]
    exact nf_eq dRes _ hPnf
  have e1 := fun ϖ => t160_ge O g hc hg r cn _ (zr_withBins g hg _ _ hZ) hcn _ id (hrun ϖ)
  refine leS_trans ?_ (leS_bind _ _ _ e1)
  have e2 : ((piF g.qRD.B fun _ => PMF.uniformOfFintype (Equiv.Perm (Fin g.qRD.μ))).bind fun ϖ =>
      (nfLaw dRes (g.MP.run O g.fuP Wb (loadArr (pIn g β J t π)))).bind fun x =>
        if (∀ e ∈ (id x).2.2, e.2 < g.SpP) ∧ cn + (id x).2.2.length ≤ g.C then
          (L170 O g (ext r (id x).1) (cn + (id x).2.2.length)
            (merge g.q.ovA g.SpP (withBins g.qRD (mC g β hβ J t (RoJ g β hβ π t))
              (Yv g J (RoJ g β hβ π t) ϖ)) (id x).2.1)).map
            (Option.map (addT (relT g.q.ovA (id x).2.2)))
        else PMF.pure none) = L160L g β hβ J t O π r cn := by
    rw [PMF.bind_comm]
    unfold L160L
    rw [if_pos ⟨hPnf, hNF⟩]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    simp only [id]
    by_cases hcnd : (∀ e ∈ x.2.2, e.2 < g.SpP) ∧ cn + x.2.2.length ≤ g.C
    · simp only [if_pos hcnd]
      rw [← PMF.map_bind]
      congr 1
      exact lam170_latent_ge g hg β hβ J t ht O (RoJ g β hβ π t) x.2.1 (ext r x.1)
        (cn + x.2.2.length) hNF
    · simp only [if_neg hcnd, PMF.bind_const]
  rw [e2]
  exact leS_refl _
end tails
end lat
end CombX.LatGe2
end
section
set_option autoImplicit false
namespace CombX.JunkGe
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.Junk CombX.CallGe
open scoped ENNReal
variable {w K : ℕ}
def NoRd (A : ℕ → Prop) (t : Trace) : Prop := ∀ e ∈ t, e.1 = false → ¬ A e.2
noncomputable def filtJ (A : ℕ → Prop) (m₂ : Mem w) :
    Option (Regs w K × Mem w × Trace) → Option (Regs w K × Mem w × Trace) := by
  classical
  exact fun o => o.bind fun x => if NoRd A x.2.2 then some (x.1, fixM A m₂ x.2.2 x.2.1, x.2.2)
    else none
theorem leS_map_none {X Y : Type*} (μ : PMF X) (f : X → Option Y) (h : ∀ x ∈ μ.support, f x = none)
    (q : PMF (Option Y)) : LeS (μ.map f) q := by
  rw [map_congr_supp μ f (fun _ => none) h]
  intro y
  rw [PMF.map_apply]
  simp
theorem run_junk_ge (M : Machine w K) (O : Oracle w) (A : ℕ → Prop) :
    ∀ (f : ℕ) (r : Regs w K) (m₁ m₂ : Mem w), (∀ a, ¬ A a → m₁ a = m₂ a) →
      LeS ((M.run O f r m₁).map (filtJ A m₂)) (M.run O f r m₂) := by
  classical
  intro f
  induction f with
  | zero =>
    intro r m₁ m₂ _
    simp only [Machine.run, PMF.pure_map]
    exact leS_none _
  | succ f ih =>
    intro r m₁ m₂ hag
    cases hs : M.step r with
    | halt =>
      rw [run_succ_halt M O f r m₂ hs, run_succ_halt M O f r m₁ hs, PMF.pure_map]
      have e : filtJ A m₂ (some (r, m₁, ([] : Trace))) = some (r, m₂, []) := by
        simp only [filtJ, Option.bind_some, NoRd, List.not_mem_nil, false_implies, implies_true,
          if_true, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
        funext a
        simp only [fixM, List.not_mem_nil, not_false_eq_true, and_true]
        split_ifs with h
        · rfl
        · exact hag a h
      rw [e]
      exact leS_refl _
    | read b nx =>
      rw [run_succ_read M O f r m₂ hs, run_succ_read M O f r m₁ hs, PMF.map_comp]
      by_cases hb : A b
      · refine leS_map_none _ _ (fun o _ => ?_) _
        rcases o with _ | ⟨r1, m1, t1⟩
        · rfl
        · simp only [Function.comp_apply, Option.map_some, filtJ, Option.bind_some]
          rw [if_neg]
          intro hn
          exact hn (false, b) (by simp) rfl hb
      · rw [← hag b hb]
        have e : filtJ A m₂ ∘ Option.map (fun x : Regs w K × Mem w × Trace =>
            (x.1, x.2.1, (false, b) :: x.2.2)) =
            Option.map (fun x : Regs w K × Mem w × Trace => (x.1, x.2.1, (false, b) :: x.2.2)) ∘
              filtJ A m₂ := by
          funext o
          rcases o with _ | ⟨r1, m1, t1⟩
          · rfl
          · simp only [Function.comp_apply, Option.map_some, filtJ, Option.bind_some]
            have hiff : NoRd A ((false, b) :: t1) ↔ NoRd A t1 := by
              constructor
              · intro h e he; exact h e (List.mem_cons_of_mem _ he)
              · intro h e he he1
                rcases List.mem_cons.mp he with rfl | he
                · exact hb
                · exact h e he he1
            by_cases hc : NoRd A t1
            · rw [if_pos (hiff.mpr hc), if_pos hc]
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
              funext a
              simp only [fixM, List.mem_cons, Prod.mk.injEq, Bool.true_eq_false, false_and,
                false_or]
            · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]; rfl
        rw [e, ← PMF.map_comp]
        exact leS_map _ _ (ih _ m₁ m₂ hag) _
    | write b v nx =>
      rw [run_succ_write M O f r m₂ hs, run_succ_write M O f r m₁ hs, PMF.map_comp]
      have hag' : ∀ a, ¬ A a → Function.update m₁ b v a = Function.update m₂ b v a := by
        intro a ha
        by_cases e : a = b
        · subst e; simp
        · rw [Function.update_of_ne e, Function.update_of_ne e]; exact hag a ha
      have e : (M.run O f nx (Function.update m₁ b v)).map
          (filtJ A m₂ ∘ Option.map (fun x : Regs w K × Mem w × Trace =>
            (x.1, x.2.1, (true, b) :: x.2.2))) =
          ((M.run O f nx (Function.update m₁ b v)).map (filtJ A (Function.update m₂ b v))).map
            (Option.map (fun x : Regs w K × Mem w × Trace => (x.1, x.2.1, (true, b) :: x.2.2))) := by
        rw [PMF.map_comp]
        refine map_congr_supp _ _ _ fun o ho => ?_
        rcases o with _ | ⟨r1, m1, t1⟩
        · rfl
        · simp only [Function.comp_apply, Option.map_some, filtJ, Option.bind_some]
          have hiff : NoRd A ((true, b) :: t1) ↔ NoRd A t1 := by
            constructor
            · intro h e he; exact h e (List.mem_cons_of_mem _ he)
            · intro h e he he1
              rcases List.mem_cons.mp he with rfl | he
              · simp at he1
              · exact h e he he1
          by_cases hc : NoRd A t1
          · rw [if_pos (hiff.mpr hc), if_pos hc]
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
            funext a
            simp only [fixM, List.mem_cons, Prod.mk.injEq, true_and]
            by_cases ea : a = b
            · subst ea
              simp only [true_or, not_true_eq_false, and_false, if_false]
              split_ifs with h
              · have := run_frame M O f nx (Function.update m₁ a v) r1 m1 t1 ho a (by
                  intro e he he' hea
                  apply h.2
                  rcases e with ⟨eb, ea⟩
                  simp only at he' hea
                  subst he' hea
                  exact he)
                rw [this]; simp
              · rfl
            · simp only [ea, false_or]
              rw [Function.update_of_ne ea]
          · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]; rfl
      rw [e]
      exact leS_map _ _ (ih _ _ _ hag') _
    | sample k hk nx =>
      rw [run_succ_sample M O f r m₂ hs, run_succ_sample M O f r m₁ hs, PMF.map_bind]
      exact leS_bind _ _ _ fun i => ih _ _ _ hag
    | query x nx =>
      rw [run_succ_query M O f r m₂ hs, run_succ_query M O f r m₁ hs]
      exact ih _ _ _ hag
theorem leS_bind_sub {X γ : Type*} (p q : PMF (Option X)) (h : LeS p q)
    (G : Option X → PMF γ) (z : γ) :
    ∑' y, p (some y) * G (some y) z ≤ (q.bind G) z := by
  rw [PMF.bind_apply]
  calc ∑' y, p (some y) * G (some y) z ≤ ∑' y, q (some y) * G (some y) z :=
        ENNReal.tsum_le_tsum fun y => by gcongr; exact h y
    _ ≤ ∑' o, q o * G o z :=
        ENNReal.tsum_comp_le_tsum_of_injective (Option.some_injective X) (fun o => q o * G o z)
end CombX.JunkGe
end
section
set_option autoImplicit false
namespace CombX.Real140Ge
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.CallGe CombX.LoopGe CombX.BuildGe CombX.LatGe CombX.PreGe CombX.LatGe2 CombX.JunkGe CombX.JunkB CombX.Real140 CombX.Ctl CombX.Look CombX.LkB SmallX.EmbedR960 CombX.Wrap
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
variable {w : ℕ}
section sub
open Classical in
noncomputable def SG {X γ : Type*} (N : X → Prop) (G : Option X → PMF γ) (p : PMF (Option X))
    (z : γ) : ℝ≥0∞ :=
  ∑' x, p (some x) * (if N x then G (some x) z else 0)
end sub
section supp
theorem mem_supp_mapOpt {X Y : Type*} (μ : PMF (Option X)) (f : X → Y) (y : Y)
    (hy : some y ∈ (μ.map (Option.map f)).support) : ∃ x, some x ∈ μ.support ∧ y = f x := by
  rw [PMF.support_map] at hy
  obtain ⟨o, ho, e⟩ := hy
  cases o with
  | none => cases e
  | some x => exact ⟨x, ho, (Option.some.inj e).symm⟩
theorem noRd_of_PT (n : ℕ) (t : Trace) (h : PT n t) : NoRd (fun a => a < n) t :=
  fun e he _ hlt => by have := h e he; omega
theorem PT_trT (a0 : ℕ) (τ : ℕ → Trace) (hτ : ∀ i, PT a0 (τ i)) :
    ∀ k a, PT a0 (trT τ a k) := by
  intro k
  induction k with
  | zero => intro a; exact PT_nil a0
  | succ k ih => intro a; exact PT_append (hτ a) (ih (a + 1))
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ)
include hg in
theorem PT_tRD : PT (3 * g.q.n) (tRD g) := by
  unfold tRD
  refine PT_trT _ _ (fun i => PT_relT _ _ ?_ _) _ _
  have := n3_binA g hg
  show 3 * g.q.n ≤ g.q.binA + g.q.st * i
  omega
include hg in
theorem PT_L170L (O : Oracle w) (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (xP : Mem w)
    (r : Regs w 990) (cn : ℕ) (y : R3 w)
    (hy : some y ∈ (L170L g β hβ J t O Ro xP r cn).support) : PT (3 * g.q.n) y.2.2 := by
  classical
  unfold L170L at hy
  rw [PMF.mem_support_bind_iff] at hy
  obtain ⟨p, hp, hy⟩ := hy
  split_ifs at hy with hc
  · rw [PMF.support_map] at hy
    obtain ⟨y', hy', e⟩ := hy
    cases Option.some.inj e
    obtain ⟨x, hx, rfl⟩ := mem_map_addT _ _ _ hy'
    refine PT_addT x (loopLaw_PT _ _ _ (fun h z => PT_relT _ _ ?_ _) _ _ p hp)
      (hi180 O g hg _ _ _ x hx)
    have := n3_binA g hg
    show 3 * g.q.n ≤ g.q.binA + g.q.st * h.length
    omega
  · simp at hy
include hg in
theorem PT_L160L (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (r : Regs w 990) (cn : ℕ) (y : R3 w)
    (hy : some y ∈ (L160L g β hβ J t O π r cn).support) : PT (3 * g.q.n) y.2.2 := by
  classical
  unfold L160L at hy
  split_ifs at hy with hnf
  · rw [PMF.mem_support_bind_iff] at hy
    obtain ⟨x, -, hy⟩ := hy
    split_ifs at hy with hc
    · obtain ⟨y', hy', rfl⟩ := mem_supp_mapOpt _ _ _ hy
      exact PT_addT y' (PT_relT _ _ (n3_ovA g hg) _) (PT_L170L g hg β hβ J t O _ _ _ _ y' hy')
    · simp at hy
  · simp at hy
end supp
section real
variable {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (g : BG w) (hc : BCtl g P ctl0 Cm Sm)
  (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ) (ht : t.length = g.q.B) (hK : ∀ x ∈ t, x < 2 ^ w)
def N3 (g : BG w) (x : R3 w) : Prop := NoRd (fun a => a < 3 * g.q.n) x.2.2
noncomputable def Lat140 (O : Oracle w) (r : Regs w 990) (cn : ℕ) : PMF (Option (R3 w)) :=
  ((PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))).bind (fun π =>
    (L160L g β hβ J t O π (rB g (r140 g r)) (cn + 2 * (ccTC w g.q.n).cost + KRD g)).map
      (Option.map (addT (tRD g))))).map
    (Option.map (addT (relT g.q.ovA (circTrace (ccTC w g.q.n)))))
include hg in
theorem PT_Lat140 (r : Regs w 990) (cn : ℕ) (y : R3 w)
    (hy : some y ∈ (Lat140 g β hβ J t O r cn).support) : PT (3 * g.q.n) y.2.2 := by
  unfold Lat140 at hy
  obtain ⟨y1, hy1, rfl⟩ := mem_supp_mapOpt _ _ _ hy
  rw [PMF.mem_support_bind_iff] at hy1
  obtain ⟨π, -, hy1⟩ := hy1
  obtain ⟨y2, hy2, rfl⟩ := mem_supp_mapOpt _ _ _ hy1
  exact PT_addT _ (PT_relT _ _ (n3_ovA g hg) _)
    (PT_addT y2 (PT_tRD g hg) (PT_L160L g hg β hβ J t O π _ _ y2 hy2))
end real
end CombX.Real140Ge
end
section
set_option autoImplicit false
namespace CombX.BinsLat
open OblivRAM OblivHT OblivHT2 CombX.Call CombX.BuildG CombX.BuildPh CombX.Loop CombX.SubIn CombX.BinLat CombX.FictBins CombX.Roles CombX.CombSIn CombX.LkB CombX.StashPh
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem bin_build_law2 {K n fuel j m s L : ℕ} {M : Machine w K} {Λ : Type} [Fintype Λ] [Nonempty Λ]
    {act : Equiv.Perm (Fin n) → Equiv.Perm Λ}
    {lay : (Fin n → Option (OblivHTSpec.Bins j)) → Λ → Fin L → Option (Fin n)}
    {stp : (Fin n → Option (OblivHTSpec.Bins j)) → Λ → Fin m → Option (Fin n)}
    {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
    {θ' : (Fin L → Bool) → Z → Fin n → Option (Fin L)}
    {Rep : Oracle w → (Fin L → Option (Fin n)) → (Fin n → Elem w) → Regs w K → Mem w → Prop}
    {te : Trace} {LT : OblivHTSpec.Bins j → Trace}
    (S : OblivHTSpec.BinSpec M Hk fuel j m s L Λ act lay stp ν Z κE θ' Rep te LT)
    (O : Oracle w) (I : Fin n → Elem w) (hI : DistinctKeys I) (hG : OblivHTSpec.GoodC j s (Hk O) I)
    (d : Regs w K × Mem w × Trace) :
    ∃ μ : PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w K × Mem w),
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π =>
          nfLaw d (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ ⇑π)))) =
        μ.map (fun x => (x.2.2.1, x.2.2.2, x.2.1)) ∧
      μ.map (fun x => (x.1, x.2.1)) =
        (PMF.uniformOfFintype (Λ × Equiv.Perm (Fin m))).bind (fun l => ν.map fun t => (l, t)) ∧
      ∀ x ∈ μ.support,
        Rep O (lay (OblivHTSpec.hvec (OblivHTSpec.hsh j (Hk O)) I) x.1.1)
          (OblivHTSpec.dropS (OblivHTSpec.placedSet (stp (OblivHTSpec.hvec (OblivHTSpec.hsh j (Hk O)) I)
            x.1.1)) I) x.2.2.1 x.2.2.2 ∧
        readArrAt (3 * n) m x.2.2.2 =
          placeArr I (stp (OblivHTSpec.hvec (OblivHTSpec.hsh j (Hk O)) I) x.1.1 ∘ ⇑x.1.2) ∧
        ∀ (i : Fin m) (c : Fin 3), x.2.2.2 (3 * n + 3 * i.val + c.val) =
          encElem (placeArr I (stp (OblivHTSpec.hvec (OblivHTSpec.hsh j (Hk O)) I) x.1.1 ∘ ⇑x.1.2) i) c := by
  obtain ⟨μ, h1, h2, h3⟩ := S.build O I hI hG
  refine ⟨μ, ?_, h2, fun x hx => ⟨(h3 x hx).1, (h3 x hx).2,
    CombX.BinSpec.stash_cells S O I hI hG h1 (fun x hx => (h3 x hx).2) x hx⟩⟩
  have e : (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π =>
      nfLaw d (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ ⇑π)))) =
      nfLaw d ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π =>
        M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ ⇑π)))) := by
    unfold nfLaw; rw [PMF.map_bind]
  rw [e, h1]
  unfold nfLaw
  rw [PMF.map_comp]
  rfl
section bins
variable (g : BG w) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
  (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) {jB m s L : ℕ} {Λ : Type} [Fintype Λ] [Nonempty Λ]
  {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec g.MB HB g.fuBn jB m s L Λ act lay stp ν Z κE θ' Rep te LT)
  (O : Oracle w) (hG : ∀ j : Fin g.q.B, OblivHTSpec.GoodC jB s (HB O) (Xb g J Ro j))
include hJ S hG in
theorem bins_law (τ : List (Res w) → Res w → Trace) :
    ∃ μ : Fin g.q.B → PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w),
      (∀ j, (μ j).map (fun x => (x.1, x.2.1)) =
          (PMF.uniformOfFintype (Λ × Equiv.Perm (Fin m))).bind (fun l => ν.map fun t => (l, t)) ∧
        ∀ x ∈ (μ j).support,
          Rep O (lay (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J Ro j)) x.1.1)
            (OblivHTSpec.dropS (OblivHTSpec.placedSet
              (stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J Ro j)) x.1.1)) (Xb g J Ro j))
            x.2.2.1 x.2.2.2 ∧
          ∀ (i : Fin m) (c : Fin 3), x.2.2.2 (3 * g.q.μ + 3 * i.val + c.val) =
            encElem (stS g J Ro (stp := stp) (HB O) x.1.1 x.1.2 j i) c) ∧
      loopLaw (fun h => (PMF.uniformOfFintype (Equiv.Perm (Fin g.qRD.μ))).bind (KB g J O Ro h))
          τ g.q.B [] =
        loopLaw (fun h => if hh : h.length < g.q.B then
            (μ ⟨h.length, hh⟩).map (fun x => (x.2.2.1, x.2.2.2, x.2.1)) else PMF.pure dRes)
          τ g.q.B [] := by
  have hex : ∀ j : Fin g.q.B, ∃ μ : PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w),
      (PMF.uniformOfFintype (Equiv.Perm (Fin g.q.μ))).bind (fun π =>
          nfLaw dRes (g.MB.run O g.fuBn (setIn (fun _ => Word.zero w) buildCmd)
            (loadArr (Xb g J Ro j ∘ ⇑π)))) = μ.map (fun x => (x.2.2.1, x.2.2.2, x.2.1)) ∧
      μ.map (fun x => (x.1, x.2.1)) =
          (PMF.uniformOfFintype (Λ × Equiv.Perm (Fin m))).bind (fun l => ν.map fun t => (l, t)) ∧
      ∀ x ∈ μ.support,
          Rep O (lay (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J Ro j)) x.1.1)
            (OblivHTSpec.dropS (OblivHTSpec.placedSet
              (stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J Ro j)) x.1.1)) (Xb g J Ro j))
            x.2.2.1 x.2.2.2 ∧
          ∀ (i : Fin m) (c : Fin 3), x.2.2.2 (3 * g.q.μ + 3 * i.val + c.val) =
            encElem (stS g J Ro (stp := stp) (HB O) x.1.1 x.1.2 j i) c := by
    intro j
    obtain ⟨μ, h1, h2, h3⟩ := bin_build_law2 S O (Xb g J Ro j)
      (CombX.BadG.Xb_distinct g J hJ Ro j) (hG j) dRes
    exact ⟨μ, h1, h2, fun x hx => ⟨(h3 x hx).1, (h3 x hx).2.2⟩⟩
  choose μ h1 h2 h3 using hex
  refine ⟨μ, fun j => ⟨h2 j, h3 j⟩, ?_⟩
  refine CombX.LoopPi.loopLaw_congr _ _ _ _ g.q.B [] fun h _ hh => ⟨?_, rfl⟩
  simp only [List.length_nil, Nat.zero_add] at hh
  rw [dif_pos hh, ← h1]
  refine congrArg (PMF.bind _) (funext fun σ => ?_)
  unfold KB; rw [dif_pos hh]; rfl
end bins
end CombX.BinsLat
end
section
set_option autoImplicit false
open OblivCircuit (Circuit readRecs)
namespace CombX.CombBuild
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Ctl CombX.RouteAll CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.CopyORP SmallX.EmbedR960 PerfORAM CombX.Call CombX.BuildG CombX.BuildPh CombX.Loop CombX.SubIn CombX.BinLat CombX.FictBins CombX.Roles CombX.CombSIn CombX.LkB CombX.StashPh CombX.PileLat CombX.BinsLat CombX.Coarse CombX.PreSub CombX.RoleMem CombX.Real140
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem memF_hi (q : BLP w) (a : ℕ) :
    ∀ (h : List (Res w)) (k : ℕ) (mem : Mem w), q.bA + q.st * (k + h.length) ≤ a →
      memF q k mem h a = mem a := by
  intro h
  induction h with
  | nil => intro k mem _; rfl
  | cons x h ih =>
    intro k mem ha
    simp only [memF]
    simp only [List.length_cons] at ha
    rw [ih (k + 1) _ (by rw [show k + 1 + h.length = k + (h.length + 1) by ring]; exact ha)]
    unfold merge
    rw [if_neg]
    intro hc
    have : q.st * k + q.st ≤ q.st * (k + (h.length + 1)) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
theorem top_bC (g : BG w) (hg : BGOK g) : g.q.top ≤ g.bC := by
  have := hg.hSpT
  simp only [RL.top, BG.bC]; omega
theorem scr_bC (g : BG w) (hg : BGOK g) : g.q.binA + g.q.st * g.q.B ≤ g.bC := by
  have := top_bC g hg
  simp only [RL.top, RL.ovA, RL.scr] at this ⊢; omega
theorem mTJ_hi (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
    (π : Equiv.Perm (Fin g.q.n)) (t : List ℕ) (ht : t.length = g.q.B) (a : ℕ) (ha : g.bC ≤ a) :
    mTJ g β J π t a = Word.zero w := by
  have h1 := top_bC g hg
  show mT g (mRt g.q β (loadArr (J ∘ ⇑π)) t) a = Word.zero w
  unfold mT merge
  rw [if_neg (by simp only [BG.bC] at ha; omega)]
  rw [mRt_hi g hg β hβ _ t ht a (by omega)]
  unfold loadArr
  rw [dif_neg (by simp only [RL.top] at h1; omega)]
theorem memLat_hi (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B)
    (J : Fin g.q.n → Elem w) (t : List ℕ) (ht : t.length = g.q.B)
    (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (xP : Mem w)
    (ϖ : Fin g.qRD.B → Equiv.Perm (Fin g.qRD.μ)) (h : List (Res w)) (hh : h.length = g.q.B)
    (a : ℕ) (ha : g.bC ≤ a) :
    memF g.qBL 0 (memL g β hβ J t Ro xP ϖ) h a = Word.zero w := by
  have h2 := scr_bC g hg
  rw [memF_hi g.qBL a h 0 _ (by show g.q.binA + g.q.st * (0 + h.length) ≤ a; rw [hh, Nat.zero_add]; omega)]
  unfold memL merge
  rw [if_neg (by simp only [BG.bC] at ha; omega)]
  rw [withBins_out g.qRD _ _ a (Or.inr (by show g.q.binA + g.q.st * g.q.B ≤ a; omega))]
  unfold mC
  rw [Zm_ag g _ a (by have := top_bC g hg; simp only [RL.top] at this; omega)]
  exact mTJ_hi g hg β hβ J _ t ht a ha
theorem view180 (g : BG w) {mb cOff : ℕ} (hC : CGeo g mb cOff) (M : Mem w)
    (S : Fin g.q.B → Fin mb → Elem w)
    (hS : ∀ (j : Fin g.q.B) (i : Fin mb) (c : Fin 3),
      M (g.q.binA + g.q.st * j.val + 3 * g.q.μ + 3 * i.val + c.val) = encElem (S j i) c)
    (hz : ∀ a, g.bC ≤ a → M a = Word.zero w) :
    view g.bC g.SpC (mCp g.srcI g.dstI g.NI g.q.binA g.SpI M) = loadArr (combI S) := by
  rw [hC.hsrc, hC.hdst, hC.hNI, hC.hbC]
  exact combS_view g.q.binA cOff g.SpI g.SpC g.q.μ mb g.q.st g.q.B M S hC.hst hC.hcO hC.hSpI
    hC.hSpC hS (fun a h1 _ => hz _ (by rw [hC.hbC]; omega))
end CombX.CombBuild
end
section
set_option autoImplicit false
open OblivCircuit (Circuit readRecs)
namespace CombX.ExpORP
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Ctl CombX.RouteAll CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.CopyORP SmallX.EmbedR960 PerfORAM CombX.Call CombX.BuildG CombX.BuildPh CombX.StashPh CombX.CombSIn
variable {w : ℕ}
noncomputable def mEx (g : BG w) (mem : Mem w) (π₁ π₂ : Equiv.Perm (Fin g.m)) : Mem w :=
  mO (3 * g.q.n + 3 * g.m) (3 * g.m + bsz g.m) g.m
    (mO (3 * g.q.n) (6 * g.m + bsz g.m) g.m (mCp g.srcE g.dstE g.NE (3 * g.q.n) g.SpE mem) π₁) π₂
noncomputable def rF (g : BG w) (r : Regs w 990) (cn : ℕ) : Regs w 990 :=
  finS (ext (ext (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.NE))
      (setIdx (fun _ => Word.zero w : Regs w 960) g.o1.length))
      (setIdx (fun _ => Word.zero w : Regs w 960) g.o2.length))
    (cn + 2 * (2 * g.NE) + 2 * g.o1.cost + 2 * g.o2.cost)
theorem lam200_eq (g : BG w) (r : Regs w 990) (cn : ℕ) (mem : Mem w) :
    Λ200 g r cn mem =
      (PMF.uniformOfFintype (Equiv.Perm (Fin g.m))).bind fun π₁ =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin g.m))).bind fun π₂ =>
          PMF.pure (rF g r cn, mEx g mem π₁ π₂, tF g) := by
  unfold Λ200 Λ220 Λ230 Λ240
  simp only [PMF.map_bind, PMF.pure_map]
  refine congrArg (PMF.bind _) (funext fun π₁ => ?_)
  refine congrArg (PMF.bind _) (funext fun π₂ => ?_)
  rfl
theorem mEx_frame (g : BG w) {pB cB : ℕ} (hE : EGeo g pB cB) (mem : Mem w)
    (π₁ π₂ : Equiv.Perm (Fin g.m)) (a : ℕ) (ha : a < 3 * g.q.n ∨ 3 * g.q.n + 6 * g.m ≤ a) :
    mEx g mem π₁ π₂ a = mem a := by
  unfold mEx
  rw [mO_frame _ _ _ _ _ _ (by omega), mO_frame _ _ _ _ _ _ (by omega)]
  exact mCp_frame _ _ _ _ _ _ _ (fun i hi => by
    rw [hE.hNE] at hi; rw [hE.hdst i hi]; omega)
end CombX.ExpORP
end
section
set_option autoImplicit false
open OblivCircuit (Circuit readRecs)
namespace CombX.BinLift
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Ctl CombX.RouteAll CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.CopyORP SmallX.EmbedR960 PerfORAM CombX.Call CombX.BuildG CombX.BuildPh CombX.Loop CombX.SubIn CombX.BinLat CombX.FictBins CombX.Roles CombX.CombSIn CombX.LkB CombX.StashPh CombX.PileLat CombX.BinsLat CombX.CombBuild
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem loopLaw_map {α β : Type} (κ : List α → PMF α) (τ : List α → α → Trace)
    (κ' : List β → PMF β) (τ' : List β → β → Trace) (f : β → α)
    (hκ : ∀ h, κ (h.map f) = (κ' h).map f) (hτ : ∀ h y, τ (h.map f) (f y) = τ' h y) :
    ∀ k h, loopLaw κ τ k (h.map f) = (loopLaw κ' τ' k h).map (fun p => (p.1.map f, p.2)) := by
  intro k
  induction k with
  | zero => intro h; simp [loopLaw, PMF.pure_map]
  | succ k ih =>
    intro h
    simp only [loopLaw]
    rw [hκ, PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun y => ?_)
    simp only [Function.comp_apply]
    rw [show h.map f ++ [f y] = (h ++ [y]).map f by simp, ih, PMF.map_comp, PMF.map_comp, hτ]
    rfl
section bins
variable (g : BG w) (J : Fin g.q.n → Elem w) (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ)
  {jB m : ℕ} {Λ : Type} [Nonempty Λ]
  (μ : Fin g.q.B → PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w))
abbrev LRes (w : ℕ) (Λ : Type) (m : ℕ) := (Λ × Equiv.Perm (Fin m)) × Res w
def resOf (x : (Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w) : Res w :=
  (x.2.2.1, x.2.2.2, x.2.1)
noncomputable def κL (h : List (LRes w Λ m)) : PMF (LRes w Λ m) :=
  if hh : h.length < g.q.B then (μ ⟨h.length, hh⟩).map (fun x => (x.1, resOf x))
  else PMF.pure ((Classical.arbitrary Λ, 1), dRes)
theorem bins_lift (τ : List (Res w) → Res w → Trace) :
    loopLaw (fun h => if hh : h.length < g.q.B then (μ ⟨h.length, hh⟩).map resOf
        else PMF.pure dRes) τ g.q.B [] =
      (loopLaw (κL g μ) (fun h y => τ (h.map Prod.snd) y.2) g.q.B []).map
        (fun p => (p.1.map Prod.snd, p.2)) := by
  have := loopLaw_map (fun h => if hh : h.length < g.q.B then (μ ⟨h.length, hh⟩).map resOf
      else PMF.pure dRes) τ (κL g μ) (fun h y => τ (h.map Prod.snd) y.2) Prod.snd
    (fun h => by
      unfold κL
      simp only [List.length_map]
      split_ifs with hh
      · rw [PMF.map_comp]; rfl
      · rw [PMF.pure_map])
    (fun _ _ => rfl) g.q.B []
  simpa using this
end bins
end CombX.BinLift
end
section
set_option autoImplicit false
namespace CombX.GoodL
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.CallGe CombX.LoopGe CombX.BuildGe CombX.LatGe CombX.PreGe CombX.LatGe2 CombX.JunkGe CombX.JunkB CombX.Ctl CombX.Look CombX.LkB CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn SmallX.EmbedR960 CombX.Wrap
open OblivCircuit (Rec readRecs Circuit)
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem cuckoo_nf {K n fuel j m s : ℕ} {M : Machine w K}
    {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
    {St : (Fin n → Option (OblivHTSpec.Bins j)) → Finset (Fin n)} {tb te : Trace}
    {LT : OblivHTSpec.Bins j → Trace}
    (S : OblivHTSpec.CuckooSpec M Hk fuel j m s Rep St tb te LT)
    (O : Oracle w) (I : Fin n → Elem w) (hI : DistinctKeys I) (hG : OblivHTSpec.GoodC j s (Hk O) I) :
    none ∉ (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr I)).support ∧
    ∀ x, some x ∈ (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr I)).support →
      x.2.2 = tb := by
  obtain ⟨μ, h1, -⟩ := S.build O I 1 hI hG
  have e : I ∘ ⇑(1 : Equiv.Perm (Fin n)) = I := rfl
  rw [e] at h1
  rw [h1, PMF.support_map]
  constructor
  · rintro ⟨x, _, hx⟩; cases hx
  · rintro x ⟨y, _, hy⟩
    obtain rfl := Option.some.inj hy
    rfl
theorem loopLaw_goodQ {α : Type} (κ : List α → PMF α) (τ : List α → α → Trace)
    (G : List α → α → Prop) (Q : List α → Prop) (N : ℕ)
    (hs : ∀ h x, Q h → h.length < N → x ∈ (κ h).support → G h x ∧ Q (h ++ [x])) :
    ∀ k h p, h.length + k ≤ N → Q h → p ∈ (loopLaw κ τ k h).support →
      GoodFrom G h (p.1.drop h.length) ∧ Q p.1 := by
  intro k
  induction k with
  | zero =>
    intro h p _ hQ hp
    simp [loopLaw] at hp; subst hp
    simp only [List.drop_length]
    exact ⟨trivial, hQ⟩
  | succ k ih =>
    intro h p hN hQ hp
    simp only [loopLaw, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hp
    obtain ⟨x, hx, q, hq, rfl⟩ := hp
    obtain ⟨hg, hq'⟩ := hs h x hQ (by omega) hx
    have ih' := ih (h ++ [x]) q (by simp; omega) hq' hq
    obtain ⟨s, hs'⟩ := loopLaw_prefix κ τ k (h ++ [x]) q hq
    show GoodFrom G h (q.1.drop h.length) ∧ Q q.1
    rw [hs'] at ih' ⊢
    have e1 : (h ++ [x] ++ s).drop h.length = x :: s := by simp
    have e2 : (h ++ [x] ++ s).drop (h ++ [x]).length = s := by simp
    rw [e2] at ih'
    rw [e1]
    exact ⟨⟨hg, ih'.1⟩, ih'.2⟩
theorem cnB_le (c0 TB : ℕ) (h : List (Res w)) (hh : ∀ y ∈ h, y.2.2.length ≤ TB) :
    cnB c0 h ≤ c0 + h.length * TB := by
  unfold cnB
  have := List.sum_le_card_nsmul (h.map fun x => x.2.2.length) TB (by
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨y, hy, rfl⟩ := ha
    exact hh y hy)
  simp only [List.length_map, smul_eq_mul] at this
  omega
section bins
variable (g : BG w) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
  (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) {jB m s L : ℕ} {Λ : Type} [Fintype Λ] [Nonempty Λ]
  {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec g.MB HB g.fuBn jB m s L Λ act lay stp ν Z κE θ' Rep te LT)
  (O : Oracle w) (hG : ∀ j : Fin g.q.B, OblivHTSpec.GoodC jB s (HB O) (Xb g J Ro j))
include hJ S hG in
theorem bins_good (TB : ℕ) (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < g.q.st) ∧ tr.length ≤ TB)
    (cn : ℕ) (hb : cn + g.q.B * TB < g.C) (hC : g.C < 2 ^ w * 2 ^ w)
    (τ : List (Res w) → Res w → Trace) (p : List (Res w) × Trace)
    (hp : p ∈ (loopLaw (fun h => (PMF.uniformOfFintype (Equiv.Perm (Fin g.qRD.μ))).bind
      (KB g J O Ro h)) τ g.q.B []).support) :
    GoodFrom (GBL g cn) [] p.1 ∧ cnB cn p.1 + 1 < 2 ^ w * 2 ^ w ∧ cnB cn p.1 ≤ cn + g.q.B * TB := by
  obtain ⟨μ, hμ, he⟩ := bins_law g J hJ Ro S O hG τ
  rw [he] at hp
  have hl := loopLaw_length _ τ g.q.B [] p hp
  simp only [List.length_nil, Nat.zero_add] at hl
  have key := loopLaw_goodQ _ τ (GBL g cn) (fun h => ∀ y ∈ h, y.2.2.length ≤ TB) g.q.B
    (fun h x hQ hlt hx => by
      rw [dif_pos hlt, PMF.support_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hyν : y.2.1 ∈ ν.support := by
        have h1 : (y.1, y.2.1) ∈ ((μ ⟨h.length, hlt⟩).map (fun x => (x.1, x.2.1))).support := by
          rw [PMF.support_map]; exact ⟨y, hy, rfl⟩
        rw [(hμ _).1, PMF.mem_support_bind_iff] at h1
        obtain ⟨l, -, h2⟩ := h1
        rw [PMF.support_map] at h2
        obtain ⟨tr, htr, e⟩ := h2
        rw [← (Prod.mk.inj e).2]; exact htr
      obtain ⟨hst, hlen⟩ := hν _ hyν
      have hc := cnB_le cn TB h hQ
      have hm : (h.length + 1) * TB ≤ g.q.B * TB := Nat.mul_le_mul_right TB hlt
      rw [Nat.add_mul, Nat.one_mul] at hm
      refine ⟨⟨hlt, hst, ?_⟩, ?_⟩
      · show cnB cn h + y.2.1.length < g.C
        omega
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hQ z hz
        · simp only [List.mem_singleton] at hz; subst hz; exact hlen)
    g.q.B [] p (by simp) (fun y hy => by simp at hy) hp
  refine ⟨by simpa using key.1, ?_⟩
  have hc := cnB_le cn TB p.1 key.2
  rw [hl] at hc
  exact ⟨by omega, hc⟩
end bins
section lat
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (hJ : DistinctKeys J) (t : List ℕ) (ht : t.length = g.q.B)
variable {jP mP sP : ℕ} {RepP : Oracle w → (Fin (g.q.n - g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec g.MP HP g.fuP jP mP sP RepP StP tbP teP LTP)
  {jB m s L : ℕ} {Λ : Type} [Fintype Λ] [Nonempty Λ]
  {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec g.MB HB g.fuBn jB m s L Λ act lay stp ν Z κE θ' Rep te LT)
include hJ SP S in
theorem NFL_of (O : Oracle w) (π : Equiv.Perm (Fin g.q.n))
    (hP : OblivHTSpec.GoodC jP sP (HP O) (pIn g β J t π))
    (hB : ∀ j : Fin g.q.B, OblivHTSpec.GoodC jB s (HB O) (Xb g J (RoJ g β hβ π t) j)) :
    NFL g β hβ J t O π :=
  ⟨(cuckoo_nf SP O _ (pIn_distinct g β J t π hJ) hP).1,
    fun j σ => bin_nf S O _ (CombX.BadG.Xb_distinct g J hJ _ j) (hB j) σ⟩
include hJ SP S in
theorem L160L_eq (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (r : Regs w 990) (cn : ℕ)
    (hP : OblivHTSpec.GoodC jP sP (HP O) (pIn g β J t π))
    (hB : ∀ j : Fin g.q.B, OblivHTSpec.GoodC jB s (HB O) (Xb g J (RoJ g β hβ π t) j))
    (htbP : ∀ e ∈ tbP, e.2 < g.SpP) (TB : ℕ)
    (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < g.q.st) ∧ tr.length ≤ TB)
    (hb : cn + tbP.length + g.q.B * TB < g.C) (hC : g.C < 2 ^ w * 2 ^ w) :
    L160L g β hβ J t O π r cn = L160G g β hβ J t O π r cn := by
  classical
  have hnf := NFL_of g β hβ J hJ t SP S O π hP hB
  obtain ⟨hPnf, hPt⟩ := cuckoo_nf SP O _ (pIn_distinct g β J t π hJ) hP
  unfold L160L
  rw [if_pos hnf]
  unfold L160G
  refine CombX.Junk2.bind_congr_supp _ _ _ fun x hx => ?_
  have hxt : x.2.2 = tbP := hPt x (mem_nfLaw dRes _ hPnf x hx)
  rw [if_pos ⟨by rw [hxt]; exact htbP, by rw [hxt]; omega⟩]
  congr 1
  unfold L170L
  refine CombX.Junk2.bind_congr_supp _ _ _ fun p hp => ?_
  have hgd := bins_good g J hJ (RoJ g β hβ π t) S O hB TB hν (cn + x.2.2.length)
    (by rw [hxt]; exact hb) hC (τB g.qBL) p hp
  by_cases h180 : G180 O g (cnB (cn + x.2.2.length) p.1)
      (memF g.qBL 0 (memL g β hβ J t (RoJ g β hβ π t) x.2.1 fun _ => 1) p.1)
  · rw [if_pos ⟨hgd.1, hgd.2.1, h180⟩, if_pos h180]
  · rw [if_neg (fun h => h180 h.2.2), if_neg h180]
end lat
theorem g180_lift (O : Oracle w) (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B)
    (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J) (t : List ℕ) (ht : t.length = g.q.B)
    (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (xP : Mem w)
    {jB mb : ℕ} {Λ : Type}
    {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin mb → Option (Fin g.q.μ)}
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
    (cL : Fin g.q.B → Λ) (sL : Fin g.q.B → Equiv.Perm (Fin mb))
    (h : List (Res w)) (hl : h.length = g.q.B)
    (hS : ∀ (j : Fin g.q.B) (i : Fin mb) (c : Fin 3),
      (h[j.val]'(by rw [hl]; exact j.2)).2.1 (3 * g.q.μ + 3 * i.val + c.val) =
        encElem (stS g J Ro (stp := stp) (HB O) (cL j) (sL j) j i) c)
    {cOff : ℕ} (hC : CGeo g mb cOff)
    {jC mC sC : ℕ} {RepC : Oracle w → (Fin (g.q.B * mb) → Elem w) → Regs w 960 → Mem w → Prop}
    {StC : (Fin (g.q.B * mb) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * mb))}
    {tb te : Trace} {LT : OblivHTSpec.Bins jC → Trace}
    (SC : OblivHTSpec.CuckooSpec g.MC HC g.fuC jC mC sC RepC StC tb te LT)
    (hG : OblivHTSpec.GoodC jC sC (HC O) (combI (fun j => stS g J Ro (stp := stp) (HB O) (cL j) (sL j) j)))
    (htb : ∀ e ∈ tb, e.2 < g.SpC) (cn : ℕ) (hb : cn + 2 * (2 * g.NI) + tb.length + K200 g ≤ g.C) :
    G180 O g cn (memF g.qBL 0 (memL g β hβ J t Ro xP fun _ => 1) h) := by
  have hS' := bins_hS g.qBL (memL g β hβ J t Ro xP fun _ => 1) g.q.μ mb hC.hst h hl
    (fun j => stS g J Ro (stp := stp) (HB O) (cL j) (sL j) j) hS
  have hD : DistinctKeys (combI (fun j => stS g J Ro (stp := stp) (HB O) (cL j) (sL j) j)) :=
    combI_distinct g J hJ Ro (fun j => stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J Ro j))
      (cL j) ∘ ⇑(sL j)) (fun j p p' i h1 h2 => (sL j).injective (hstp _ _ _ _ i h1 h2))
  have hv := view180 g hC _ _ hS' (fun a ha => memLat_hi g hg β hβ J t ht Ro xP _ h hl a ha)
  obtain ⟨hnf, htr⟩ := cuckoo_nf SC O _ hD hG
  refine ⟨by omega, ?_, ?_⟩
  · unfold runC; rw [hv]; exact hnf
  · intro x hx
    unfold runC at hx
    rw [hv] at hx
    rw [htr x hx]
    exact ⟨htb, by omega⟩
end CombX.GoodL
end
section
set_option autoImplicit false
namespace CombX.Close140
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.CallGe CombX.LoopGe CombX.BuildGe CombX.LatGe CombX.PreGe CombX.LatGe2 CombX.JunkGe CombX.JunkB CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.LkB CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn SmallX.EmbedR960 CombX.Wrap
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem mass_some {X : Type*} (p : PMF (Option X)) : p none + ∑' y, p (some y) = 1 := by
  rw [← PMF.tsum_coe p, ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  symm
  rw [← (Option.some_injective X).tsum_eq]
  · simp
  · intro o ho
    cases o with
    | none => exact absurd (by simp) ho
    | some x => exact ⟨x, rfl⟩
section lat
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
noncomputable def LL140 (O : Oracle w) (r : Regs w 990) (cn : ℕ) (π : Equiv.Perm (Fin g.q.n)) :
    PMF (Option (R3 w)) :=
  ((L160L g β hβ J t O π (rB g (r140 g r)) (cn + 2 * (ccTC w g.q.n).cost + KRD g)).map
    (Option.map (addT (tRD g)))).map (Option.map (addT (relT g.q.ovA (circTrace (ccTC w g.q.n)))))
theorem lat140_eq (O : Oracle w) (r : Regs w 990) (cn : ℕ) :
    Lat140 g β hβ J t O r cn =
      (PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))).bind (LL140 g β hβ J t O r cn) := by
  unfold Lat140 LL140
  rw [PMF.map_bind]
end lat
section none
noncomputable def coinOf {Λ : Type} [Nonempty Λ] {m : ℕ} (p : List (LRes w Λ m) × Trace) (j : ℕ) :
    Λ × Equiv.Perm (Fin m) :=
  (p.1.getD j ((Classical.arbitrary Λ, 1), dRes)).1
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (hJ : DistinctKeys J) (t : List ℕ) (ht : t.length = g.q.B)
  {jP mP sP : ℕ} {RepP : Oracle w → (Fin (g.q.n - g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec g.MP HP g.fuP jP mP sP RepP StP tbP teP LTP)
  {jB m s L : ℕ} {Λ : Type} [Fintype Λ] [Nonempty Λ]
  {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec g.MB HB g.fuBn jB m s L Λ act lay stp ν Z κE θ' Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo g m cOff)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec g.MC HC g.fuC jC mC sC RepC StC tb teC LTC)
end none
section coins
variable {C : Type} [Fintype C] [Nonempty C]
noncomputable def lpU (C : Type) [Fintype C] [Nonempty C] : ℕ → PMF (List C)
  | 0 => PMF.pure []
  | k + 1 => (PMF.uniformOfFintype C).bind fun c => (lpU C k).map (c :: ·)
theorem loop_coins {R : Type} (N : ℕ) (κ : List (C × R) → PMF (C × R)) (τ : List (C × R) → C × R → Trace)
    (hκ : ∀ h, h.length < N → (κ h).map Prod.fst = PMF.uniformOfFintype C) :
    ∀ k h, h.length + k ≤ N →
      (loopLaw κ τ k h).map (fun p => p.1.map Prod.fst) =
        (lpU C k).map (fun l => h.map Prod.fst ++ l) := by
  intro k
  induction k with
  | zero =>
    intro h _
    simp [loopLaw, lpU, PMF.pure_map]
  | succ k ih =>
    intro h hN
    simp only [loopLaw]
    rw [PMF.map_bind]
    have e1 : ∀ x : C × R, ((loopLaw κ τ k (h ++ [x])).map fun p => (p.1, τ h x ++ p.2)).map
        (fun p => p.1.map Prod.fst) = (lpU C k).map (fun l => h.map Prod.fst ++ x.1 :: l) := by
      intro x
      rw [PMF.map_comp]
      have := ih (h ++ [x]) (by simp; omega)
      simp only [Function.comp_def]
      rw [this]
      congr 1; funext l; simp
    simp only [e1]
    have e2 : ((κ h).bind fun x => (lpU C k).map (fun l => h.map Prod.fst ++ x.1 :: l)) =
        (((κ h).map Prod.fst).bind fun c => (lpU C k).map (fun l => h.map Prod.fst ++ c :: l)) := by
      rw [PMF.bind_map]; rfl
    rw [e2, hκ h (by omega)]
    simp only [lpU]
    rw [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun c => ?_)
    rw [PMF.map_comp]
    rfl
theorem coin_marg {X T : Type} (μ : PMF (C × T × X)) (ν : PMF T)
    (h : μ.map (fun x => (x.1, x.2.1)) =
      (PMF.uniformOfFintype C).bind (fun l => ν.map fun t => (l, t))) :
    μ.map Prod.fst = PMF.uniformOfFintype C := by
  have := congrArg (PMF.map Prod.fst) h
  rw [PMF.map_comp, PMF.map_bind] at this
  have e : ∀ l : C, (ν.map fun t => (l, t)).map Prod.fst = PMF.pure l := by
    intro l; rw [PMF.map_comp]; exact PMF.map_const ν l
  simp only [e, PMF.bind_pure] at this
  exact this
theorem lift_coins (g : BG w) {Λ : Type} [Fintype Λ] [Nonempty Λ] {m : ℕ}
    (μ : Fin g.q.B → PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w)) (ν : PMF Trace)
    (hμ : ∀ j, (μ j).map (fun x => (x.1, x.2.1)) =
      (PMF.uniformOfFintype (Λ × Equiv.Perm (Fin m))).bind (fun l => ν.map fun t => (l, t)))
    (τ : List (LRes w Λ m) → LRes w Λ m → Trace) :
    (loopLaw (κL g μ) τ g.q.B []).map (fun p => p.1.map Prod.fst) =
      lpU (Λ × Equiv.Perm (Fin m)) g.q.B := by
  have := loop_coins g.q.B (κL g μ) τ (fun h hh => by
    unfold κL; rw [dif_pos hh, PMF.map_comp]
    exact coin_marg _ ν (hμ _)) g.q.B [] (by simp)
  rw [this]
  simp only [List.map_nil, List.nil_append]
  exact PMF.map_id _
end coins
end CombX.Close140
end
section
set_option autoImplicit false
namespace CombX.Close140X
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.CallGe CombX.LoopGe CombX.BuildGe CombX.LatGe CombX.PreGe CombX.LatGe2 CombX.JunkGe CombX.JunkB CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.LkB CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.Close140 SmallX.EmbedR960 CombX.Wrap
open OblivCircuit (uprob)
open scoped ENNReal
variable {w : ℕ}
theorem close_mix {Ω γ : Type*} (W : PMF Ω) (P Q : Ω → PMF γ) (R : Ω → γ → ℝ≥0∞)
    (hP : ∀ ω z, R ω z ≤ P ω z) (hQ : ∀ ω z, R ω z ≤ Q ω z) (d : Ω → ℝ≥0∞)
    (hd : ∀ ω, 1 - ∑' z, R ω z ≤ d ω) (δ : ℝ) (hδ : 0 ≤ δ)
    (hW : ∑' ω, W ω * d ω ≤ ENNReal.ofReal δ) :
    Close (W.bind P) (W.bind Q) δ := by
  refine SubLaw.close_of_lower _ _ (fun z => ∑' ω, W ω * R ω z)
    (SubLaw.bind_lower W P W (fun _ => le_rfl) R hP)
    (SubLaw.bind_lower W Q W (fun _ => le_rfl) R hQ) δ hδ ?_
  rw [SubLaw.tsum_bind_lower]
  set m : Ω → ℝ≥0∞ := fun ω => ∑' z, R ω z with hm
  have hm1 : ∀ ω, m ω ≤ 1 := fun ω => SubLaw.tsum_lower_le_one (P ω) (R ω) (hP ω)
  have hsum : ∑' ω, W ω * m ω + ∑' ω, W ω * (1 - m ω) = 1 := by
    have h1 : ∀ ω, m ω + (1 - m ω) = 1 := fun ω => add_tsub_cancel_of_le (hm1 ω)
    rw [← ENNReal.tsum_add]
    simp only [← mul_add, h1, mul_one]
    exact PMF.tsum_coe W
  have hfin : ∑' ω, W ω * (1 - m ω) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hsum)
  have hdef : ∑' ω, W ω * (1 - m ω) ≤ ENNReal.ofReal δ :=
    le_trans (ENNReal.tsum_le_tsum fun ω => mul_le_mul_of_nonneg_left (hd ω) zero_le) hW
  have e : ∑' ω, W ω * m ω = 1 - ∑' ω, W ω * (1 - m ω) :=
    ENNReal.eq_sub_of_add_eq hfin hsum
  rw [e]
  exact tsub_le_tsub_left hdef 1
theorem mass_cont {X γ : Type*} (R : X → ℝ≥0∞) (G : X → PMF γ) :
    ∑' z, ∑' y, R y * G y z = ∑' y, R y := by
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
theorem deficit_le {X : Type*} (u : PMF X) (a : X → ℝ≥0∞) (ha : ∀ x, a x ≤ 1) :
    1 - ∑' x, u x * a x ≤ ∑' x, u x * (1 - a x) := by
  have h1 : ∀ x, a x + (1 - a x) = 1 := fun x => add_tsub_cancel_of_le (ha x)
  rw [tsub_le_iff_right, add_comm, ← ENNReal.tsum_add]
  simp only [← mul_add, h1, mul_one]
  rw [PMF.tsum_coe]
theorem close_mix2 {A Ω γ : Type*} [Fintype Ω] [Nonempty Ω] (Wa : PMF A) (P Q : A → Ω → PMF γ)
    (R : A → Ω → γ → ℝ≥0∞) (hP : ∀ a O z, R a O z ≤ P a O z) (hQ : ∀ a O z, R a O z ≤ Q a O z)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hd : ∀ a, ∑' O, (PMF.uniformOfFintype Ω) O * (1 - ∑' z, R a O z) ≤ ENNReal.ofReal δ) :
    Close (Wa.bind fun a => (PMF.uniformOfFintype Ω).bind (P a))
      (Wa.bind fun a => (PMF.uniformOfFintype Ω).bind (Q a)) δ := by
  set u := PMF.uniformOfFintype Ω
  refine close_mix Wa (fun a => u.bind (P a)) (fun a => u.bind (Q a))
    (fun a z => ∑' O, u O * R a O z)
    (fun a z => SubLaw.bind_lower u (P a) u (fun _ => le_rfl) (R a) (hP a) z)
    (fun a z => SubLaw.bind_lower u (Q a) u (fun _ => le_rfl) (R a) (hQ a) z)
    (fun a => ∑' O, u O * (1 - ∑' z, R a O z)) (fun a => ?_) δ hδ ?_
  · rw [SubLaw.tsum_bind_lower]
    exact deficit_le u _ fun O => SubLaw.tsum_lower_le_one (P a O) (R a O) (hP a O)
  · calc ∑' a, Wa a * ∑' O, u O * (1 - ∑' z, R a O z) ≤ ∑' a, Wa a * ENNReal.ofReal δ :=
          ENNReal.tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (hd a) zero_le
      _ = ENNReal.ofReal δ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem coin_event (g : BG w) {Λ : Type} [Fintype Λ] [Nonempty Λ] {m : ℕ}
    (μ : Fin g.q.B → PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w)) (ν : PMF Trace)
    (hμ : ∀ j, (μ j).map (fun x => (x.1, x.2.1)) =
      (PMF.uniformOfFintype (Λ × Equiv.Perm (Fin m))).bind (fun l => ν.map fun t => (l, t)))
    (τ : List (LRes w Λ m) → LRes w Λ m → Trace) (P : (ℕ → Λ × Equiv.Perm (Fin m)) → Prop) :
    (loopLaw (κL g μ) τ g.q.B []).toOuterMeasure {p | P (coinOf p)} =
      (lpU (Λ × Equiv.Perm (Fin m)) g.q.B).toOuterMeasure
        {c | P (fun j => c.getD j (Classical.arbitrary Λ, 1))} := by
  rw [← lift_coins g μ ν hμ τ, PMF.toOuterMeasure_map_apply]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  have e : (fun j => (p.1.map Prod.fst).getD j (Classical.arbitrary Λ, 1)) = coinOf p := by
    funext j
    unfold coinOf
    rw [show ((Classical.arbitrary Λ, (1 : Equiv.Perm (Fin m))) : Λ × Equiv.Perm (Fin m)) =
      (((Classical.arbitrary Λ, 1), CombX.BuildPh.dRes) : LRes w Λ m).1 from rfl, List.getD_map]
  rw [e]
theorem unif_outer {α : Type*} [Fintype α] [Nonempty α] (E : α → Prop) :
    (PMF.uniformOfFintype α).toOuterMeasure {a | E a} = ENNReal.ofReal (uprob E) := by
  rw [← uniform_prob_eq E, ENNReal.ofReal_toReal]
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  rw [PMF.toOuterMeasure_apply, ← PMF.tsum_coe (PMF.uniformOfFintype α)]
  exact ENNReal.tsum_le_tsum fun a => Set.indicator_le_self _ _ a
theorem avg_swap {Ω C : Type*} [Fintype Ω] [Nonempty Ω] (L : PMF C) (E : Ω → C → Prop) (ε : ℝ)
    (h : ∀ c, uprob (fun O => E O c) ≤ ε) :
    ∑' O, (PMF.uniformOfFintype Ω) O * L.toOuterMeasure {c | E O c} ≤ ENNReal.ofReal ε := by
  classical
  simp only [PMF.toOuterMeasure_apply, Set.indicator_apply, Set.mem_ofPred_eq]
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  calc ∑' c, ∑' O, (PMF.uniformOfFintype Ω) O * (if E O c then L c else 0)
      = ∑' c, L c * (PMF.uniformOfFintype Ω).toOuterMeasure {O | E O c} := by
        refine tsum_congr fun c => ?_
        rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun O => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs <;> simp [mul_comm]
    _ ≤ ∑' c, L c * ENNReal.ofReal ε := by
        refine ENNReal.tsum_le_tsum fun c => mul_le_mul_of_nonneg_left ?_ zero_le
        rw [unif_outer]
        exact ENNReal.ofReal_le_ofReal (h c)
    _ = ENNReal.ofReal ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem sum_ind {α : Type*} (u : PMF α) (E : α → Prop) [DecidablePred E] :
    ∑' a, u a * (if E a then 0 else 1) = u.toOuterMeasure {a | ¬ E a} := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  by_cases h : E a <;> simp [h]
section avg
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (hJ : DistinctKeys J) (t : List ℕ) (ht : t.length = g.q.B)
  {jP mP sP : ℕ} {RepP : Oracle w → (Fin (g.q.n - g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec g.MP HP g.fuP jP mP sP RepP StP tbP teP LTP)
  {jB m s L : ℕ} {Λ : Type} [Fintype Λ] [Nonempty Λ]
  {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec g.MB HB g.fuBn jB m s L Λ act lay stp ν Z κE θ' Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo g m cOff)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec g.MC HC g.fuC jC mC sC RepC StC tb teC LTC)
def BadC (O' : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (c : List (Λ × Equiv.Perm (Fin m))) : Prop :=
  ¬ OblivHTSpec.GoodC jC sC (HC O') (combI (fun j =>
    stS g J (RoJ g β hβ π t) (stp := stp) (HB O') (c.getD j.val (Classical.arbitrary Λ, 1)).1
      (c.getD j.val (Classical.arbitrary Λ, 1)).2 j))
end avg
end CombX.Close140X
end
section
set_option autoImplicit false
open OblivCircuit (Circuit readRecs)
namespace CombX.HybRep
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Ctl CombX.RouteAll CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.CopyORP SmallX.EmbedR960 PerfORAM CombX.Call CombX.BuildG CombX.BuildPh CombX.StashPh CombX.CombSIn CombX.BinLat CombX.CombBuild CombX.ExpORP
variable {w : ℕ}
section hyb
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
  (Ro : Fin g.q.n → CombX.Roles.Role g.q.n g.q.B g.q.μ)
noncomputable def mH (xP : Mem w) (h : List (Res w)) (xC : Mem w) (π₁ π₂ : Equiv.Perm (Fin g.m)) :
    Mem w :=
  mEx g (merge g.bC g.SpC (mCp g.srcI g.dstI g.NI g.q.binA g.SpI
    (memF g.qBL 0 (memL g β hβ J t Ro xP fun _ => 1) h)) xC) π₁ π₂
variable (hg : BGOK g) {mb cOff : ℕ} (hC : CGeo g mb cOff) {pB cB : ℕ} (hE : EGeo g pB cB)
  (xP : Mem w) (h : List (Res w)) (hl : h.length = g.q.B) (xC : Mem w) (π₁ π₂ : Equiv.Perm (Fin g.m))
include hg in
theorem nm_binA : 3 * g.q.n + 6 * g.m ≤ g.q.binA := by
  have := zr_binA g hg; simp only [BG.zA] at this; omega
include hg hE in
theorem mH_hi (a : ℕ) (ha : g.q.binA ≤ a) :
    mH g β hβ J t Ro xP h xC π₁ π₂ a =
      merge g.bC g.SpC (mCp g.srcI g.dstI g.NI g.q.binA g.SpI
        (memF g.qBL 0 (memL g β hβ J t Ro xP fun _ => 1) h)) xC a := by
  unfold mH
  exact mEx_frame g hE _ π₁ π₂ a (Or.inr (by have := nm_binA g hg; omega))
include hg hE hC hl in
theorem mH_pile (a : ℕ) (ha : a < g.SpP) :
    mH g β hβ J t Ro xP h xC π₁ π₂ (g.q.ovA + a) = xP a := by
  have h1 := binA_ovA g
  rw [mH_hi g β hβ J t Ro hg hE xP h xC π₁ π₂ _ (by omega)]
  unfold merge
  rw [if_neg (by simp only [BG.bC]; omega)]
  rw [mCp_frame _ _ _ _ _ _ _ (fun i _ => by
    rw [hC.hdst]; unfold dstC; have := hC.hbC; simp only [BG.bC] at this; omega)]
  rw [memF_hi g.qBL _ h 0 _ (by
    show g.q.binA + g.q.st * (0 + h.length) ≤ g.q.ovA + a
    rw [hl, Nat.zero_add]; simp only [RL.ovA, RL.scr]; omega)]
  unfold memL merge
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
include hg hE hC hl in
theorem mH_bin (j : ℕ) (hj : j < g.q.B) (a : ℕ) (ha : a < g.q.st) :
    mH g β hβ J t Ro xP h xC π₁ π₂ (g.q.binA + g.q.st * j + a) = (h[j]'(by rw [hl]; exact hj)).2.1 a := by
  have hle : g.q.st * j + g.q.st ≤ g.q.st * g.q.B := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  have h2 := scr_bC g hg
  rw [mH_hi g β hβ J t Ro hg hE xP h xC π₁ π₂ _ (by omega)]
  unfold merge
  rw [if_neg (by omega)]
  rw [mCp_frame _ _ _ _ _ _ _ (fun i _ => by
    rw [hC.hdst]; unfold dstC; have := hC.hbC; omega)]
  exact memF_at g.qBL _ h j (by rw [hl]; exact hj) a ha
include hg hE in
theorem mH_combS (a : ℕ) (ha : a < g.SpC) :
    mH g β hβ J t Ro xP h xC π₁ π₂ (g.bC + a) = xC a := by
  have h1 := binA_ovA g
  have h2 := ovA_bC g
  rw [mH_hi g β hβ J t Ro hg hE xP h xC π₁ π₂ _ (by omega)]
  unfold merge
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
include hg hE hC hl in
theorem view_hyb_P : view g.q.ovA g.SpP (mH g β hβ J t Ro xP h xC π₁ π₂) = view 0 g.SpP xP := by
  funext a; simp only [view]; split_ifs with ha
  · rw [Nat.zero_add]; exact mH_pile g β hβ J t Ro hg hC hE xP h hl xC π₁ π₂ a ha
  · rfl
include hg hE hC hl in
theorem view_hyb_B (j : ℕ) (hj : j < g.q.B) :
    view (g.q.binA + j * g.q.st) g.q.st (mH g β hβ J t Ro xP h xC π₁ π₂) =
      view 0 g.q.st (h[j]'(by rw [hl]; exact hj)).2.1 := by
  funext a; simp only [view]; split_ifs with ha
  · rw [Nat.zero_add, Nat.mul_comm j]
    exact mH_bin g β hβ J t Ro hg hC hE xP h hl xC π₁ π₂ j hj a ha
  · rfl
include hg hE in
theorem view_hyb_C : view g.bC g.SpC (mH g β hβ J t Ro xP h xC π₁ π₂) = view 0 g.SpC xC := by
  funext a; simp only [view]; split_ifs with ha
  · rw [Nat.zero_add]; exact mH_combS g β hβ J t Ro hg hE xP h xC π₁ π₂ a ha
  · rfl
include hg hE hC hl in
theorem lkInv_hyb (p : LkP w)
    (hbP : p.bP = g.q.ovA) (hSP : p.SpP = g.SpP) (hbB : p.bB = g.q.binA) (hSB : p.SpB = g.q.st)
    (hpB : p.B = g.q.B) (hbC : p.bC = g.bC) (hSC : p.SpC = g.SpC) {nP nB LB nC : ℕ}
    (RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop)
    (RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop)
    (RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop) (O : Oracle w)
    (XP : Fin nP → Elem w) (ℓ : Fin p.B → Fin LB → Option (Fin nB)) (X : Fin p.B → Fin nB → Elem w)
    (XC : Fin nC → Elem w)
    (hP : RepP O XP (fun _ => Word.zero w) (view 0 g.SpP xP))
    (hB : ∀ (u : Fin p.B), RepB O (ℓ u) (X u) (fun _ => Word.zero w)
      (view 0 g.q.st (h[u.val]'(by rw [hl, ← hpB]; exact u.2)).2.1))
    (hCR : RepC O XC (fun _ => Word.zero w) (view 0 g.SpC xC)) :
    LkInv p RepP RepB RepC O XP ℓ X XC (mH g β hβ J t Ro xP h xC π₁ π₂) := by
  refine ⟨?_, fun u => ?_, ?_⟩
  · rw [hbP, hSP, view_hyb_P g β hβ J t Ro hg hC hE xP h hl xC π₁ π₂]; exact hP
  · have hu : u.val < g.q.B := hpB ▸ u.2
    rw [hbB, hSB, view_hyb_B g β hβ J t Ro hg hC hE xP h hl xC π₁ π₂ u.val hu]; exact hB u
  · rw [hbC, hSC, view_hyb_C g β hβ J t Ro hg hE xP h xC π₁ π₂]; exact hCR
end hyb
end CombX.HybRep
end
section
set_option autoImplicit false
namespace CombX.Real140Q
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.CallGe CombX.LoopGe CombX.BuildGe CombX.LatGe CombX.PreGe CombX.LatGe2 CombX.JunkGe CombX.JunkB CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.LkB CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.Close140 CombX.Close140X SmallX.EmbedR960 CombX.Wrap
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
variable {w : ℕ}
section sub
theorem sum_map_elim {X γ : Type*} (G : Option X → PMF γ) (p : PMF (Option X)) (z : γ)
    (f : Option X → Option X) (h0 : f none = none) :
    ∑' y, (p.map f) (some y) * G (some y) z =
      ∑' x, p (some x) * (f (some x)).elim 0 (fun y => G (some y) z) := by
  classical
  have e1 : ∀ y, (p.map f) (some y) * G (some y) z =
      ∑' o, (if some y = f o then p o else 0) * G (some y) z := by
    intro y; rw [PMF.map_apply, ENNReal.tsum_mul_right]
    congr 1; exact tsum_congr fun a => by split_ifs <;> rfl
  simp_rw [e1]
  rw [ENNReal.tsum_comm]
  have e2 : ∀ o, ∑' y, (if some y = f o then p o else 0) * G (some y) z =
      p o * (f o).elim 0 (fun y => G (some y) z) := by
    intro o
    cases hfo : f o with
    | none => simp
    | some y0 =>
      rw [tsum_eq_single y0 (fun y hy => by simp [hy])]
      simp
  simp_rw [e2]
  exact ((Option.some_injective X).tsum_eq (f := fun o => p o * (f o).elim 0 (fun y => G (some y) z))
    (by
      intro o ho
      cases o with
      | none => exact absurd (by simp [h0]) ho
      | some x => exact ⟨x, rfl⟩)).symm
open Classical in
theorem sg_junkQ {K : ℕ} {γ : Type} (M : Machine w K) (O : Oracle w) (A : ℕ → Prop)
    (Q : Regs w K × Mem w × Trace → Prop) (G : Option (Regs w K × Mem w × Trace) → PMF γ)
    (hG : ∀ (r : Regs w K) (m m' : Mem w) (t : Trace), Q (r, m, t) → (∀ a, ¬ A a → m a = m' a) →
      G (some (r, m, t)) = G (some (r, m', t)))
    (f : ℕ) (r : Regs w K) (m₁ m₂ : Mem w) (hag : ∀ a, ¬ A a → m₁ a = m₂ a) (z : γ) :
    SG (fun x : Regs w K × Mem w × Trace => NoRd A x.2.2 ∧ Q x) G (M.run O f r m₁) z ≤
      ((M.run O f r m₂).bind G) z := by
  calc SG (fun x : Regs w K × Mem w × Trace => NoRd A x.2.2 ∧ Q x) G (M.run O f r m₁) z
      ≤ ∑' x, (M.run O f r m₁) (some x) *
          (filtJ A m₂ (some x)).elim 0 (fun y => G (some y) z) := by
        unfold SG
        refine ENNReal.tsum_le_tsum fun x => mul_le_mul_of_nonneg_left ?_ zero_le
        rcases x with ⟨r1, m1, t1⟩
        by_cases hn : NoRd A t1
        · have e : filtJ A m₂ (some (r1, m1, t1)) = some (r1, CombX.Junk.fixM A m₂ t1 m1, t1) := by
            simp only [filtJ, Option.bind_some]; rw [if_pos hn]
          rw [e]
          simp only [Option.elim]
          split_ifs with hq
          · refine le_of_eq (congrArg (fun μ : PMF γ => μ z) (hG r1 m1 _ t1 hq.2 (fun a ha => ?_)))
            simp only [CombX.Junk.fixM]; rw [if_neg (fun h => ha h.1)]
          · exact zero_le
        · rw [if_neg (fun h => hn h.1)]; exact zero_le
    _ = ∑' y, ((M.run O f r m₁).map (filtJ A m₂)) (some y) * G (some y) z :=
        (sum_map_elim G _ z _ (by simp [filtJ])).symm
    _ ≤ ((M.run O f r m₂).bind G) z := leS_bind_sub _ _ (run_junk_ge M O A f r m₁ m₂ hag) G z
end sub
def InsensQ {β : Type} (g : BG w) (Q : R3 w → Prop) (G : Option (R3 w) → PMF β) : Prop :=
  ∀ y y' : R3 w, Q y → y.1 = y'.1 → y.2.2 = y'.2.2 → (∀ a, 3 * g.q.n ≤ a → y.2.1 a = y'.2.1 a) →
    G (some y) = G (some y')
section real
variable {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (g : BG w) (hc : BCtl g P ctl0 Cm Sm)
  (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ) (ht : t.length = g.q.B) (hK : ∀ x ∈ t, x < 2 ^ w)
theorem sg140Q {γ : Type} (Q : R3 w → Prop) (G : Option (R3 w) → PMF γ) (hG : InsensQ g Q G)
    (f : ℕ) (r : Regs w 990) (m : Mem w) (z : γ) :
    SG (fun x => N3 g x ∧ Q x) G ((gM P dn Cm Sm ctl0).run O f r (Zm g m)) z ≤
      ((gM P dn Cm Sm ctl0).run O f r m).bind G z := by
  have h1 : ∀ a, ¬ (a < 3 * g.q.n) → Zm g m a = m a := fun a ha => Zm_ag g m a (by omega)
  have h2 : ∀ (r1 : Regs w 990) (m1 m1' : Mem w) (t1 : Trace), Q (r1, m1, t1) →
      (∀ a, ¬ (a < 3 * g.q.n) → m1 a = m1' a) → G (some (r1, m1, t1)) = G (some (r1, m1', t1)) :=
    fun r1 m1 m1' t1 hq hag => hG (r1, m1, t1) (r1, m1', t1) hq rfl rfl
      (fun a ha => hag a (by omega))
  exact sg_junkQ (gM P dn Cm Sm ctl0) O (fun a => a < 3 * g.q.n) Q G h2 f r (Zm g m) m h1 z
end real
end CombX.Real140Q
end
section
set_option autoImplicit false
namespace CombX.LkJunk
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall OblivRAMLib2.SecX SmallX CombX.Look
variable {w : ℕ}
section step
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0)
variable {nP jP m₁P fP : ℕ} {HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)}
  {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
  {teP : Trace} {LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC m₁C fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {teC : Trace} {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
include h
theorem lookup_step (SP : LkX p.MP fP jP HP RepP teP LTP)
    (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ p.Cl)
    {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (q : Option (Word w))
    (r : Regs w 990) (mem : Mem w) (hr0 : pcv r = 0) (hc0 : cnt r = 0)
    (XP : Fin nP → Elem w) (ℓ : Fin p.B → Fin LB → Option (Fin nB))
    (X : Fin p.B → Fin nB → Elem w) (XC : Fin nC → Elem w)
    (hI : LkInv p RepP RepB RepC O XP ℓ X XC mem) (fuel : ℕ) (hf : fL fP fB fC ≤ fuel) :
    none ∉ ((gM P dn Cm Sm ctl0).run O fuel (setIn r (lookupCmdX S₁ S₂ q)) mem).support ∧
    ∀ x, some x ∈ ((gM P dn Cm Sm ctl0).run O fuel (setIn r (lookupCmdX S₁ S₂ q)) mem).support →
      (∀ e ∈ x.2.2, p.bB ≤ e.2) ∧ pcv x.1 = 0 ∧ cnt x.1 = 0 ∧
      ∃ (XP' : Fin nP → Elem w) (X' : Fin p.B → Fin nB → Elem w) (XC' : Fin nC → Elem w),
        LkInv p RepP RepB RepC O XP' ℓ X' XC' x.2.1 := by
  set s := setIn r (lookupCmdX S₁ S₂ q) with hs
  obtain ⟨hp0, hdn, hs1, -, -, hcs, -, -⟩ := start_state h.hw S₁ S₂ q r hr0
  obtain ⟨hRP, hRB, hRC⟩ := hI
  obtain ⟨GP, GB, GC, F, hGP, hGB, hGC, hF, hrun⟩ := lookup_run (Cm := Cm) (Sm := Sm) O h SP SB SC
    hP0 hB0 s mem hp0 hdn hs1 XP ℓ X XC hRP hRB hRC hlay haP haB haC
    (fun a b c => by rw [hcs, hc0]; have := hb a b c; omega)
  have hsupp : ∀ o, o ∈ ((gM P dn Cm Sm ctl0).run O (fL fP fB fC) s mem).support →
      ∃ a u b c, o = some (F a u b c,
        merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB
          (merge p.bP p.SpP mem (GP a).2) (GB a u b).2) (GC a u b c).2,
        relT p.bP (LTP a) ++ (relT (p.bB + u * p.SpB) (LTB b) ++ relT p.bC (LTC c))) := by
    intro o ho
    rw [fL, hrun] at ho
    simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at ho
    obtain ⟨a, -, u, -, b, -, c, -, rfl⟩ := ho
    exact ⟨a, u, b, c, rfl⟩
  have hn : none ∉ ((gM P dn Cm Sm ctl0).run O (fL fP fB fC) s mem).support := by
    intro hn
    obtain ⟨a, u, b, c, he⟩ := hsupp none hn
    cases he
  rw [run_mono _ O _ s mem hn fuel hf]
  refine ⟨hn, fun x hx => ?_⟩
  obtain ⟨a, u, b, c, he⟩ := hsupp _ hx
  cases he
  obtain ⟨f1, f2, -, -⟩ := hF a u b c
  refine ⟨?_, f1, f2, _, Function.update X u (if decide (s 2 = Word.zero w ∨ s 2 = wd w 2 ∨
      (if decide (s 2 = Word.zero w) then none else idealAnswer XP (some (s 1))).isSome = true)
      then X u else unvisited (X u) [some (s 1)]), _,
    lkInv_after p O hC0 hlay ℓ X mem hRB _ _ _ u _ _ (GC a u b c).1 _
      ⟨(hGP a).2.1, (hGP a).2.2⟩ ⟨(hGB a u b).2.1, (hGB a u b).2.2⟩
      ⟨(hGC a u b c).2.1, (hGC a u b c).2.2⟩⟩
  intro e he
  simp only [relT, List.mem_append, List.mem_map] at he
  rcases he with ⟨e', -, rfl⟩ | ⟨e', -, rfl⟩ | ⟨e', -, rfl⟩
  · simp only; have := hlay.1; omega
  · simp only; omega
  · simp only; have := hlay.1; have := hlay.2
    omega
end step
end CombX.LkJunk
end
section
set_option autoImplicit false
namespace CombX.ExtJunk
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.Place CombX.BuildG CombX.ExtG SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit readRecs)
variable {w : ℕ}
def Ag (a0 : ℕ) (m m' : Mem w) : Prop := ∀ a, a0 ≤ a → m a = m' a
theorem view_ag {a0 b : ℕ} (hb : a0 ≤ b) (Sp : ℕ) {m m' : Mem w} (h : Ag a0 m m') :
    view b Sp m = view b Sp m' := by
  funext a; simp only [view]; split_ifs
  · exact h _ (by omega)
  · rfl
theorem merge_ag {a0 : ℕ} (b Sp : ℕ) {m m' : Mem w} (h : Ag a0 m m') (mi : Mem w) :
    Ag a0 (merge b Sp m mi) (merge b Sp m' mi) := by
  intro a ha; simp only [merge]; split_ifs
  · rfl
  · exact h a ha
theorem memF_ag {a0 : ℕ} (q : BLP w) :
    ∀ (h : List (Res w)) (k : ℕ) {m m' : Mem w}, Ag a0 m m' → Ag a0 (memF q k m h) (memF q k m' h) := by
  intro h
  induction h with
  | nil => intro k m m' hm; exact hm
  | cons x h ih => intro k m m' hm; exact ih (k + 1) (merge_ag _ _ hm _)
section laws
variable (O : Oracle w) (e : EG w) {a0 : ℕ}
theorem mOut_eq (hl : Lay e a0) {m m' : Mem w} (h : Ag a0 m m') :
    mCp e.srcO e.dstO e.NO 0 e.SpO m = mCp e.srcO e.dstO e.NO 0 e.SpO m' := by
  classical
  funext a
  simp only [mCp, merge, cpOut, view, zero_add, Nat.sub_zero, Nat.zero_le, true_and]
  by_cases ha : a < e.SpO
  · rw [if_pos ha, if_pos ha]
    by_cases h1 : ∃ i, i < e.NO ∧ e.dstO i = a
    · rw [dif_pos h1, dif_pos h1]
      have hs := hl.hsrc _ (Nat.find_spec h1).1
      split_ifs <;> first | rfl | exact h _ hs
    · rw [dif_neg h1, dif_neg h1]
      have ha0 : a0 ≤ a := by
        by_contra hc
        obtain ⟨i, hi, hd⟩ := hl.hcov a (by omega)
        exact h1 ⟨i, hi, hd⟩
      split_ifs <;> first | rfl | exact h _ ha0
  · rw [if_neg ha, if_neg ha]
    by_cases ha0 : a < a0
    · obtain ⟨i, hi, hd⟩ := hl.hcov a ha0
      exact absurd (hd ▸ hl.hdst i hi) ha
    · exact h a (by omega)
theorem Λ360_ag (hl : Lay e a0) (r : Regs w 990) (cn : ℕ) {m m' : Mem w} (h : Ag a0 m m') :
    Λ360 e r cn m = Λ360 e r cn m' := by
  simp only [Λ360, mOut_eq e hl h]
theorem mRD_ag (hl : Lay e a0) {m m' : Mem w} (h : Ag a0 m m') (t : Circuit.Tape (ccRD w e.g.q.n)) :
    Ag a0 (mRD e m t) (mRD e m' t) := by
  unfold mRD; rw [view_ag hl.hXA _ h]; exact merge_ag _ _ h _
theorem Λ350_ag (hl : Lay e a0) (r : Regs w 990) (cn : ℕ) {m m' : Mem w} (h : Ag a0 m m') :
    Λ350 e r cn m = Λ350 e r cn m' := by
  unfold Λ350
  refine congrArg _ (funext fun t => ?_)
  rw [Λ360_ag e hl _ _ (mRD_ag e hl h t)]
theorem mTE_ag (hl : Lay e a0) {m m' : Mem w} (h : Ag a0 m m') : Ag a0 (mTE e m) (mTE e m') := by
  unfold mTE; rw [view_ag hl.hXA _ h]; exact merge_ag _ _ h _
theorem Λ340_ag (hl : Lay e a0) (r : Regs w 990) (cn : ℕ) {m m' : Mem w} (h : Ag a0 m m') :
    Λ340 e r cn m = Λ340 e r cn m' := by
  unfold Λ340; rw [Λ350_ag e hl _ _ (mTE_ag e hl h)]
theorem mCpA_ag (hl : Lay e a0) {m m' : Mem w} (h : Ag a0 m m') :
    Ag a0 (mAs e m) (mAs e m') := by
  unfold mAs; rw [view_ag hl.hbin _ h]; exact merge_ag _ _ h _
theorem Λ330_ag (hl : Lay e a0) (r : Regs w 990) (cn : ℕ) {m m' : Mem w} (h : Ag a0 m m') :
    Λ330 e r cn m = Λ330 e r cn m' := by
  unfold Λ330; rw [Λ340_ag e hl _ _ (mCpA_ag e hl h)]
theorem runCE_ag (hl : Lay e a0) {m m' : Mem w} (h : Ag a0 m m') : runCE O e m = runCE O e m' := by
  unfold runCE; rw [view_ag hl.hbC _ h]
theorem Λ320_ag (hl : Lay e a0) (r : Regs w 990) (cn : ℕ) {m m' : Mem w} (h : Ag a0 m m') :
    Λ320 O e r cn m = Λ320 O e r cn m' := by
  unfold Λ320; rw [runCE_ag O e hl h]
  refine congrArg _ (funext fun x => ?_)
  rw [Λ330_ag e hl _ _ (merge_ag _ _ h _)]
theorem G320_ag (hl : Lay e a0) (cn : ℕ) {m m' : Mem w} (h : Ag a0 m m') :
    G320 O e cn m ↔ G320 O e cn m' := by
  unfold G320; rw [runCE_ag O e hl h]
theorem κB_ag (hl : Lay e a0) {m m' : Mem w} (h : Ag a0 m m') :
    κB e.qBE O m = κB e.qBE O m' := by
  funext hh
  unfold κB
  rw [view_ag (a0 := a0) (by simp only [EG.qBE]; have := hl.hbin; omega) _
    (memF_ag e.qBE hh 0 h)]
theorem runBE_ag (hl : Lay e a0) {m m' : Mem w} (h : Ag a0 m m') (hh : List (Res w)) :
    runBE O e m hh = runBE O e m' hh := by
  unfold runBE
  rw [view_ag (a0 := a0) (by have := hl.hbin; omega) _ (memF_ag e.qBE hh 0 h)]
theorem Λ310_ag (hl : Lay e a0) (r : Regs w 990) (cn : ℕ) {m m' : Mem w} (h : Ag a0 m m') :
    Λ310 O e r cn m = Λ310 O e r cn m' := by
  unfold Λ310; rw [κB_ag O e hl h]
  refine congrArg _ (funext fun p => ?_)
  rw [Λ320_ag O e hl _ _ (memF_ag e.qBE p.1 0 h)]
theorem G310_ag (hl : Lay e a0) (cn : ℕ) {m m' : Mem w} (h : Ag a0 m m') :
    G310 O e cn m ↔ G310 O e cn m' := by
  unfold G310 BinInvE
  simp only [runBE_ag O e hl h, κB_ag O e hl h]
  refine and_congr Iff.rfl (forall_congr' fun p => imp_congr Iff.rfl (and_congr Iff.rfl ?_))
  exact G320_ag O e hl _ (memF_ag e.qBE p.1 0 h)
theorem runPE_ag (hl : Lay e a0) {m m' : Mem w} (h : Ag a0 m m') : runPE O e m = runPE O e m' := by
  unfold runPE; rw [view_ag hl.hov _ h]
theorem Λ300_ag (hl : Lay e a0) (r : Regs w 990) (cn : ℕ) {m m' : Mem w} (h : Ag a0 m m') :
    Λ300 O e r cn m = Λ300 O e r cn m' := by
  unfold Λ300; rw [runPE_ag O e hl h]
  refine congrArg _ (funext fun x => ?_)
  rw [Λ310_ag O e hl _ _ (merge_ag _ _ h _)]
theorem G300_ag (hl : Lay e a0) (cn : ℕ) {m m' : Mem w} (h : Ag a0 m m') :
    G300 O e cn m ↔ G300 O e cn m' := by
  unfold G300
  rw [runPE_ag O e hl h]
  refine and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl ?_)))
  exact G310_ag O e hl _ (merge_ag _ _ h _)
theorem ZX_ag (hl : Lay e a0) {m m' : Mem w} (h : Ag a0 m m') : ZX e m ↔ ZX e m' := by
  unfold ZX
  refine forall_congr' fun a => imp_congr Iff.rfl (imp_congr Iff.rfl ?_)
  rw [h _ (by have := hl.hXA; omega)]
end laws
section run
variable {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (e : EG w) (hc : ECtl e P ctl0)
  (he : EGOK e)
include hc he in
theorem extract_junk {a0 : ℕ} (hl : Lay e a0) (s0 : Regs w 990) (hs0 : pcv s0 = 0)
    (hd : dn s0 = false) (hcmd : s0 0 = wd w 2) (m m' : Mem w) (hz : ZX e m)
    (hG : G300 O e (cnt s0) m) (h : Ag a0 m m') (fuel : ℕ) (hf : 1 + F300 e ≤ fuel) :
    (gM P dn Cm Sm ctl0).run O fuel s0 m' = (gM P dn Cm Sm ctl0).run O fuel s0 m ∧
    (gM P dn Cm Sm ctl0).run O fuel s0 m = (Λ300 O e s0 (cnt s0) m).map some := by
  have e1 := extract_eq (Cm := Cm) (Sm := Sm) O e hc he s0 hs0 hd hcmd m hz hG
  have e2 := extract_eq (Cm := Cm) (Sm := Sm) O e hc he s0 hs0 hd hcmd m' ((ZX_ag e hl h).mp hz)
    ((G300_ag O e hl _ h).mp hG)
  have hn : ∀ mm, (gM P dn Cm Sm ctl0).run O (1 + F300 e) s0 mm =
      (Λ300 O e s0 (cnt s0) mm).map some → none ∉ ((gM P dn Cm Sm ctl0).run O (1 + F300 e) s0 mm).support := by
    intro mm hmm hn
    rw [hmm, PMF.support_map] at hn
    obtain ⟨y, -, hy⟩ := hn
    cases hy
  rw [run_mono _ O _ s0 m (hn m e1) fuel hf, run_mono _ O _ s0 m' (hn m' e2) fuel hf, e1, e2,
    Λ300_ag O e hl s0 (cnt s0) h]
  exact ⟨rfl, rfl⟩
end run
end CombX.ExtJunk
end
section
set_option autoImplicit false
namespace CombX.PostJunk
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall OblivRAMLib2.SecX SmallX CombX.Look CombX.LkJunk CombX.Junk2 CombX.ExtJunk CombX.ExtG
variable {w K n : ℕ}
theorem lookups_Q {m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
    (Q : Regs w K → Mem w → LHist w → Prop)
    (hQ : ∀ r mem h, Q r mem h →
      ∀ x, some x ∈ (M.run O fuel (setIn r (lookupCmdX S₁ S₂ (a.next h))) mem).support →
        Q x.1 x.2.1 (h ++ [(combAnswer S₁ S₂ (a.next h) (answer x.1), x.2.2)])) :
    ∀ (T : ℕ) (r : Regs w K) (mem : Mem w) (h : LHist w), Q r mem h →
      ∀ x, some x ∈ (realLookupsX M fuel O a S₁ S₂ T r mem h).support → Q x.1 x.2.1 x.2.2 := by
  intro T
  induction T with
  | zero =>
    intro r mem h hq x hx
    simp only [realLookupsX, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at hx
    subst hx; exact hq
  | succ T ih =>
    intro r mem h hq x hx
    simp only [realLookupsX, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    rcases y with _ | ⟨r', m', tr⟩
    · simp at hx
    · exact ih _ _ _ (hQ r mem h hq _ hy) x hx
section comb
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0) (e : EG w)
  (hc : ECtl e P ctl0) (he : EGOK e)
variable {nP jP m₁P fP : ℕ} {HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)}
  {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
  {teP : Trace} {LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC m₁C fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {teC : Trace} {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
include h hc he
theorem post_junk_comb (SP : LkX p.MP fP jP HP RepP teP LTP)
    (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ p.Cl)
    (hbP : 3 * n ≤ p.bB) (hl : Lay e (3 * n))
    {m₁ m₂ : ℕ} (a : OblivHT.Adversary w n) (T fuel : ℕ) (hfL : fL fP fB fC ≤ fuel)
    (hfE : 1 + F300 e ≤ fuel)
    (r1 : Regs w 990) (mem1 mem1' : Mem w) (tb : Trace) (hag : Ag (3 * n) mem1 mem1')
    (ℓ : Fin p.B → Fin LB → Option (Fin nB)) (hq : QL p RepP RepB RepC O ℓ r1 mem1 [])
    (hEx : ∀ x, some x ∈ (realLookupsX (gM P dn Cm Sm ctl0) fuel O a
        (readArrAt (3 * n) m₁ mem1) (readArrAt (3 * n + 3 * m₁) m₂ mem1) T r1 mem1 []).support →
      ZX e x.2.1 ∧ G300 O e (cnt x.1) x.2.1) :
    postB m₁ m₂ (gM P dn Cm Sm ctl0) fuel O a T r1 mem1' tb =
      postB m₁ m₂ (gM P dn Cm Sm ctl0) fuel O a T r1 mem1 tb := by
  have hw := h.hw
  have hQ : ∀ (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) r mem hh,
      QL p RepP RepB RepC O ℓ r mem hh →
      none ∉ ((gM P dn Cm Sm ctl0).run O fuel (setIn r (lookupCmdX S₁ S₂ (a.next hh))) mem).support ∧
      ∀ x, some x ∈ ((gM P dn Cm Sm ctl0).run O fuel
          (setIn r (lookupCmdX S₁ S₂ (a.next hh))) mem).support →
        (∀ e ∈ x.2.2, ¬ e.2 < 3 * n) ∧
        QL p RepP RepB RepC O ℓ x.1 x.2.1 (hh ++ [(combAnswer S₁ S₂ (a.next hh) (answer x.1),
          x.2.2)]) := by
    intro S₁ S₂ r mem hh hq'
    obtain ⟨hp0, hc0, XP, X, XC, hI⟩ := hq'
    obtain ⟨hn, hx⟩ := lookup_step (Cm := Cm) (Sm := Sm) O h SP SB SC hP0 hB0 hC0 hlay haP haB haC
      hb S₁ S₂ (a.next hh) r mem hp0 hc0 XP ℓ X XC hI fuel hfL
    refine ⟨hn, fun x hx' => ?_⟩
    obtain ⟨hpt, hp', hc', XP', X', XC', hI'⟩ := hx x hx'
    exact ⟨fun e he => by have := hpt e he; omega, hp', hc', XP', X', XC', hI'⟩
  refine post_junk m₁ m₂ _ fuel O a T (fun x => x < 3 * n) (fun x hx h' => by omega) r1 mem1 mem1'
    tb (fun x hx => hag x (by omega)) (QL p RepP RepB RepC O ℓ) (hQ _ _) hq ?_
  intro x hx m' hm'
  have hqx := lookups_Q _ fuel O a _ _ _ (fun r mem hh hq' x hx => (hQ _ _ r mem hh hq').2 x hx |>.2)
    T r1 mem1 [] hq x hx
  obtain ⟨hp0, -, -⟩ := hqx
  obtain ⟨hz, hG⟩ := hEx x hx
  set s := setIn x.1 extractCmd
  have e3 : ∀ i : Fin (990 + 3), 3 ≤ i.val → s i = x.1 i := fun i hi => by
    simp only [s, setIn]; rw [dif_neg (by omega)]
  have hp : pcv s = 0 := by unfold pcv; rw [e3 pcR (by simp [pcR])]; exact hp0
  have s0 : s 0 = wd w 2 := rfl
  have s2 : s 2 = Word.zero w := rfl
  have z4 : Word.zero w ≠ wd w 4 := by
    rw [← wd_zero']; exact wd_ne hw (by norm_num) (by norm_num) (by norm_num)
  have hd : dn s = false := by simp [dn, hp, s2, z4]
  have hcs : cnt s = cnt x.1 := by
    unfold cnt; rw [e3 iHi (by simp [iHi]), e3 iLo (by simp [iLo])]
  exact (extract_junk O e hc he hl s hp hd s0 x.2.1 m' hz (by rw [hcs]; exact hG)
    (fun c hc' => hm' c (by omega)) fuel hfE).1
end comb
end CombX.PostJunk
end
section
set_option autoImplicit false
namespace CombX.PostQ
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall OblivRAMLib2.SecX SmallX CombX.Look CombX.LkJunk CombX.Junk2 CombX.ExtJunk CombX.ExtG CombX.PostJunk CombX.BuildG CombX.Real140 CombX.Real140Q
variable {w : ℕ}
section comb
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0) (e : EG w)
  (hc : ECtl e P ctl0) (he : EGOK e)
variable {nP jP m₁P fP : ℕ} {HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)}
  {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
  {teP : Trace} {LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC m₁C fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {teC : Trace} {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
include h hc he in
theorem insensQ_post (g : BG w) (SP : LkX p.MP fP jP HP RepP teP LTP)
    (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ p.Cl)
    (hbP : 3 * g.q.n ≤ p.bB) (hl : Lay e (3 * g.q.n))
    {m₁ m₂ : ℕ} (a : OblivHT.Adversary w g.q.n) (T fuel : ℕ) (hfL : fL fP fB fC ≤ fuel)
    (hfE : 1 + F300 e ≤ fuel) (tpre : Trace) :
    InsensQ g (QP (P := P) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) p RepP RepB RepC O e g.q.n m₁ m₂ a
      T fuel) (Gpost (m₁ := m₁) (m₂ := m₂) (gM P dn Cm Sm ctl0) fuel O a T tpre) := by
  rintro ⟨r1, mem1, t1⟩ ⟨r1', mem1', t1'⟩ ⟨⟨ℓ, hq⟩, hEx⟩ h1 h2 h3
  simp only at h1 h2 h3
  subst h1 h2
  exact (post_junk_comb O h e hc he SP SB SC hP0 hB0 hC0 hlay haP haB haC hb hbP hl a T fuel hfL hfE
    r1 mem1 mem1' (tpre ++ t1) h3 ℓ hq hEx).symm
end comb
end CombX.PostQ
end
section
set_option autoImplicit false
namespace CombX.ExtHyb
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.BuildPh CombX.Loop CombX.BuildG CombX.ExtG SmallX
variable {w : ℕ}
noncomputable def κX {LB : ℕ} {Z : Type} (B : ℕ) (κE : (Fin LB → Bool) → PMF Z) (te : Trace)
    (mk : Fin B → Fin LB → Bool) (gB : Fin B → Z → Regs w 960 × Mem w) (h : List (Res w)) :
    PMF (Res w) :=
  if hh : h.length < B then
    (κE (mk ⟨h.length, hh⟩)).map fun z => ((gB ⟨h.length, hh⟩ z).1, (gB ⟨h.length, hh⟩ z).2, te)
  else PMF.pure dRes
theorem cnB_const (c0 : ℕ) (t : Trace) (h : List (Res w)) (hh : ∀ x ∈ h, x.2.2 = t) :
    cnB c0 h = c0 + h.length * t.length := by
  unfold cnB
  congr 1
  rw [List.map_congr_left (g := fun _ => t.length) (fun x hx => by rw [hh x hx]), List.map_const',
    List.sum_replicate, smul_eq_mul]
theorem nfLaw_map_some {X Y : Type} (d : X) (μ : PMF Y) (f : Y → X) :
    nfLaw d (μ.map fun y => some (f y)) = μ.map f := by
  unfold nfLaw; rw [PMF.map_comp]; rfl
theorem nfLaw_pure_some {X : Type} (d x : X) : nfLaw d (PMF.pure (some x)) = PMF.pure x := by
  unfold nfLaw; rw [PMF.pure_map]; rfl
theorem bind_congr_supp {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha]; simp
section ext
variable (O : Oracle w) (e : EG w)
variable {nP jP fP : ℕ} {HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)}
  {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
  {teP : Trace} {LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {nB jB m₁B LB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [iF : Fintype Λ₁] [iN : Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {teC : Trace} {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
theorem view_bin_pre (mem mP : Mem w) (h : List (Res w)) (j : ℕ) (hj : h.length ≤ j)
    (hjB : j < e.g.q.B) :
    view (e.g.q.binA + e.g.q.st * j) e.g.q.st (memF e.qBE 0 (merge e.g.q.ovA e.g.SpP mem mP) h) =
      view (e.g.q.binA + j * e.g.q.st) e.g.q.st mem := by
  have hle : e.g.q.st * j + e.g.q.st ≤ e.g.q.st * e.g.q.B := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hjB
  have hhj : e.g.q.st * h.length ≤ e.g.q.st * j := Nat.mul_le_mul_left _ hj
  have h1 := CombX.LkB.bins_ovA e.g
  funext a
  simp only [view]
  split_ifs with ha
  · rw [memF_frame_hi e.qBE _ h 0 _ (by
      show e.g.q.binA + e.g.q.st * (0 + h.length) ≤ e.g.q.binA + e.g.q.st * j + a
      rw [Nat.zero_add]; omega)]
    unfold merge
    rw [if_neg (by omega), Nat.mul_comm j]
  · rfl
theorem view_combS_post (mem mP : Mem w) (h : List (Res w)) (hh : h.length ≤ e.g.q.B) :
    view e.g.bC e.g.SpC (memF e.qBE 0 (merge e.g.q.ovA e.g.SpP mem mP) h) =
      view e.g.bC e.g.SpC mem := by
  have hhj : e.g.q.st * h.length ≤ e.g.q.st * e.g.q.B := Nat.mul_le_mul_left _ hh
  have h1 := CombX.LkB.bins_ovA e.g
  have h2 := ovA_bC e.g
  funext a
  simp only [view]
  split_ifs with ha
  · rw [memF_frame_hi e.qBE _ h 0 _ (by
      show e.g.q.binA + e.g.q.st * (0 + h.length) ≤ e.g.bC + a
      rw [Nat.zero_add]; omega)]
    unfold merge
    rw [if_neg (by simp only [BG.bC]; omega)]
  · rfl
variable (SP : LkX e.g.MP e.fuPe jP HP RepP teP LTP)
  (SB : CombX.SpecB2 e.g.MB e.fuBe jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
  (SC : LkX e.g.MC e.fuCe jC HC RepC teC LTC)
  (XP : Fin nP → Elem w) (ℓ : Fin e.g.q.B → Fin LB → Option (Fin nB))
  (X : Fin e.g.q.B → Fin nB → Elem w) (XC : Fin nC → Elem w) (mem : Mem w)
  (hRP : RepP O XP (fun _ => Word.zero w) (view e.g.q.ovA e.g.SpP mem))
  (hRB : ∀ u : Fin e.g.q.B, RepB O (ℓ u) (X u) (fun _ => Word.zero w)
    (view (e.g.q.binA + u * e.g.q.st) e.g.q.st mem))
  (hRC : RepC O XC (fun _ => Word.zero w) (view e.g.bC e.g.SpC mem))
include SP SB SC hRP hRB hRC in
theorem ext_hyb (hC : e.g.C < 2 ^ w * 2 ^ w)
    (htP : ∀ a ∈ teP, a.2 < e.g.SpP) (htB : ∀ a ∈ teB, a.2 < e.g.q.st)
    (htC : ∀ a ∈ teC, a.2 < e.g.SpC) (cn : ℕ)
    (hcn : cn + teP.length + e.g.q.B * teB.length + teC.length + K330 e < e.g.C) :
    ∃ (rP : Regs w 960) (mP : Mem w) (gB : Fin e.g.q.B → Z → Regs w 960 × Mem w)
      (rC : Regs w 960) (mC : Mem w),
      readArr nP mP = XP ∧
      (∀ u, ∀ z ∈ (κE (marks (ℓ u) (X u))).support,
        readArr nB (gB u z).2 = outArr (ℓ u) (X u) (θ' (marks (ℓ u) (X u)) z)) ∧
      readArr nC mC = XC ∧
      G300 O e cn mem ∧
      ∀ r : Regs w 990, Λ300 O e r cn mem =
        ((loopLaw (κX e.g.q.B κE teB (fun u => marks (ℓ u) (X u)) gB) (τB e.qBE) e.g.q.B []).bind
          fun p => ((Λ330 e (ext (baseB (ext r rP) p.1) rC) (cnB (cn + teP.length) p.1 + teC.length)
            (merge e.g.bC e.g.SpC (memF e.qBE 0 (merge e.g.q.ovA e.g.SpP mem mP) p.1) mC)).map
              (addT (relT e.g.bC teC))).map (addT p.2)).map (addT (relT e.g.q.ovA teP)) := by
  obtain ⟨rP, mP, hrunP, hreadP⟩ := SP.extract O XP _ _ hRP
  obtain ⟨rC, mC, hrunC, hreadC⟩ := SC.extract O XC _ _ hRC
  choose gB hrunB hreadB using fun u => SB.extract O (ℓ u) (X u) _ _ (hRB u)
  set mem' := merge e.g.q.ovA e.g.SpP mem mP with hmem'
  set κ := κX e.g.q.B κE teB (fun u => marks (ℓ u) (X u)) gB with hκ
  have ePE : runPE O e mem = PMF.pure (some (rP, mP, teP)) := hrunP
  have eBE : ∀ h : List (Res w), (hh : h.length < e.g.q.B) →
      runBE O e mem' h = (κE (marks (ℓ ⟨h.length, hh⟩) (X ⟨h.length, hh⟩))).map
        (fun z => some ((gB ⟨h.length, hh⟩ z).1, (gB ⟨h.length, hh⟩ z).2, teB)) := by
    intro h hh
    unfold runBE
    rw [view_bin_pre e mem mP h h.length le_rfl hh]
    exact hrunB ⟨h.length, hh⟩
  have eκ : ∀ h : List (Res w), h.length < e.g.q.B → κB e.qBE O mem' h = κ h := by
    intro h hh
    unfold κB
    have := eBE h hh
    unfold runBE at this
    show nfLaw dRes (e.g.MB.run O e.fuBe We
      (view (e.g.q.binA + e.g.q.st * h.length) e.g.q.st (memF e.qBE 0 mem' h))) = κ h
    rw [this, nfLaw_map_some, hκ]
    unfold κX; rw [dif_pos hh]
  have eL : loopLaw (κB e.qBE O mem') (τB e.qBE) e.g.q.B [] = loopLaw κ (τB e.qBE) e.g.q.B [] :=
    CombX.LoopPi.loopLaw_congr _ _ _ _ e.g.q.B [] fun h _ hh => ⟨eκ h (by simpa using hh), rfl⟩
  have eCE : ∀ h : List (Res w), h.length ≤ e.g.q.B →
      runCE O e (memF e.qBE 0 mem' h) = PMF.pure (some (rC, mC, teC)) := by
    intro h hh
    unfold runCE
    rw [view_combS_post e mem mP h hh]
    exact hrunC
  have hinv : ∀ p ∈ (loopLaw κ (τB e.qBE) e.g.q.B []).support,
      p.1.length = e.g.q.B ∧ ∀ x ∈ p.1, x.2.2 = teB := by
    intro p hp
    refine ⟨by rw [loopLaw_length _ _ _ _ p hp]; simp, ?_⟩
    refine CombX.LkB.loopLaw_inv κ (τB e.qBE) (fun h => ∀ x ∈ h, x.2.2 = teB) e.g.q.B
      (fun h x hQ hh hx => ?_) e.g.q.B [] p (by simp) (by simp) hp
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hQ y hy
    · rw [List.mem_singleton] at hy; subst hy
      rw [hκ] at hx; unfold κX at hx; rw [dif_pos hh, PMF.support_map] at hx
      obtain ⟨z, -, rfl⟩ := hx; rfl
  have hmul : ∀ k, k < e.g.q.B → k * teB.length + teB.length ≤ e.g.q.B * teB.length := by
    intro k hk
    have := Nat.mul_le_mul_right teB.length (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at this; exact this
  refine ⟨rP, mP, gB, rC, mC, hreadP, fun u z hz => hreadB u z hz, hreadC, ?_, ?_⟩
  ·
    refine ⟨by rw [ePE]; simp, fun x hx => ?_⟩
    rw [ePE, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at hx
    subst hx
    dsimp only
    refine ⟨htP, by omega, ?_, ?_⟩
    ·
      refine ⟨fun h => h.length ≤ e.g.q.B ∧ ∀ x ∈ h, x.2.2 = teB, ⟨by simp, by simp⟩,
        fun h hR hh => ?_⟩
      rw [eBE h hh]
      have hcn' := cnB_const (cn + teP.length) teB h hR.2
      have hm := hmul h.length hh
      refine ⟨by simp, by omega, fun x hx => ?_⟩
      rw [PMF.support_map] at hx
      obtain ⟨z, -, hz⟩ := hx
      rw [Option.some.injEq] at hz; subst hz
      refine ⟨htB, by dsimp only; omega, by simp only [List.length_append, List.length_singleton]; omega,
        fun y hy => ?_⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact hR.2 y hy
      · rw [List.mem_singleton] at hy; subst hy; rfl
    · intro p hp
      rw [eL] at hp
      obtain ⟨hl, hte⟩ := hinv p hp
      have hcn' := cnB_const (cn + teP.length) teB p.1 hte
      rw [hl] at hcn'
      refine ⟨by omega, by rw [eCE p.1 hl.le]; simp, fun x hx => ?_⟩
      rw [eCE p.1 hl.le, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at hx
      subst hx
      exact ⟨htC, by dsimp only; omega⟩
  · intro r
    unfold Λ300
    rw [ePE, nfLaw_pure_some, PMF.pure_bind]
    dsimp only
    unfold Λ310
    rw [eL]
    congr 1
    refine bind_congr_supp _ _ _ fun p hp => ?_
    unfold Λ320
    rw [eCE p.1 (hinv p hp).1.le, nfLaw_pure_some, PMF.pure_bind]
theorem reps_of_lkInv (p : LkP w) {nP nB LB nC : ℕ}
    {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
    {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
    {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
    (hbP : p.bP = e.g.q.ovA) (hSP : p.SpP = e.g.SpP) (hbB : p.bB = e.g.q.binA)
    (hSB : p.SpB = e.g.q.st) (hpB : p.B = e.g.q.B) (hbC : p.bC = e.g.bC) (hSC : p.SpC = e.g.SpC)
    (XP : Fin nP → Elem w) (ℓ : Fin p.B → Fin LB → Option (Fin nB)) (X : Fin p.B → Fin nB → Elem w)
    (XC : Fin nC → Elem w) (mem : Mem w) (hI : LkInv p RepP RepB RepC O XP ℓ X XC mem) :
    RepP O XP (fun _ => Word.zero w) (view e.g.q.ovA e.g.SpP mem) ∧
    (∀ u : Fin e.g.q.B, RepB O (ℓ (Fin.cast hpB.symm u)) (X (Fin.cast hpB.symm u))
      (fun _ => Word.zero w) (view (e.g.q.binA + u * e.g.q.st) e.g.q.st mem)) ∧
    RepC O XC (fun _ => Word.zero w) (view e.g.bC e.g.SpC mem) := by
  obtain ⟨h1, h2, h3⟩ := hI
  refine ⟨by rw [← hbP, ← hSP]; exact h1, fun u => ?_, by rw [← hbC, ← hSC]; exact h3⟩
  have := h2 (Fin.cast hpB.symm u)
  rw [hbB, hSB] at this
  exact this
end ext
end CombX.ExtHyb
end
section
set_option autoImplicit false
namespace CombX.PostGood
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall OblivRAMLib2.SecX SmallX CombX.Look CombX.LkJunk CombX.Junk2 CombX.ExtJunk CombX.ExtG CombX.PostJunk CombX.BuildG CombX.PostQ CombX.ExtHyb
variable {w : ℕ}
section comb
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0)
variable {nP jP fP : ℕ} {HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)}
  {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
  {teP : Trace} {LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [iF : Fintype Λ₁] [iN : Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {teC : Trace} {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
include h in
theorem lookup_hi (SP : LkX p.MP fP jP HP RepP teP LTP)
    (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ p.Cl)
    {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (q : Option (Word w))
    (r : Regs w 990) (mem : Mem w) (hr0 : pcv r = 0) (hc0 : cnt r = 0)
    (XP : Fin nP → Elem w) (ℓ : Fin p.B → Fin LB → Option (Fin nB))
    (X : Fin p.B → Fin nB → Elem w) (XC : Fin nC → Elem w)
    (hI : LkInv p RepP RepB RepC O XP ℓ X XC mem) (fuel : ℕ) (hf : fL fP fB fC ≤ fuel) :
    ∀ x, some x ∈ ((gM P dn Cm Sm ctl0).run O fuel (setIn r (lookupCmdX S₁ S₂ q)) mem).support →
      ∀ e ∈ x.2.2, e.2 < p.bC + p.SpC := by
  have hn := (lookup_step (Cm := Cm) (Sm := Sm) O h SP SB SC hP0 hB0 hC0 hlay haP haB haC hb S₁ S₂
    q r mem hr0 hc0 XP ℓ X XC hI (fL fP fB fC) le_rfl).1
  set s := setIn r (lookupCmdX S₁ S₂ q) with hs
  obtain ⟨hp0, hdn, hs1, -, -, hcs, -, -⟩ := start_state h.hw S₁ S₂ q r hr0
  obtain ⟨hRP, hRB, hRC⟩ := hI
  obtain ⟨GP, GB, GC, F, -, -, -, -, hrun⟩ := lookup_run (Cm := Cm) (Sm := Sm) O h SP SB SC
    hP0 hB0 s mem hp0 hdn hs1 XP ℓ X XC hRP hRB hRC hlay haP haB haC
    (fun a b c => by rw [hcs, hc0]; have := hb a b c; omega)
  intro x hx
  rw [run_mono _ O _ s mem hn fuel hf, fL, hrun] at hx
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨a, -, u, -, b, -, c, -, hx⟩ := hx
  obtain rfl := Option.some.inj hx
  intro e he
  simp only [relT, List.mem_append, List.mem_map] at he
  have hu : u.val * p.SpB + p.SpB ≤ p.B * p.SpB := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ u.isLt
  rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
  · have := haP a e' he'; have := hlay.1; have := hlay.2; simp only; omega
  · have := haB b e' he'; have := hlay.1; have := hlay.2; simp only; omega
  · have := haC c e' he'; simp only; omega
include h in
theorem lookups_good (e : EG w) (SP : LkX p.MP fP jP HP RepP teP LTP)
    (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (SPe : LkX e.g.MP e.fuPe jP HP RepP teP LTP)
    (SBe : CombX.SpecB2 e.g.MB e.fuBe jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SCe : LkX e.g.MC e.fuCe jC HC RepC teC LTC)
    (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ p.Cl)
    (hbP : p.bP = e.g.q.ovA) (hSP : p.SpP = e.g.SpP) (hbB : p.bB = e.g.q.binA)
    (hSB : p.SpB = e.g.q.st) (hpB : p.B = e.g.q.B) (hbC : p.bC = e.g.bC) (hSC : p.SpC = e.g.SpC)
    (hX : p.bC + p.SpC ≤ e.XA + 3 * e.NT) (hC : e.g.C < 2 ^ w * 2 ^ w)
    (htP : ∀ a ∈ teP, a.2 < e.g.SpP) (htB : ∀ a ∈ teB, a.2 < e.g.q.st)
    (htC : ∀ a ∈ teC, a.2 < e.g.SpC)
    (hcn : teP.length + e.g.q.B * teB.length + teC.length + K330 e < e.g.C)
    {n m₁ m₂ : ℕ} (a : OblivHT.Adversary w n) (T fuel : ℕ) (hfL : fL fP fB fC ≤ fuel)
    (r1 : Regs w 990) (mem1 : Mem w) (ℓ : Fin p.B → Fin LB → Option (Fin nB))
    (hq : QL p RepP RepB RepC O ℓ r1 mem1 []) (hz : ZX e mem1) :
    ∀ x, some x ∈ (realLookupsX (gM P dn Cm Sm ctl0) fuel O a
        (readArrAt (3 * n) m₁ mem1) (readArrAt (3 * n + 3 * m₁) m₂ mem1) T r1 mem1 []).support →
      ZX e x.2.1 ∧ G300 O e (cnt x.1) x.2.1 := by
  have hstep : ∀ r mem hh, (QL p RepP RepB RepC O ℓ r mem hh ∧ ZX e mem) →
      ∀ y, some y ∈ ((gM P dn Cm Sm ctl0).run O fuel (setIn r (lookupCmdX
          (readArrAt (3 * n) m₁ mem1) (readArrAt (3 * n + 3 * m₁) m₂ mem1) (a.next hh))) mem).support →
        QL p RepP RepB RepC O ℓ y.1 y.2.1 (hh ++ [(combAnswer (readArrAt (3 * n) m₁ mem1)
          (readArrAt (3 * n + 3 * m₁) m₂ mem1) (a.next hh) (answer y.1), y.2.2)]) ∧ ZX e y.2.1 := by
    intro r mem hh hq' y hy
    obtain ⟨⟨hp0, hc0, XP, X, XC, hI⟩, hzx⟩ := hq'
    obtain ⟨-, hx'⟩ := lookup_step (Cm := Cm) (Sm := Sm) O h SP SB SC hP0 hB0 hC0 hlay haP haB haC
      hb (readArrAt (3 * n) m₁ mem1) (readArrAt (3 * n + 3 * m₁) m₂ mem1) (a.next hh) r mem hp0 hc0
      XP ℓ X XC hI fuel hfL
    obtain ⟨-, hp', hc', XP', X', XC', hI'⟩ := hx' y hy
    have hhi := lookup_hi (Cm := Cm) (Sm := Sm) O h SP SB SC hP0 hB0 hC0 hlay haP haB haC hb
      (readArrAt (3 * n) m₁ mem1) (readArrAt (3 * n + 3 * m₁) m₂ mem1) (a.next hh) r mem hp0 hc0
      XP ℓ X XC hI fuel hfL y hy
    refine ⟨⟨hp', hc', XP', X', XC', hI'⟩, fun c h1 h2 => ?_⟩
    rw [run_frame _ O fuel _ mem y.1 y.2.1 y.2.2 hy _ (fun e' he' _ => by
      have := hhi e' he'; omega)]
    exact hzx c h1 h2
  intro x hx
  have key := lookups_Q (gM P dn Cm Sm ctl0) fuel O a (readArrAt (3 * n) m₁ mem1)
    (readArrAt (3 * n + 3 * m₁) m₂ mem1)
    (fun r mem hh => QL p RepP RepB RepC O ℓ r mem hh ∧ ZX e mem) hstep T r1 mem1 [] ⟨hq, hz⟩ x hx
  obtain ⟨⟨-, hc0, XP, X, XC, hI⟩, hzx⟩ := key
  refine ⟨hzx, ?_⟩
  obtain ⟨h1, h2, h3⟩ := reps_of_lkInv O e p hbP hSP hbB hSB hpB hbC hSC XP ℓ X XC x.2.1 hI
  rw [hc0]
  obtain ⟨-, -, -, -, -, -, -, -, hG, -⟩ := ext_hyb O e SPe SBe SCe XP
    (fun u => ℓ (Fin.cast hpB.symm u)) (fun u => X (Fin.cast hpB.symm u)) XC x.2.1 h1 h2 h3 hC
    htP htB htC 0 (by omega)
  exact hG
include h in
theorem qp_of (e : EG w) (SP : LkX p.MP fP jP HP RepP teP LTP)
    (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (SPe : LkX e.g.MP e.fuPe jP HP RepP teP LTP)
    (SBe : CombX.SpecB2 e.g.MB e.fuBe jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SCe : LkX e.g.MC e.fuCe jC HC RepC teC LTC)
    (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ p.Cl)
    (hbP : p.bP = e.g.q.ovA) (hSP : p.SpP = e.g.SpP) (hbB : p.bB = e.g.q.binA)
    (hSB : p.SpB = e.g.q.st) (hpB : p.B = e.g.q.B) (hbC : p.bC = e.g.bC) (hSC : p.SpC = e.g.SpC)
    (hX : p.bC + p.SpC ≤ e.XA + 3 * e.NT) (hC : e.g.C < 2 ^ w * 2 ^ w)
    (htP : ∀ a ∈ teP, a.2 < e.g.SpP) (htB : ∀ a ∈ teB, a.2 < e.g.q.st)
    (htC : ∀ a ∈ teC, a.2 < e.g.SpC)
    (hcn : teP.length + e.g.q.B * teB.length + teC.length + K330 e < e.g.C)
    {n m₁ m₂ : ℕ} (a : OblivHT.Adversary w n) (T fuel : ℕ) (hfL : fL fP fB fC ≤ fuel)
    (y : Regs w 990 × Mem w × Trace) (ℓ : Fin p.B → Fin LB → Option (Fin nB))
    (hq : QL p RepP RepB RepC O ℓ y.1 y.2.1 []) (hz : ZX e y.2.1) :
    QP (P := P) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) p RepP RepB RepC O e n m₁ m₂ a T fuel y :=
  ⟨⟨ℓ, hq⟩, lookups_good (Cm := Cm) (Sm := Sm) O h e SP SB SC SPe SBe SCe hP0 hB0 hC0 hlay haP haB
    haC hb hbP hSP hbB hSB hpB hbC hSC hX hC htP htB htC hcn a T fuel hfL y.1 y.2.1 ℓ hq hz⟩
end comb
end CombX.PostGood
end
section
set_option autoImplicit false
namespace CombX.HybQ
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.CallGe CombX.LoopGe CombX.BuildGe CombX.LatGe CombX.PreGe CombX.LatGe2 CombX.JunkGe CombX.JunkB CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.LkB CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn SmallX.EmbedR960 CombX.Wrap CombX.ExpORP CombX.HybRep CombX.ExtG CombX.PostJunk
open OblivCircuit (Rec readRecs Circuit)
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem rF_state (hw : 16 ≤ w) (g : BG w) (r : Regs w 990) (cn : ℕ) :
    pcv (rF g r cn) = 0 ∧ cnt (rF g r cn) = 0 := by
  unfold rF finS
  refine ⟨?_, cnt_setCnt _ _ (Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w))⟩
  rw [pcv_setCnt]; exact pcv_setPc hw _ (by norm_num)
theorem closed_load {K N : ℕ} (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K)
    (I : Fin N → Elem w) (Sp : ℕ) (hN : 3 * N ≤ Sp) (x : Regs w K × Mem w × Trace)
    (hx : some x ∈ (M.run O f r (loadArr I)).support) (ht : ∀ e ∈ x.2.2, e.2 < Sp) :
    view 0 Sp x.2.1 = x.2.1 := by
  funext a
  simp only [view, Nat.zero_add]
  split_ifs with ha
  · rfl
  · rw [run_frame M O f r _ x.1 x.2.1 x.2.2 hx a (fun e he _ => by have := ht e he; omega)]
    unfold loadArr; rw [dif_neg (by omega)]
section hyb
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
  (ht : t.length = g.q.B) (Ro : Fin g.q.n → CombX.Roles.Role g.q.n g.q.B g.q.μ)
  (hg : BGOK g) {mb cOff : ℕ} (hC : CGeo g mb cOff) {pB cB : ℕ} (hE : EGeo g pB cB)
  (xP : Mem w) (h : List (Res w)) (hl : h.length = g.q.B) (xC : Mem w)
  (π₁ π₂ : Equiv.Perm (Fin g.m))
include ht hg hC hE hl in
theorem zx_hyb (e : EG w) (hX : g.bC + g.SpC ≤ e.XA + 3 * e.NT) :
    ZX e (mH g β hβ J t Ro xP h xC π₁ π₂) := by
  intro a h1 _
  have hA := binA_ovA g
  have hB := ovA_bC g
  rw [mH_hi g β hβ J t Ro hg hE xP h xC π₁ π₂ _ (by omega)]
  unfold merge
  rw [if_neg (by omega)]
  rw [mCp_frame _ _ _ _ _ _ _ (fun i hi => by
    rw [hC.hdst]; unfold dstC; have := hC.hbC; have := hC.hNI; have := hC.hSpC; omega)]
  exact memLat_hi g hg β hβ J t ht Ro xP _ h hl _ (by omega)
include hg hC hE hl in
theorem ql_hyb (hw : 16 ≤ w) (p : LkP w)
    (hbP : p.bP = g.q.ovA) (hSP : p.SpP = g.SpP) (hbB : p.bB = g.q.binA) (hSB : p.SpB = g.q.st)
    (hpB : p.B = g.q.B) (hbC : p.bC = g.bC) (hSC : p.SpC = g.SpC) {nP nB LB nC : ℕ}
    (RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop)
    (RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop)
    (RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop) (O : Oracle w)
    (XP : Fin nP → Elem w) (ℓ : Fin p.B → Fin LB → Option (Fin nB)) (X : Fin p.B → Fin nB → Elem w)
    (XC : Fin nC → Elem w)
    (hP : RepP O XP (fun _ => Word.zero w) (view 0 g.SpP xP))
    (hB : ∀ (u : Fin p.B), RepB O (ℓ u) (X u) (fun _ => Word.zero w)
      (view 0 g.q.st (h[u.val]'(by rw [hl, ← hpB]; exact u.2)).2.1))
    (hCR : RepC O XC (fun _ => Word.zero w) (view 0 g.SpC xC)) (r : Regs w 990) (cn : ℕ) :
    QL p RepP RepB RepC O ℓ (rF g r cn) (mH g β hβ J t Ro xP h xC π₁ π₂) [] :=
  ⟨(rF_state hw g r cn).1, (rF_state hw g r cn).2, XP, X, XC,
    lkInv_hyb g β hβ J t Ro hg hC hE xP h hl xC π₁ π₂ p hbP hSP hbB hSB hpB hbC hSC RepP RepB RepC
      O XP ℓ X XC hP hB hCR⟩
end hyb
theorem supp180 (O : Oracle w) (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B)
    (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J) (t : List ℕ) (ht : t.length = g.q.B)
    (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (xP : Mem w)
    {jB mb : ℕ} {Λ : Type}
    {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin mb → Option (Fin g.q.μ)}
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
    (cL : Fin g.q.B → Λ) (sL : Fin g.q.B → Equiv.Perm (Fin mb))
    (h : List (Res w)) (hl : h.length = g.q.B)
    (hS : ∀ (j : Fin g.q.B) (i : Fin mb) (c : Fin 3),
      (h[j.val]'(by rw [hl]; exact j.2)).2.1 (3 * g.q.μ + 3 * i.val + c.val) =
        encElem (stS g J Ro (stp := stp) (HB O) (cL j) (sL j) j i) c)
    {cOff : ℕ} (hC : CGeo g mb cOff)
    {jC mC sC : ℕ} {RepC : Oracle w → (Fin (g.q.B * mb) → Elem w) → Regs w 960 → Mem w → Prop}
    {StC : (Fin (g.q.B * mb) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * mb))}
    {tb te : Trace} {LT : OblivHTSpec.Bins jC → Trace}
    (SC : OblivHTSpec.CuckooSpec g.MC HC g.fuC jC mC sC RepC StC tb te LT)
    (hG : OblivHTSpec.GoodC jC sC (HC O) (combI (fun j => stS g J Ro (stp := stp) (HB O) (cL j) (sL j) j)))
    (htb : ∀ e ∈ tb, e.2 < g.SpC) (r : Regs w 990) (cn : ℕ) :
    ∀ y ∈ (Λ180 O g r cn (memF g.qBL 0 (memL g β hβ J t Ro xP fun _ => 1) h)).support,
      ∃ (xc : Regs w 960 × Mem w) (π₁ π₂ : Equiv.Perm (Fin g.m)),
        RepC O (OblivHTSpec.dropS (StC (OblivHTSpec.hvec (OblivHTSpec.hsh jC (HC O))
          (combI (fun j => stS g J Ro (stp := stp) (HB O) (cL j) (sL j) j))))
          (combI (fun j => stS g J Ro (stp := stp) (HB O) (cL j) (sL j) j))) xc.1 xc.2 ∧
        view 0 g.SpC xc.2 = xc.2 ∧
        y.1 = rF g (ext (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.NI)) xc.1)
          (cn + 2 * (2 * g.NI) + tb.length) ∧
        y.2.1 = mH g β hβ J t Ro xP h xc.2 π₁ π₂ := by
  set I := combI (fun j => stS g J Ro (stp := stp) (HB O) (cL j) (sL j) j) with hI
  have hS' := bins_hS g.qBL (memL g β hβ J t Ro xP fun _ => 1) g.q.μ mb hC.hst h hl
    (fun j => stS g J Ro (stp := stp) (HB O) (cL j) (sL j) j) hS
  have hD : DistinctKeys I :=
    combI_distinct g J hJ Ro (fun j => stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J Ro j))
      (cL j) ∘ ⇑(sL j)) (fun j p p' i h1 h2 => (sL j).injective (hstp _ _ _ _ i h1 h2))
  have hv := view180 g hC _ _ hS' (fun a ha => memLat_hi g hg β hβ J t ht Ro xP _ h hl a ha)
  obtain ⟨μ, h1, h2⟩ := cuckoo_build_law SC O I hD hG dRes
  obtain ⟨hnf, -⟩ := cuckoo_nf SC O I hD hG
  intro y hy
  unfold Λ180 Λ190 runC at hy
  rw [hv] at hy
  have e : nfLaw dRes (g.MC.run O g.fuC Wb (loadArr I)) = μ.map (fun x => (x.1, x.2, tb)) := h1
  rw [e, PMF.bind_map] at hy
  simp only [PMF.support_map, PMF.mem_support_bind_iff, Set.mem_image, Function.comp_apply] at hy
  obtain ⟨y1, ⟨xc, hxc, y2, hy2, rfl⟩, rfl⟩ := hy
  rw [lam200_eq] at hy2
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hy2
  obtain ⟨π₁, -, π₂, -, rfl⟩ := hy2
  refine ⟨xc, π₁, π₂, (h2 xc hxc).1, ?_, rfl, rfl⟩
  have hx' : (xc.1, xc.2, tb) ∈ (nfLaw dRes (g.MC.run O g.fuC Wb (loadArr I))).support := by
    rw [e, PMF.support_map]; exact ⟨xc, hxc, rfl⟩
  exact closed_load g.MC O g.fuC Wb I g.SpC hC.hSpC (xc.1, xc.2, tb)
    (mem_nfLaw dRes _ hnf _ hx') htb
theorem lift_inv (g : BG w) {Λ : Type} [Nonempty Λ] {m : ℕ}
    (μ : Fin g.q.B → PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w))
    (Φ : Fin g.q.B → LRes w Λ m → Prop)
    (hΦ : ∀ j, ∀ x ∈ (μ j).support, Φ j (x.1, resOf x))
    (τ' : List (LRes w Λ m) → LRes w Λ m → Trace) (p : List (LRes w Λ m) × Trace)
    (hp : p ∈ (loopLaw (κL g μ) τ' g.q.B []).support) :
    ∃ hl : p.1.length = g.q.B, ∀ j : Fin g.q.B, Φ j (p.1[j.val]'(by rw [hl]; exact j.2)) := by
  have hl := loopLaw_length _ τ' g.q.B [] p hp
  simp only [List.length_nil, Nat.zero_add] at hl
  refine ⟨hl, ?_⟩
  have hQ := loopLaw_inv _ τ' (fun h => ∀ k (hk : k < h.length) (hkB : k < g.q.B),
      Φ ⟨k, hkB⟩ (h[k]'hk)) g.q.B
    (fun h x hh hlt hx => by
      intro k hk hkB
      have hk2 : k < h.length + 1 := by simpa using hk
      rcases Nat.lt_or_ge k h.length with hk' | hk'
      · rw [List.getElem_append_left hk']
        exact hh k hk' hkB
      · have hke : k = h.length := by omega
        subst hke
        have ex : (h ++ [x])[h.length]'(by simp) = x := by simp
        rw [ex]
        unfold κL at hx
        rw [dif_pos hlt, PMF.support_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact hΦ ⟨h.length, hlt⟩ y hy)
    g.q.B [] p (by simp) (fun k hk => by simp at hk) hp
  intro j
  exact hQ j.val (by rw [hl]; exact j.2) j.2
section bins
variable (g : BG w) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
  (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) {jB m s L : ℕ} {Λ : Type} [Fintype Λ] [Nonempty Λ]
  {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec g.MB HB g.fuBn jB m s L Λ act lay stp ν Z κE θ' Rep te LT)
  (O : Oracle w) (hG : ∀ j : Fin g.q.B, OblivHTSpec.GoodC jB s (HB O) (Xb g J Ro j))
def BF (j : Fin g.q.B) (x : (Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w) : Prop :=
  Rep O (lay (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J Ro j)) x.1.1)
      (OblivHTSpec.dropS (OblivHTSpec.placedSet
        (stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J Ro j)) x.1.1)) (Xb g J Ro j))
      x.2.2.1 x.2.2.2 ∧
    (∀ (i : Fin m) (c : Fin 3), x.2.2.2 (3 * g.q.μ + 3 * i.val + c.val) =
      encElem (stS g J Ro (stp := stp) (HB O) x.1.1 x.1.2 j i) c) ∧
    view 0 g.q.st x.2.2.2 = x.2.2.2
include hJ S hG in
theorem bins_law2 (hν : ∀ tr ∈ ν.support, ∀ e ∈ tr, e.2 < g.q.st) (hst : 3 * g.q.μ ≤ g.q.st)
    (τ : List (Res w) → Res w → Trace) :
    ∃ μ : Fin g.q.B → PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w),
      (∀ j, (μ j).map (fun x => (x.1, x.2.1)) =
          (PMF.uniformOfFintype (Λ × Equiv.Perm (Fin m))).bind (fun l => ν.map fun t => (l, t)) ∧
        ∀ x ∈ (μ j).support, BF g J Ro (HB := HB) (lay := lay) (stp := stp) (Rep := Rep) O j x) ∧
      loopLaw (fun h => (PMF.uniformOfFintype (Equiv.Perm (Fin g.qRD.μ))).bind (KB g J O Ro h))
          τ g.q.B [] =
        loopLaw (fun h => if hh : h.length < g.q.B then
            (μ ⟨h.length, hh⟩).map (fun x => (x.2.2.1, x.2.2.2, x.2.1)) else PMF.pure dRes)
          τ g.q.B [] := by
  have hex : ∀ j : Fin g.q.B, ∃ μ : PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w),
      (PMF.uniformOfFintype (Equiv.Perm (Fin g.q.μ))).bind (fun π =>
          nfLaw dRes (g.MB.run O g.fuBn (setIn (fun _ => Word.zero w) buildCmd)
            (loadArr (Xb g J Ro j ∘ ⇑π)))) = μ.map (fun x => (x.2.2.1, x.2.2.2, x.2.1)) ∧
      μ.map (fun x => (x.1, x.2.1)) =
          (PMF.uniformOfFintype (Λ × Equiv.Perm (Fin m))).bind (fun l => ν.map fun t => (l, t)) ∧
      ∀ x ∈ μ.support, BF g J Ro (HB := HB) (lay := lay) (stp := stp) (Rep := Rep) O j x := by
    intro j
    obtain ⟨μ, h1, h2, h3⟩ := bin_build_law2 S O (Xb g J Ro j)
      (CombX.BadG.Xb_distinct g J hJ Ro j) (hG j) dRes
    refine ⟨μ, h1, h2, fun x hx => ⟨(h3 x hx).1, (h3 x hx).2.2, ?_⟩⟩
    have hx1 : (x.2.2.1, x.2.2.2, x.2.1) ∈ ((PMF.uniformOfFintype (Equiv.Perm (Fin g.q.μ))).bind
        (fun π => nfLaw dRes (g.MB.run O g.fuBn (setIn (fun _ => Word.zero w) buildCmd)
          (loadArr (Xb g J Ro j ∘ ⇑π))))).support := by
      rw [h1, PMF.support_map]; exact ⟨x, hx, rfl⟩
    rw [PMF.mem_support_bind_iff] at hx1
    obtain ⟨π, -, hπ⟩ := hx1
    have hnf := bin_nf S O (Xb g J Ro j) (CombX.BadG.Xb_distinct g J hJ Ro j) (hG j) π
    have hrun := mem_nfLaw dRes _ hnf _ hπ
    have hν' : x.2.1 ∈ ν.support := by
      have h4 : (x.1, x.2.1) ∈ (μ.map (fun x => (x.1, x.2.1))).support := by
        rw [PMF.support_map]; exact ⟨x, hx, rfl⟩
      rw [h2, PMF.mem_support_bind_iff] at h4
      obtain ⟨l, -, h5⟩ := h4
      rw [PMF.support_map] at h5
      obtain ⟨tr, htr, e5⟩ := h5
      rw [← (Prod.mk.inj e5).2]; exact htr
    exact closed_load g.MB O g.fuBn _ (Xb g J Ro j ∘ ⇑π) g.q.st hst (x.2.2.1, x.2.2.2, x.2.1) hrun
      (hν _ hν')
  choose μ h1 h2 h3 using hex
  refine ⟨μ, fun j => ⟨h2 j, h3 j⟩, ?_⟩
  refine CombX.LoopPi.loopLaw_congr _ _ _ _ g.q.B [] fun h _ hh => ⟨?_, rfl⟩
  simp only [List.length_nil, Nat.zero_add] at hh
  rw [dif_pos hh, ← h1]
  refine congrArg (PMF.bind _) (funext fun σ => ?_)
  unfold KB; rw [dif_pos hh]; rfl
include hJ S hG in
theorem bins_law_lift2 (hν : ∀ tr ∈ ν.support, ∀ e ∈ tr, e.2 < g.q.st) (hst : 3 * g.q.μ ≤ g.q.st)
    (τ : List (Res w) → Res w → Trace) :
    ∃ μ : Fin g.q.B → PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w),
      (∀ j, (μ j).map (fun x => (x.1, x.2.1)) =
          (PMF.uniformOfFintype (Λ × Equiv.Perm (Fin m))).bind (fun l => ν.map fun t => (l, t))) ∧
      loopLaw (fun h => (PMF.uniformOfFintype (Equiv.Perm (Fin g.qRD.μ))).bind (KB g J O Ro h))
          τ g.q.B [] =
        (loopLaw (κL g μ) (fun h y => τ (h.map Prod.snd) y.2) g.q.B []).map
          (fun p => (p.1.map Prod.snd, p.2)) ∧
      ∀ p ∈ (loopLaw (κL g μ) (fun h y => τ (h.map Prod.snd) y.2) g.q.B []).support,
        ∃ hl : p.1.length = g.q.B, ∀ j : Fin g.q.B,
          BF g J Ro (HB := HB) (lay := lay) (stp := stp) (Rep := Rep) O j
            ((p.1[j.val]'(by rw [hl]; exact j.2)).1, (p.1[j.val]'(by rw [hl]; exact j.2)).2.2.2,
              (p.1[j.val]'(by rw [hl]; exact j.2)).2.1, (p.1[j.val]'(by rw [hl]; exact j.2)).2.2.1) := by
  obtain ⟨μ, hμ, he⟩ := bins_law2 g J hJ Ro S O hG hν hst τ
  refine ⟨μ, fun j => (hμ j).1, ?_, ?_⟩
  · rw [he]; exact bins_lift g μ τ
  · exact lift_inv g μ (fun j y => BF g J Ro (HB := HB) (lay := lay) (stp := stp) (Rep := Rep) O j
      (y.1, y.2.2.2, y.2.1, y.2.2.1)) (fun j x hx => (hμ j).2 x hx) _
end bins
end CombX.HybQ
end
section
set_option autoImplicit false
namespace CombX.Close140Q
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.CallGe CombX.LoopGe CombX.BuildGe CombX.LatGe CombX.PreGe CombX.LatGe2 CombX.JunkGe CombX.JunkB CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.LkB CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.Close140 CombX.Close140X CombX.Real140Q CombX.HybQ SmallX.EmbedR960 CombX.Wrap
open OblivCircuit (uprob)
open scoped ENNReal
variable {w : ℕ}
def Nq {X : Type*} (Q : X → Prop) : Set (Option X) := {o | ∀ y, o = some y → ¬ Q y}
theorem none_mem_Nq {X : Type*} (Q : X → Prop) : (none : Option X) ∈ Nq Q := by
  show ∀ y, (none : Option X) = some y → ¬ Q y
  intro y hy; cases hy
theorem some_mem_Nq {X : Type*} (Q : X → Prop) (y : X) : some y ∈ Nq Q ↔ ¬ Q y := by
  show (∀ y', some y = some y' → ¬ Q y') ↔ ¬ Q y
  constructor
  · intro h; exact h y rfl
  · intro h y' hy'; cases hy'; exact h
theorem om_le_one {X : Type*} (p : PMF X) (s : Set X) : p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← PMF.tsum_coe p]
  exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_self s p x
theorem tsum_opt {X : Type*} (f : Option X → ℝ≥0∞) : ∑' o, f o = f none + ∑' y, f (some y) := by
  rw [ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  symm
  rw [← (Option.some_injective X).tsum_eq]
  · simp
  · intro o ho
    cases o with
    | none => exact absurd (by simp) ho
    | some x => exact ⟨x, rfl⟩
open Classical in
theorem some_mass_Q {X : Type*} (p : PMF (Option X)) (Q : X → Prop) :
    ∑' y, (if Q y then p (some y) else 0) = 1 - p.toOuterMeasure (Nq Q) := by
  have hN : p.toOuterMeasure (Nq Q) = p none + ∑' y, (if Q y then 0 else p (some y)) := by
    rw [PMF.toOuterMeasure_apply, tsum_opt]
    congr 1
    · rw [Set.indicator_apply, if_pos (none_mem_Nq Q)]
    · refine tsum_congr fun y => ?_
      rw [Set.indicator_apply]
      by_cases hq : Q y
      · rw [if_pos hq, if_neg (fun h => (some_mem_Nq Q y).1 h hq)]
      · rw [if_neg hq, if_pos ((some_mem_Nq Q y).2 hq)]
  have hS : ∑' y, p (some y) =
      ∑' y, (if Q y then p (some y) else 0) + ∑' y, (if Q y then 0 else p (some y)) := by
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun y => ?_
    split_ifs <;> simp
  have key : ∑' y, (if Q y then p (some y) else 0) +
      (p none + ∑' y, (if Q y then 0 else p (some y))) = 1 := by
    rw [← mass_some p, hS, add_left_comm]
  rw [hN]
  exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (key ▸ le_add_self)) key
theorem Nq_pre {X : Type*} (Q : X → Prop) (f : X → X) (hf : ∀ y, Q (f y) ↔ Q y) :
    Option.map f ⁻¹' Nq Q = Nq Q := by
  ext o
  cases o with
  | none => simp [Nq]
  | some y => simp [Nq, hf]
theorem bind_bad_le {α X : Type*} (μ : PMF α) (F : α → PMF X) (s : Set X) (E : Set α)
    (h : ∀ a ∈ μ.support, a ∉ E → (F a).toOuterMeasure s = 0) :
    (μ.bind F).toOuterMeasure s ≤ μ.toOuterMeasure E := by
  classical
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · by_cases hE : a ∈ E
    · rw [Set.indicator_of_mem hE]
      calc μ a * _ ≤ μ a * 1 := mul_le_mul_of_nonneg_left (om_le_one _ _) zero_le
        _ = μ a := mul_one _
    · rw [h a ha hE, mul_zero]; exact zero_le
  · rw [PMF.mem_support_iff, not_not] at ha
    rw [ha, zero_mul]; exact zero_le
section bad
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (hJ : DistinctKeys J) (t : List ℕ) (ht : t.length = g.q.B)
  {jP mP sP : ℕ} {RepP : Oracle w → (Fin (g.q.n - g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec g.MP HP g.fuP jP mP sP RepP StP tbP teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec g.MB HB g.fuBn jB m s L Λ act lay stp ν Z κE θ' Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo g m cOff)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec g.MC HC g.fuC jC mC sC RepC StC tb teC LTC)
def GBr (Q : R3 w → Prop) (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (r : Regs w 990) (cn : ℕ) :
    Prop :=
  ∀ x ∈ (nfLaw dRes (g.MP.run O g.fuP Wb (loadArr (pIn g β J t π)))).support,
  ∀ (h : List (Res w)) (hl : h.length = g.q.B) (cL : Fin g.q.B → Λ)
    (sL : Fin g.q.B → Equiv.Perm (Fin m)),
    (∀ j : Fin g.q.B, BF g J (RoJ g β hβ π t) (HB := HB) (lay := lay) (stp := stp) (Rep := Rep) O j
      ((cL j, sL j), (h[j.val]'(by rw [hl]; exact j.2)).2.2, (h[j.val]'(by rw [hl]; exact j.2)).1,
        (h[j.val]'(by rw [hl]; exact j.2)).2.1)) →
    OblivHTSpec.GoodC jC sC (HC O)
      (combI (fun j => stS g J (RoJ g β hβ π t) (stp := stp) (HB O) (cL j) (sL j) j)) →
    ∀ y ∈ (Λ180 O g (baseB (ext r x.1) h) (cnB (cn + x.2.2.length) h)
      (memF g.qBL 0 (memL g β hβ J t (RoJ g β hβ π t) x.2.1 fun _ => 1) h)).support, Q y
include hg hJ ht SP S hstp hCG SC in
theorem L160G_badQ (Q : R3 w → Prop) (hQ : ∀ tr y, Q (addT tr y) ↔ Q y) (O : Oracle w)
    (π : Equiv.Perm (Fin g.q.n)) (r : Regs w 990) (cn : ℕ)
    (hP : OblivHTSpec.GoodC jP sP (HP O) (pIn g β J t π))
    (hB : ∀ j : Fin g.q.B, OblivHTSpec.GoodC jB s (HB O) (Xb g J (RoJ g β hβ π t) j))
    (hQg : GBr g β hβ J t (HB := HB) (lay := lay) (stp := stp) (Rep := Rep) (jC := jC) (sC := sC)
      (HC := HC) Q O π r cn)
    (TB : ℕ) (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < g.q.st) ∧ tr.length ≤ TB)
    (htb : ∀ e ∈ tb, e.2 < g.SpC)
    (hb : cn + tbP.length + g.q.B * TB + 2 * (2 * g.NI) + tb.length + K200 g < g.C)
    (hC : g.C < 2 ^ w * 2 ^ w) :
    ∃ μ : Fin g.q.B → PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w),
      (∀ j, (μ j).map (fun x => (x.1, x.2.1)) =
          (PMF.uniformOfFintype (Λ × Equiv.Perm (Fin m))).bind (fun l => ν.map fun t => (l, t))) ∧
      (L160G g β hβ J t O π r cn).toOuterMeasure (Nq Q) ≤
        (loopLaw (κL g μ) (fun h y => τB g.qBL (h.map Prod.snd) y.2) g.q.B []).toOuterMeasure
          {p | ¬ OblivHTSpec.GoodC jC sC (HC O) (combI (fun j =>
            stS g J (RoJ g β hβ π t) (stp := stp) (HB O) (coinOf p j.val).1 (coinOf p j.val).2 j))} := by
  classical
  have hst : 3 * g.q.μ ≤ g.q.st := by have := hCG.hst; omega
  obtain ⟨μ, hμ, he, hsup⟩ := bins_law_lift2 g J hJ (RoJ g β hβ π t) S O hB
    (fun tr htr => (hν tr htr).1) hst (τB g.qBL)
  refine ⟨μ, hμ, ?_⟩
  obtain ⟨hPnf, hPt⟩ := cuckoo_nf SP O _ (pIn_distinct g β J t π hJ) hP
  unfold L160G
  rw [PMF.toOuterMeasure_bind_apply]
  set E := (loopLaw (κL g μ) (fun h y => τB g.qBL (h.map Prod.snd) y.2) g.q.B []).toOuterMeasure
    {p | ¬ OblivHTSpec.GoodC jC sC (HC O) (combI (fun j =>
      stS g J (RoJ g β hβ π t) (stp := stp) (HB O) (coinOf p j.val).1 (coinOf p j.val).2 j))} with hE
  calc ∑' x, (nfLaw dRes (g.MP.run O g.fuP Wb (loadArr (pIn g β J t π)))) x * _
      ≤ ∑' x, (nfLaw dRes (g.MP.run O g.fuP Wb (loadArr (pIn g β J t π)))) x * E := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ (nfLaw dRes (g.MP.run O g.fuP Wb (loadArr (pIn g β J t π)))).support
        swap
        · rw [PMF.mem_support_iff, not_not] at hx; rw [hx, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        have hxt : x.2.2 = tbP := hPt x (mem_nfLaw dRes _ hPnf x hx)
        rw [PMF.toOuterMeasure_map_apply, Nq_pre Q _ (hQ _), he, PMF.bind_map]
        refine bind_bad_le _ _ _ _ fun p' hp' hgood => ?_
        simp only [Set.mem_ofPred_eq, not_not] at hgood
        obtain ⟨hl, hBF⟩ := hsup p' hp'
        have hpp : (p'.1.map Prod.snd, p'.2) ∈ (loopLaw (fun h =>
            (PMF.uniformOfFintype (Equiv.Perm (Fin g.qRD.μ))).bind
              (KB g J O (RoJ g β hβ π t) h)) (τB g.qBL) g.q.B []).support := by
          rw [he, PMF.support_map]; exact ⟨p', hp', rfl⟩
        have hgd := bins_good g J hJ (RoJ g β hβ π t) S O hB TB hν (cn + x.2.2.length)
          (by rw [hxt]; omega) hC (τB g.qBL) _ hpp
        have hl' : (p'.1.map Prod.snd).length = g.q.B := by rw [List.length_map, hl]
        have eget : ∀ j : Fin g.q.B, (p'.1.map Prod.snd)[j.val]'(by rw [hl']; exact j.2) =
            (p'.1[j.val]'(by rw [hl]; exact j.2)).2 := fun j => List.getElem_map _
        have ecoin : ∀ j : Fin g.q.B, coinOf p' j.val = (p'.1[j.val]'(by rw [hl]; exact j.2)).1 :=
          fun j => by unfold coinOf; rw [List.getD_eq_getElem _ _ (by rw [hl]; exact j.2)]
        have hBF' : ∀ j : Fin g.q.B, BF g J (RoJ g β hβ π t) (HB := HB) (lay := lay) (stp := stp)
            (Rep := Rep) O j (((coinOf p' j.val).1, (coinOf p' j.val).2),
              ((p'.1.map Prod.snd)[j.val]'(by rw [hl']; exact j.2)).2.2,
              ((p'.1.map Prod.snd)[j.val]'(by rw [hl']; exact j.2)).1,
              ((p'.1.map Prod.snd)[j.val]'(by rw [hl']; exact j.2)).2.1) := by
          intro j
          rw [eget j, ecoin j]
          exact hBF j
        have h180 := g180_lift O g hg β hβ J hJ t ht (RoJ g β hβ π t) x.2.1 hstp
          (fun j => (coinOf p' j.val).1) (fun j => (coinOf p' j.val).2) (p'.1.map Prod.snd) hl'
          (fun j i c => (hBF' j).2.1 i c)
          hCG SC hgood htb (cnB (cn + x.2.2.length) (p'.1.map Prod.snd))
          (by
            have hcn : cnB (cn + tbP.length) (p'.1.map Prod.snd) ≤ cn + tbP.length + g.q.B * TB := by
              have := hgd.2.2; rw [hxt] at this; exact this
            rw [hxt]; omega)
        simp only [Function.comp_apply]
        rw [if_pos h180, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro o ho hoN
        rw [PMF.support_map] at ho
        obtain ⟨y', hy', rfl⟩ := ho
        rw [PMF.support_map] at hy'
        obtain ⟨y, hy, rfl⟩ := hy'
        exact hoN _ rfl ((hQ _ _).2 (hQg x hx (p'.1.map Prod.snd) hl' (fun j => (coinOf p' j.val).1)
          (fun j => (coinOf p' j.val).2) hBF' hgood y hy))
    _ = E := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
open Classical in
include hg hJ ht SP S hstp hCG SC in
theorem good_badQ_le (Q : R3 w → Prop) (hQ : ∀ tr y, Q (addT tr y) ↔ Q y) (O : Oracle w)
    (π : Equiv.Perm (Fin g.q.n)) (r : Regs w 990) (cn : ℕ)
    (hQg : Good140 (HP := HP) (HB := HB) g β hβ J t (jP := jP) (sP := sP) (jB := jB) (s := s) O π →
      GBr g β hβ J t (HB := HB) (lay := lay) (stp := stp) (Rep := Rep) (jC := jC) (sC := sC)
        (HC := HC) Q O π r cn)
    (TB : ℕ) (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < g.q.st) ∧ tr.length ≤ TB)
    (htb : ∀ e ∈ tb, e.2 < g.SpC)
    (hb : cn + tbP.length + g.q.B * TB + 2 * (2 * g.NI) + tb.length + K200 g < g.C)
    (hC : g.C < 2 ^ w * 2 ^ w) :
    (if Good140 (HP := HP) (HB := HB) g β hβ J t (jP := jP) (sP := sP) (jB := jB) (s := s) O π
      then (L160G g β hβ J t O π r cn).toOuterMeasure (Nq Q) else 0) ≤
      (lpU (Λ × Equiv.Perm (Fin m)) g.q.B).toOuterMeasure
        {c | BadC (HB := HB) (HC := HC) g β hβ J t (stp := stp) (jC := jC) (sC := sC) O π c} := by
  split_ifs with hG
  · obtain ⟨μ, hμ, hle⟩ := L160G_badQ g hg β hβ J hJ t ht SP S hstp hCG SC Q hQ O π r cn hG.1 hG.2
      (hQg hG) TB hν htb hb hC
    refine le_trans hle (le_of_eq ?_)
    exact coin_event g μ ν hμ _ (fun cf => ¬ OblivHTSpec.GoodC jC sC (HC O) (combI (fun j =>
      stS g J (RoJ g β hβ π t) (stp := stp) (HB O) (cf j.val).1 (cf j.val).2 j)))
  · exact zero_le
end bad
end CombX.Close140Q
end
section
set_option autoImplicit false
namespace CombX.QPBranch
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.CallGe CombX.LoopGe CombX.BuildGe CombX.LatGe CombX.PreGe CombX.LatGe2 CombX.JunkGe CombX.JunkB CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.LkB CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.Close140 CombX.Close140X CombX.Real140Q CombX.HybQ CombX.Close140Q SmallX.EmbedR960 CombX.Wrap CombX.ExpORP CombX.HybRep CombX.ExtG CombX.PostJunk CombX.PostQ CombX.PostGood CombX.LkJunk
variable {w : ℕ}
section branch
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (hJ : DistinctKeys J) (t : List ℕ) (ht : t.length = g.q.B)
  {jP mP sP : ℕ} {RepP : Oracle w → (Fin (g.q.n - g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec g.MP HP g.fuP jP mP sP RepP StP tbP teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo g m cOff) {pB cB : ℕ} (hE : EGeo g pB cB)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec g.MC HC g.fuC jC mC sC RepC StC tb teC LTC)
omit iF iN in
include hg hJ ht SP hstp hCG hE SC in
theorem qp_branch (hw : 16 ≤ w)
    {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
    {ctl0 : Regs w 990 → Op w 990} (p : LkP w) (hL : LkOK p P ctl0) (e : EG w) (heg : e.g = g)
    {fP jP' fB m₁B fC jC' : ℕ} {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
    {teP' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
    {HBf : Oracle w → Word w → SmallX.Bins jB}
    {Λ₁ : Type} [iF₁ : Fintype Λ₁] [iN₁ : Nonempty Λ₁] {act₁ : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ₁}
    {lay₁ : (Fin g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin L → Option (Fin g.q.μ)}
    {stp₁ : (Fin g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin m₁B → Option (Fin g.q.μ)}
    {ν₁ : PMF Trace} {Z₁ : Type} {κE₁ : (Fin L → Bool) → PMF Z₁}
    {θ₁ : (Fin L → Bool) → Z₁ → Fin g.q.μ → Option (Fin L)}
    {GoodB : Oracle w → (Fin g.q.μ → Elem w) → Prop} {teB : Trace} {LTB : SmallX.Bins jB → Trace}
    {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
    {teC' : Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
    (SPl : LkX p.MP fP jP' HPf RepP teP' LTP')
    (SBl : CombX.SpecB2 p.MB fB jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
    (SCl : LkX p.MC fC jC' HCf RepC teC' LTC')
    (SPe : LkX e.g.MP e.fuPe jP' HPf RepP teP' LTP')
    (SBe : CombX.SpecB2 e.g.MB e.fuBe jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
    (SCe : LkX e.g.MC e.fuCe jC' HCf RepC teC' LTC')
    (O : Oracle w)
    (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, Rep O ℓ X r m → Rep O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hbP : p.bP = g.q.ovA) (hSP : p.SpP = g.SpP) (hbB : p.bB = g.q.binA) (hSB : p.SpB = g.q.st)
    (hpB : p.B = g.q.B) (hbC : p.bC = g.bC) (hSC : p.SpC = g.SpC)
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (haP : ∀ a, ∀ e ∈ LTP' a, e.2 < p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC' c, e.2 < p.SpC)
    (hb : ∀ a b c, (LTP' a).length + (LTB b).length + (LTC' c).length ≤ p.Cl)
    (hX : g.bC + g.SpC ≤ e.XA + 3 * e.NT) (hCw : g.C < 2 ^ w * 2 ^ w)
    (htP : ∀ a ∈ teP', a.2 < g.SpP) (htB : ∀ a ∈ teB, a.2 < g.q.st)
    (htC : ∀ a ∈ teC', a.2 < g.SpC)
    (hcn : teP'.length + g.q.B * teB.length + teC'.length + K330 e < g.C)
    (htbP : ∀ e ∈ tbP, e.2 < g.SpP) (hsP : 3 * (g.q.n - g.q.nK) ≤ g.SpP)
    (htb : ∀ e ∈ tb, e.2 < g.SpC)
    {m₁ m₂ : ℕ} (a : OblivHT.Adversary w g.q.n) (T fuel : ℕ) (hfL : fL fP fB fC ≤ fuel)
    (π : Equiv.Perm (Fin g.q.n)) (hP : OblivHTSpec.GoodC jP sP (HP O) (pIn g β J t π))
    (r : Regs w 990) (cn : ℕ) :
    GBr g β hβ J t (HB := HB) (lay := lay) (stp := stp) (Rep := Rep) (jC := jC) (sC := sC)
      (HC := HC) (QP (P := P) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) p RepP Rep RepC O e g.q.n m₁ m₂
        a T fuel) O π r cn := by
  intro x hx h hl cL sL hBF hGC y hy
  set Ro := RoJ g β hβ π t
  obtain ⟨μP, hμP, hRP⟩ := cuckoo_build_law SP O (pIn g β J t π) (pIn_distinct g β J t π hJ) hP dRes
  obtain ⟨hPnf, -⟩ := cuckoo_nf SP O (pIn g β J t π) (pIn_distinct g β J t π hJ) hP
  have hx' := hx
  rw [show nfLaw dRes (g.MP.run O g.fuP Wb (loadArr (pIn g β J t π))) =
    μP.map (fun x => (x.1, x.2, tbP)) from hμP, PMF.support_map] at hx'
  obtain ⟨xa, hxa, rfl⟩ := hx'
  have hclP : view 0 g.SpP xa.2 = xa.2 :=
    closed_load g.MP O g.fuP Wb (pIn g β J t π) g.SpP hsP (xa.1, xa.2, tbP)
      (mem_nfLaw dRes _ hPnf _ hx) htbP
  obtain ⟨xc, π₁, π₂, hRC, hclC, hy1, hy2⟩ := supp180 O g hg β hβ J hJ t ht Ro xa.2 hstp cL sL h hl
    (fun j i c => (hBF j).2.1 i c) hCG SC hGC htb _ _ y hy
  set ℓ0 : Fin p.B → Fin L → Option (Fin g.q.μ) := fun u =>
    lay (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J Ro (Fin.cast hpB u)))
      (cL (Fin.cast hpB u)) with hℓ0
  have hq := ql_hyb g β hβ J t Ro hg hCG hE xa.2 h hl xc.2 π₁ π₂ hw p hbP hSP hbB hSB hpB hbC hSC
    RepP Rep RepC O _ ℓ0
    (fun u => OblivHTSpec.dropS (OblivHTSpec.placedSet
      (stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J Ro (Fin.cast hpB u)))
        (cL (Fin.cast hpB u)))) (Xb g J Ro (Fin.cast hpB u))) _
    (by rw [hclP]; exact hP0 _ _ _ (hRP xa hxa).1)
    (fun u => by
      have hb' := hBF (Fin.cast hpB u)
      have hcl : view 0 g.q.st (h[u.val]'(by rw [hl, ← hpB]; exact u.2)).2.1 =
          (h[u.val]'(by rw [hl, ← hpB]; exact u.2)).2.1 := hb'.2.2
      rw [hcl]
      exact hB0 _ _ _ _ hb'.1)
    (by rw [hclC]; exact hC0 _ _ _ hRC)
  have hz := zx_hyb g β hβ J t ht Ro hg hCG hE xa.2 h hl xc.2 π₁ π₂ e hX
  have hq' : QL p RepP Rep RepC O ℓ0 y.1 y.2.1 [] := by rw [hy1, hy2]; exact hq _ _
  have hz' : ZX e y.2.1 := by rw [hy2]; exact hz
  exact qp_of (Cm := Cm) (Sm := Sm) O hL e SPl SBl SCl SPe SBe SCe hP0 hB0 hC0 hlay haP haB haC hb
    (by rw [heg]; exact hbP) (by rw [heg]; exact hSP) (by rw [heg]; exact hbB)
    (by rw [heg]; exact hSB) (by rw [heg]; exact hpB) (by rw [heg]; exact hbC)
    (by rw [heg]; exact hSC) (by rw [hbC, hSC]; exact hX) (by rw [heg]; exact hCw)
    (by rw [heg]; exact htP) (by rw [heg]; exact htB) (by rw [heg]; exact htC)
    (by rw [heg]; exact hcn) a T fuel hfL y ℓ0 hq' hz'
end branch
end CombX.QPBranch
end
section
set_option autoImplicit false
namespace CombX.OutM
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.Place CombX.BuildG CombX.ExtG SmallX.EmbedR960 PerfORAM
variable {w : ℕ}
theorem cmOf_pc (o : OG w) (r : Regs w 990) (h : pcv r ≠ 0) : cmOf o r = cmPc o (pcv r) := by
  simp [cmOf, h]
section pcs
variable (hw : 16 ≤ w)
include hw
theorem pcv_setT (r : Regs w 990) (pc q : ℕ) (f k b c : Word w) (hpc : pc < 65536) :
    pcv (setT r pc q f k b c) = pc := by
  have := aS_pcv hw r pc q f k b c 0 hpc
  rwa [aS, pcv_setCnt] at this
theorem pcv_winS (r : Regs w 990) (W : Regs w 960) (pc : ℕ) (hpc : pc < 65536) :
    pcv (winS r W pc) = pc := pcv_setPc hw _ hpc
theorem ctlA_succ (q : RA) (r s : Regs w 990) (h1 : 100 ≤ pcv r) (h2 : pcv r ≤ 106)
    (h : Succ (ctlA q r) s) : 100 ≤ pcv s ∧ pcv s ≤ 110 := by
  unfold ctlA at h
  split_ifs at h <;> simp only [Succ] at h <;> (try split_ifs at h) <;> (try simp only at h) <;>
    (try split_ifs at h) <;>
    first
    | (obtain ⟨_, rfl⟩ := h; rw [pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]; omega)
    | (subst h; rw [pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]; omega)
    | omega
theorem ctlS_succ (q : CombX.Samp.RS) (r s : Regs w 990) (h1 : 110 ≤ pcv r) (h2 : pcv r ≤ 113)
    (h : Succ (CombX.Samp.ctlS q r) s) : 110 ≤ pcv s ∧ pcv s ≤ 120 := by
  unfold CombX.Samp.ctlS at h
  split_ifs at h <;> simp only [Succ] at h <;> (try split_ifs at h) <;> (try simp only at h) <;>
    (try split_ifs at h) <;>
    first
    | (obtain ⟨_, rfl⟩ := h; rw [pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]; omega)
    | (subst h; rw [pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]; omega)
    | (obtain ⟨_, rfl⟩ := h; omega)
    | omega
theorem ctlB_succ (q : CombX.RouteB.RB) (r s : Regs w 990) (h1 : 120 ≤ pcv r) (h2 : pcv r ≤ 131)
    (h : Succ (CombX.RouteB.ctlB q r) s) : 120 ≤ pcv s ∧ pcv s ≤ 140 := by
  unfold CombX.RouteB.ctlB at h
  split_ifs at h <;> simp only [Succ] at h <;> (try split_ifs at h) <;> (try simp only at h) <;>
    (try split_ifs at h) <;>
    first
    | (obtain ⟨_, rfl⟩ := h; rw [pcv_setT hw _ _ _ _ _ _ _ (by omega)]; omega)
    | (subst h; rw [pcv_setT hw _ _ _ _ _ _ _ (by omega)]; omega)
    | omega
theorem ctlRD_succ (q : RDP) (r s : Regs w 990) (h12 : pcv r = 150 ∨ pcv r = 152)
    (h : Succ (ctlRD q r) s) : 150 ≤ pcv s ∧ pcv s ≤ 160 := by
  unfold ctlRD at h
  split_ifs at h <;> simp only [Succ] at h <;> (try split_ifs at h) <;> (try simp only at h) <;>
    (try split_ifs at h) <;>
    first
    | (obtain ⟨_, rfl⟩ := h; rw [pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]; omega)
    | (obtain ⟨_, rfl⟩ := h; rw [pcv_winS hw _ _ _ (by norm_num)]; omega)
    | omega
theorem ctlBL_succ (q : BLP w) (r s : Regs w 990) (hq : q.p0 < 65536 ∧ q.p1 < 65536 ∧ q.pe < 65536)
    (h12 : pcv r = q.p0 ∨ pcv r = q.p2) (h : Succ (ctlBL q r) s) :
    pcv s = q.p0 ∨ pcv s = q.p1 ∨ pcv s = q.pe := by
  unfold ctlBL at h
  split_ifs at h <;> simp only [Succ] at h <;> (try split_ifs at h) <;> (try simp only at h) <;>
    (try split_ifs at h) <;>
    first
    | (obtain ⟨_, rfl⟩ := h; rw [pcv_setT hw _ _ _ _ _ _ _ (by omega)]; omega)
    | (obtain ⟨_, rfl⟩ := h; rw [pcv_winS hw _ _ _ (by omega)]; omega)
    | omega
theorem entO_succ (r : Regs w 990) (W : Regs w 960) (pc : ℕ) (hpc : pc < 65536) (s : Regs w 990)
    (h : Succ (entO r W pc) s) : pcv s = pc := by
  unfold entO at h; simp only [Succ] at h; obtain ⟨_, rfl⟩ := h; exact pcv_winS hw _ _ _ hpc
theorem stuck_succ (r s : Regs w 990) (h : Succ (stuck r) s) : s = r := by
  unfold stuck at h; simp only [Succ] at h; obtain ⟨_, rfl⟩ := h; rfl
theorem fin_succ (r s : Regs w 990) (h : Succ (.sample 1 Nat.one_pos (fun _ => fin r)) s) :
    dn s = true := by
  simp only [Succ] at h; obtain ⟨_, rfl⟩ := h; exact dn_fin hw r
theorem ctlG_succ (g : BG w) (r s : Regs w 990) (h1 : 100 ≤ pcv r) (h2 : pcv r ≤ 240)
    (h : Succ (ctlG g r) s) : dn s = true ∨ (100 ≤ pcv s ∧ pcv s ≤ 240) := by
  unfold ctlG at h
  by_cases c1 : 100 ≤ pcv r ∧ pcv r ≤ 106
  · rw [if_pos c1] at h; have := ctlA_succ hw _ r s c1.1 c1.2 h; right; omega
  rw [if_neg c1] at h
  by_cases c2 : 110 ≤ pcv r ∧ pcv r ≤ 113
  · rw [if_pos c2] at h; have := ctlS_succ hw _ r s c2.1 c2.2 h; right; omega
  rw [if_neg c2] at h
  by_cases c3 : 120 ≤ pcv r ∧ pcv r ≤ 131
  · rw [if_pos c3] at h; have := ctlB_succ hw _ r s c3.1 c3.2 h; right; omega
  rw [if_neg c3] at h
  by_cases c4 : pcv r = 140
  · rw [if_pos c4] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c4] at h
  by_cases c5 : pcv r = 150 ∨ pcv r = 152
  · rw [if_pos c5] at h; have := ctlRD_succ hw _ r s c5 h; right; omega
  rw [if_neg c5] at h
  by_cases c6 : pcv r = 160
  · rw [if_pos c6] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c6] at h
  by_cases c7 : pcv r = 170 ∨ pcv r = 172
  · rw [if_pos c7] at h
    have := ctlBL_succ hw g.qBL r s (by simp only [BG.qBL]; norm_num) c7 h
    simp only [BG.qBL] at this; right; omega
  rw [if_neg c7] at h
  by_cases c8 : pcv r = 180
  · rw [if_pos c8] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c8] at h
  by_cases c9 : pcv r = 190
  · rw [if_pos c9] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c9] at h
  by_cases c10 : pcv r = 200
  · rw [if_pos c10] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c10] at h
  by_cases c11 : pcv r = 220
  · rw [if_pos c11] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c11] at h
  by_cases c12 : pcv r = 230
  · rw [if_pos c12] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c12] at h
  by_cases c13 : pcv r = 240
  · rw [if_pos c13] at h; left; exact fin_succ hw r s h
  rw [if_neg c13] at h
  have := stuck_succ hw r s h; subst this; right; omega
theorem ctlE_succ (e : EG w) (r s : Regs w 990) (h1 : 300 ≤ pcv r) (h2 : pcv r ≤ 370)
    (h : Succ (ctlE e r) s) : dn s = true ∨ (300 ≤ pcv s ∧ pcv s ≤ 370) := by
  unfold ctlE at h
  by_cases c1 : pcv r = 300
  · rw [if_pos c1] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c1] at h
  by_cases c2 : pcv r = 310 ∨ pcv r = 312
  · rw [if_pos c2] at h
    have := ctlBL_succ hw e.qBE r s (by simp only [EG.qBE]; norm_num) c2 h
    simp only [EG.qBE] at this; right; omega
  rw [if_neg c2] at h
  by_cases c3 : pcv r = 320
  · rw [if_pos c3] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c3] at h
  by_cases c4 : pcv r = 330
  · rw [if_pos c4] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c4] at h
  by_cases c5 : pcv r = 340
  · rw [if_pos c5] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c5] at h
  by_cases c6 : pcv r = 350
  · rw [if_pos c6] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c6] at h
  by_cases c7 : pcv r = 360
  · rw [if_pos c7] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c7] at h
  by_cases c8 : pcv r = 370
  · rw [if_pos c8] at h; left; exact fin_succ hw r s h
  rw [if_neg c8] at h
  have := stuck_succ hw r s h; subst this; right; omega
end pcs
section nohalt
theorem ctlA_ne (q : RA) (r : Regs w 990) (h1 : 100 ≤ pcv r) (h2 : pcv r ≤ 106) :
    ctlA q r ≠ .halt := by
  unfold ctlA; dsimp only
  split_ifs <;> first | omega | (intro h; cases h)
theorem ctlB_ne (q : CombX.RouteB.RB) (r : Regs w 990) (h1 : 120 ≤ pcv r) (h2 : pcv r ≤ 131) :
    CombX.RouteB.ctlB q r ≠ .halt := by
  unfold CombX.RouteB.ctlB; dsimp only
  split_ifs <;> first | omega | (intro h; cases h)
theorem ctlS_ne (q : CombX.Samp.RS) (r : Regs w 990) : CombX.Samp.ctlS q r ≠ .halt := by
  unfold CombX.Samp.ctlS
  split_ifs <;> first | omega | (intro h; cases h)
theorem ctlRD_ne (q : RDP) (r : Regs w 990) (h : pcv r = 150 ∨ pcv r = 152) : ctlRD q r ≠ .halt := by
  unfold ctlRD
  split_ifs <;> first | omega | (intro h; cases h)
theorem ctlBL_ne (q : BLP w) (r : Regs w 990) (h : pcv r = q.p0 ∨ pcv r = q.p2) :
    ctlBL q r ≠ .halt := by
  unfold ctlBL
  split_ifs <;> first | omega | (intro h; cases h)
theorem ctlG_ne (g : BG w) (r : Regs w 990) (h1 : 100 ≤ pcv r) (h2 : pcv r ≤ 240) :
    ctlG g r ≠ .halt := by
  unfold ctlG
  by_cases c1 : 100 ≤ pcv r ∧ pcv r ≤ 106
  · rw [if_pos c1]; exact ctlA_ne _ r c1.1 c1.2
  rw [if_neg c1]
  by_cases c2 : 110 ≤ pcv r ∧ pcv r ≤ 113
  · rw [if_pos c2]; exact ctlS_ne _ r
  rw [if_neg c2]
  by_cases c3 : 120 ≤ pcv r ∧ pcv r ≤ 131
  · rw [if_pos c3]; exact ctlB_ne _ r c3.1 c3.2
  rw [if_neg c3]
  by_cases c4 : pcv r = 140
  · rw [if_pos c4]; intro h; cases h
  rw [if_neg c4]
  by_cases c5 : pcv r = 150 ∨ pcv r = 152
  · rw [if_pos c5]; exact ctlRD_ne _ r c5
  rw [if_neg c5]
  by_cases c6 : pcv r = 160
  · rw [if_pos c6]; intro h; cases h
  rw [if_neg c6]
  by_cases c7 : pcv r = 170 ∨ pcv r = 172
  · rw [if_pos c7]; exact ctlBL_ne _ r c7
  rw [if_neg c7]
  split_ifs <;> intro h <;> cases h
theorem ctlE_ne (e : EG w) (r : Regs w 990) : ctlE e r ≠ .halt := by
  unfold ctlE
  by_cases c2 : pcv r = 310 ∨ pcv r = 312
  · by_cases c1 : pcv r = 300
    · rw [if_pos c1]; intro h; cases h
    rw [if_neg c1, if_pos c2]; exact ctlBL_ne _ r c2
  split_ifs <;> intro h <;> cases h
end nohalt
theorem PO_ctlDep (o : OG w) : CtlDep (PO o) := by
  intro r r' h
  have hp : pcv r = pcv r' := by unfold pcv; rw [h pcR (by simp [pcR])]
  have hu : r uR = r' uR := h uR (by simp [uR])
  have hi : r RouteA.iR = r' RouteA.iR := h RouteA.iR (by simp [RouteA.iR])
  simp only [PO, lookP, selG, selE, hp, hu, hi]
theorem dn_pcv (r : Regs w 990) (h : dn r = true) : pcv r = 0 := by
  simp only [dn, decide_eq_true_eq] at h; exact h.1
theorem PO_pc0 (o : OG w) (r : Regs w 990) (h : pcv r = 0) : PO o r = none := by
  simp [PO, lookP, h]
theorem wd_ne' (hw : 16 ≤ w) {a b : ℕ} (ha : a < 65536) (hb : b < 65536) (h : a ≠ b) :
    wd w a ≠ wd w b := wd_ne hw ha hb h
theorem lkOK (o : OG w) (hk : OGOK o) : LkOK o.p (PO o) (ctlO o) where
  hw := hk.hw
  hBw := hk.hBw
  ctlDep := PO_ctlDep o
  pSel := fun r hr h12 => by
    unfold PO; rw [if_pos (by omega), if_neg (fun hh => hh.2 (h12 hh.1))]
  ctl := fun r hr => by
    have hdn : dn r = false := by
      rcases hr with h | h | h | h
      · exact dn_of_pcv r (by omega)
      · exact dn_of_pcv r (by omega)
      · exact dn_of_pcv r (by omega)
      · exact h.2.1
    unfold ctlO; rw [if_neg (by simp [hdn])]
    rcases hr with h | h | h | ⟨h0, -, h1⟩
    · rw [if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_pos (by omega)]
    · rw [if_pos h0, if_pos h1]
  halt := fun r hd => by unfold ctlO; rw [if_pos hd]
  clw := hk.hClw
theorem bCtl (o : OG w) (hk : OGOK o) : BCtl o.e.g (PO o) (ctlO o) (cmOf o) o.Sm where
  hw := hk.hw
  hP := PO_ctlDep o
  sel := fun s h1 h2 => by unfold PO; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]
  ctl := fun s h1 h2 _ => by
    unfold ctlO
    rw [if_neg (by simp [dn_of_pcv s (by omega : pcv s ≠ 0)]), if_neg (by omega),
      if_neg (by omega), if_pos ⟨h1, h2⟩]
  halt := fun s hd => ⟨PO_pc0 o s (dn_pcv s hd), by unfold ctlO; rw [if_pos hd]⟩
  entry := fun s h0 hd hcmd => by
    refine ⟨PO_pc0 o s h0, ?_⟩
    have h1 : s 0 ≠ wd w 1 := by
      rw [hcmd, ← wd_zero']; exact wd_ne' hk.hw (by norm_num) (by norm_num) (by norm_num)
    unfold ctlO; rw [if_neg (by simp [hd]), if_pos h0, if_neg h1, if_pos hcmd]
  hCm := fun s h1 h2 => by
    rw [cmOf_pc o s (by omega)]; unfold cmPc; rw [if_neg (by omega), if_pos (by omega)]; exact hk.hR
  hSm := hk.hTop
theorem eCtl (o : OG w) (hk : OGOK o) : ECtl o.e (PO o) (ctlO o) where
  hw := hk.hw
  hP := PO_ctlDep o
  sel := fun s h1 h2 => by unfold PO; rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
  ctl := fun s h1 h2 _ => by
    unfold ctlO
    rw [if_neg (by simp [dn_of_pcv s (by omega : pcv s ≠ 0)]), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
  halt := fun s hd => ⟨PO_pc0 o s (dn_pcv s hd), by unfold ctlO; rw [if_pos hd]⟩
  entry := fun s h0 hd hcmd => by
    refine ⟨PO_pc0 o s h0, ?_⟩
    have h1 : s 0 ≠ wd w 1 := by
      rw [hcmd]; exact wd_ne' hk.hw (by norm_num) (by norm_num) (by norm_num)
    have h2 : s 0 ≠ Word.zero w := by
      rw [hcmd, ← wd_zero']; exact wd_ne' hk.hw (by norm_num) (by norm_num) (by norm_num)
    unfold ctlO; rw [if_neg (by simp [hd]), if_pos h0, if_neg h1, if_neg h2, if_pos hcmd]
theorem bin_bd {a s j B S : ℕ} (hj : j < B) (h : a + s * B ≤ S) : a + s * j + s ≤ S := by
  have := Nat.mul_le_mul_left s (show j + 1 ≤ B from hj)
  rw [Nat.mul_add, Nat.mul_one] at this; omega
theorem bin_bd' {a s j B S : ℕ} (hj : j < B) (h : a + B * s ≤ S) : a + j * s + s ≤ S := by
  have := Nat.mul_le_mul_right s (show j + 1 ≤ B from hj)
  rw [Nat.add_mul, Nat.one_mul] at this; omega
theorem call_gen (o : OG w) (hk : OGOK o) (r : Regs w 990) (c : CallS w) (k : ℕ)
    (hr : ∀ s, c.ret s = setPc s k) (hp : pcv r ≠ 0) (hk0 : k ≠ 0) (hk1 : k < 65536)
    (hcl : cmPc o k = cmPc o (pcv r)) (hC : c.C ≤ cmPc o (pcv r)) (hS : c.base + c.Sp ≤ o.Sm) :
    dn r = false ∧ c.C ≤ cmOf o r ∧ c.base + c.Sp ≤ o.Sm ∧
    (∀ x : Regs w 960, cmOf o (ext r x) = cmOf o r ∧ dn (ext r x) = false) ∧
    dn (c.ret r) = false ∧ cnt (c.ret r) = cnt r ∧ cmOf o (c.ret r) = cmOf o r := by
  have hw := hk.hw
  have hpk : pcv (setPc r k) = k := pcv_setPc hw r hk1
  refine ⟨dn_of_pcv r hp, by rw [cmOf_pc o r hp]; exact hC, hS, fun x => ?_, ?_, ?_, ?_⟩
  · have hx := pcv_ext r x
    exact ⟨by rw [cmOf_pc o _ (by rw [hx]; exact hp), cmOf_pc o r hp, hx],
      dn_of_pcv _ (by rw [hx]; exact hp)⟩
  · rw [hr]; exact dn_of_pcv _ (by rw [hpk]; exact hk0)
  · rw [hr]; exact CombX.Look.cnt_setPc r k
  · rw [hr, cmOf_pc o _ (by rw [hpk]; exact hk0), cmOf_pc o r hp, hpk, hcl]
theorem call_L (o : OG w) (hk : OGOK o) (r : Regs w 990) (c : CallS w) (k : ℕ)
    (hr : ∀ s, c.ret s = setPc s k) (hp : pcv r ≠ 0 ∧ pcv r < 100) (hk0 : k ≠ 0 ∧ k < 100)
    (hC : c.C ≤ o.Cl) (hS : c.base + c.Sp ≤ o.Sm) :
    dn r = false ∧ c.C ≤ cmOf o r ∧ c.base + c.Sp ≤ o.Sm ∧
    (∀ x : Regs w 960, cmOf o (ext r x) = cmOf o r ∧ dn (ext r x) = false) ∧
    dn (c.ret r) = false ∧ cnt (c.ret r) = cnt r ∧ cmOf o (c.ret r) = cmOf o r :=
  call_gen o hk r c k hr hp.1 hk0.1 (by omega)
    (by unfold cmPc; rw [if_pos hk0.2, if_pos hp.2]) (by unfold cmPc; rw [if_pos hp.2]; exact hC) hS
theorem call_B (o : OG w) (hk : OGOK o) (r : Regs w 990) (c : CallS w) (k : ℕ)
    (hr : ∀ s, c.ret s = setPc s k) (hp : 100 ≤ pcv r ∧ pcv r < 300) (hk0 : 100 ≤ k ∧ k < 300)
    (hC : c.C ≤ o.Cb) (hS : c.base + c.Sp ≤ o.Sm) :
    dn r = false ∧ c.C ≤ cmOf o r ∧ c.base + c.Sp ≤ o.Sm ∧
    (∀ x : Regs w 960, cmOf o (ext r x) = cmOf o r ∧ dn (ext r x) = false) ∧
    dn (c.ret r) = false ∧ cnt (c.ret r) = cnt r ∧ cmOf o (c.ret r) = cmOf o r :=
  call_gen o hk r c k hr (by omega) (by omega) (by omega)
    (by unfold cmPc; rw [if_neg (by omega), if_pos hk0.2, if_neg (by omega), if_pos hp.2])
    (by unfold cmPc; rw [if_neg (by omega), if_pos hp.2]; exact hC) hS
theorem call_E (o : OG w) (hk : OGOK o) (r : Regs w 990) (c : CallS w) (k : ℕ)
    (hr : ∀ s, c.ret s = setPc s k) (hp : 300 ≤ pcv r) (hk0 : 300 ≤ k ∧ k < 65536)
    (hC : c.C ≤ o.Ce) (hS : c.base + c.Sp ≤ o.Sm) :
    dn r = false ∧ c.C ≤ cmOf o r ∧ c.base + c.Sp ≤ o.Sm ∧
    (∀ x : Regs w 960, cmOf o (ext r x) = cmOf o r ∧ dn (ext r x) = false) ∧
    dn (c.ret r) = false ∧ cnt (c.ret r) = cnt r ∧ cmOf o (c.ret r) = cmOf o r :=
  call_gen o hk r c k hr (by omega) (by omega) hk0.2
    (by unfold cmPc; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)])
    (by unfold cmPc; rw [if_neg (by omega), if_neg (by omega)]; exact hC) hS
theorem pcv_s1 (hw : 16 ≤ w) (r : Regs w 990) : pcv (s1 r) = 10 := pcv_setPc hw _ (by norm_num)
theorem pcv_s12 (hw : 16 ≤ w) (r : Regs w 990) (u : ℕ) (cmd : Fin 3 → Word w) :
    pcv (s12 r u cmd) = 12 := pcv_setPc hw _ (by norm_num)
theorem pcv_s14 (hw : 16 ≤ w) (r : Regs w 990) : pcv (s14 r) = 14 := pcv_setPc hw _ (by norm_num)
theorem guardOK (o : OG w) (hk : OGOK o) : GuardOK (PO o) dn (cmOf o) o.Sm (ctlO o) where
  ctlDep := PO_ctlDep o
  dSet := fun s k => dn_setCnt s k
  cmSet := fun s k => by
    have e0 : (setCnt s k) 0 = s 0 := CombX.Look.setCnt_lo s k 0 (by norm_num)
    simp only [cmOf, pcv_setCnt, e0]
  cmBound := fun r => by
    unfold cmOf cmPc; split_ifs <;> first | exact hk.hCl | exact hk.hCb | exact hk.hCe
  haltD := fun r h => by
    by_contra hd
    unfold ctlO at h; rw [if_neg hd] at h
    by_cases h0 : pcv r = 0
    · rw [if_pos h0] at h; unfold lookCtl stuck at h
      split_ifs at h <;> first | cases h | omega
    rw [if_neg h0] at h
    by_cases h1 : pcv r = 11 ∨ pcv r = 13 ∨ pcv r = 15
    · rw [if_pos h1] at h; unfold lookCtl at h
      split_ifs at h <;> first | (cases h; done) | (rcases h1 with h1 | h1 | h1 <;> omega)
    rw [if_neg h1] at h
    by_cases h2 : 100 ≤ pcv r ∧ pcv r ≤ 240
    · rw [if_pos h2] at h; exact ctlG_ne o.e.g r h2.1 h2.2 h
    rw [if_neg h2] at h
    by_cases h3 : 300 ≤ pcv r ∧ pcv r ≤ 370
    · rw [if_pos h3] at h; exact ctlE_ne o.e r h
    rw [if_neg h3] at h; unfold stuck at h; cases h
  doneHalt := fun r hd => ⟨PO_pc0 o r (dn_pcv r hd), by unfold ctlO; rw [if_pos hd]⟩
  ctlCm := fun r _ hd s hs => by
    have hw := hk.hw
    unfold ctlO at hs
    rw [if_neg (by simp [hd])] at hs
    by_cases h0 : pcv r = 0
    · rw [if_pos h0] at hs
      by_cases a1 : r 0 = wd w 1
      · rw [if_pos a1] at hs; unfold lookCtl at hs; rw [if_pos h0] at hs
        simp only [Succ] at hs; obtain ⟨_, rfl⟩ := hs
        right; rw [cmOf_pc o _ (by rw [pcv_s1 hw]; norm_num), pcv_s1 hw]
        simp [cmOf, cmPc, h0, a1]
      rw [if_neg a1] at hs
      by_cases a2 : r 0 = Word.zero w
      · rw [if_pos a2] at hs
        have a2' : r 0 ≠ wd w 2 := by
          rw [a2, ← wd_zero']; exact wd_ne' hw (by norm_num) (by norm_num) (by norm_num)
        simp only [Succ] at hs; obtain ⟨_, rfl⟩ := hs
        right; rw [cmOf_pc o _ (by rw [pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]; norm_num),
          pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]
        simp [cmOf, cmPc, h0, a1, a2']
      rw [if_neg a2] at hs
      by_cases a3 : r 0 = wd w 2
      · rw [if_pos a3] at hs
        simp only [Succ] at hs; obtain ⟨_, rfl⟩ := hs
        right; rw [cmOf_pc o _ (by rw [pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]; norm_num),
          pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]
        unfold cmOf; rw [if_pos h0, if_neg a1, if_pos a3]; simp [cmPc]
      rw [if_neg a3] at hs
      right; rw [stuck_succ hw r s hs]
    rw [if_neg h0] at hs
    by_cases h1 : pcv r = 11 ∨ pcv r = 13 ∨ pcv r = 15
    · rw [if_pos h1] at hs; unfold lookCtl at hs; rw [if_neg h0] at hs
      rcases h1 with h1 | h1 | h1
      · rw [if_pos h1] at hs
        split_ifs at hs <;> simp only [Succ] at hs <;> obtain ⟨_, rfl⟩ := hs <;> right <;>
          rw [cmOf_pc o _ (by rw [pcv_s12 hw]; norm_num), cmOf_pc o r h0, pcv_s12 hw, h1] <;>
          simp [cmPc]
      · rw [if_neg (by omega), if_pos h1] at hs
        simp only [Succ] at hs; obtain ⟨_, rfl⟩ := hs; right
        rw [cmOf_pc o _ (by rw [pcv_s14 hw]; norm_num), cmOf_pc o r h0, pcv_s14 hw, h1]
        simp [cmPc]
      · rw [if_neg (by omega), if_neg (by omega), if_pos h1] at hs
        left; exact fin_succ hw r s hs
    rw [if_neg h1] at hs
    by_cases h2 : 100 ≤ pcv r ∧ pcv r ≤ 240
    · rw [if_pos h2] at hs
      rcases ctlG_succ hw o.e.g r s h2.1 h2.2 hs with h | h
      · left; exact h
      · right; rw [cmOf_pc o _ (by omega), cmOf_pc o r h0]; unfold cmPc
        split_ifs <;> first | rfl | omega
    rw [if_neg h2] at hs
    by_cases h3 : 300 ≤ pcv r ∧ pcv r ≤ 370
    · rw [if_pos h3] at hs
      rcases ctlE_succ hw o.e r s h3.1 h3.2 hs with h | h
      · left; exact h
      · right; rw [cmOf_pc o _ (by omega), cmOf_pc o r h0]; unfold cmPc
        split_ifs <;> first | rfl | omega
    rw [if_neg h3] at hs
    right; rw [stuck_succ hw r s hs]
  call := fun r c h => by
    have hw := hk.hw
    unfold PO at h
    by_cases h1 : pcv r ≤ 15
    · rw [if_pos h1] at h
      by_cases h12 : pcv r = 12 ∧ ¬ (r uR).val < o.p.B
      · rw [if_pos h12] at h; cases h
      rw [if_neg h12] at h
      unfold lookP at h
      split_ifs at h with ha hb hc
      · cases h
        exact call_L o hk r _ 11 (fun _ => rfl) (by omega) (by norm_num) hk.hpC hk.sP
      · cases h
        have hu : (r uR).val < o.p.B := by
          by_contra hh; exact h12 ⟨hb, hh⟩
        exact call_L o hk r _ 13 (fun _ => rfl) (by omega) (by norm_num) hk.hpC (bin_bd' hu hk.sB)
      · cases h
        exact call_L o hk r _ 15 (fun _ => rfl) (by omega) (by norm_num) hk.hpC hk.sC
    rw [if_neg h1] at h
    by_cases h2 : 100 ≤ pcv r ∧ pcv r ≤ 240
    · rw [if_pos h2] at h
      unfold selG at h
      have hB := hk.hgC
      split_ifs at h
      · cases h; exact call_B o hk r _ 150 (fun _ => rfl) (by omega) (by norm_num) hB hk.sT
      · cases h
        exact call_B o hk r _ 152 (fun _ => rfl) (by omega) (by norm_num) hB
          (bin_bd (by assumption) hk.sBins)
      · cases h; exact call_B o hk r _ 170 (fun _ => rfl) (by omega) (by norm_num) hB hk.sT
      · cases h
        exact call_B o hk r _ 172 (fun _ => rfl) (by omega) (by norm_num) hB
          (bin_bd (by assumption) hk.sBins)
      · cases h; exact call_B o hk r _ 190 (fun _ => rfl) (by omega) (by norm_num) hB hk.sI
      · cases h; exact call_B o hk r _ 200 (fun _ => rfl) (by omega) (by norm_num) hB hk.sCC
      · cases h; exact call_B o hk r _ 220 (fun _ => rfl) (by omega) (by norm_num) hB hk.sE
      · cases h; exact call_B o hk r _ 230 (fun _ => rfl) (by omega) (by norm_num) hB hk.sO
      · cases h
        refine call_B o hk r _ 240 (fun _ => rfl) (by omega) (by norm_num) hB ?_
        show 3 * o.e.g.q.n + 3 * o.e.g.m + (3 * o.e.g.m + bsz o.e.g.m) ≤ o.Sm
        have := hk.sO; omega
    rw [if_neg h2] at h
    by_cases h3 : 300 ≤ pcv r ∧ pcv r ≤ 370
    · rw [if_pos h3] at h
      unfold selE at h
      have hE := hk.heC
      split_ifs at h
      · cases h; exact call_E o hk r _ 310 (fun _ => rfl) (by omega) (by norm_num) hE hk.sT
      · cases h
        exact call_E o hk r _ 312 (fun _ => rfl) (by omega) (by norm_num) hE
          (bin_bd (by assumption) hk.sBins)
      · cases h; exact call_E o hk r _ 330 (fun _ => rfl) (by omega) (by norm_num) hE hk.sCC
      · cases h; exact call_E o hk r _ 340 (fun _ => rfl) (by omega) (by norm_num) hE hk.sA
      · cases h; exact call_E o hk r _ 350 (fun _ => rfl) (by omega) (by norm_num) hE hk.sX
      · cases h; exact call_E o hk r _ 360 (fun _ => rfl) (by omega) (by norm_num) hE hk.sX
      · cases h
        refine call_E o hk r _ 370 (fun _ => rfl) (by omega) (by norm_num) hE ?_
        show 0 + o.e.SpO ≤ o.Sm
        have := hk.sOut; omega
    rw [if_neg h3] at h; cases h
end CombX.OutM
end
section
set_option autoImplicit false
namespace CombX.OracleD
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.Place CombX.BuildG CombX.ExtG CombX.OutM CombX.Junk2 CombX.PostQ SmallX.EmbedR960 PerfORAM
variable {w : ℕ}
theorem run_congr_inv (M : Machine w 990) (Inv : Regs w 990 → Prop)
    (S : (Fin 3 → Word w) → Prop)
    (hq : ∀ r x nx, Inv r → M.step r = .query x nx → S x)
    (hs : ∀ r s, Inv r → Succ (M.step r) s → Inv s)
    (O O' : Oracle w) (hO : ∀ x, S x → O x = O' x) :
    ∀ (f : ℕ) (r : Regs w 990) (mem : Mem w), Inv r → M.run O f r mem = M.run O' f r mem := by
  intro f
  induction f with
  | zero => intro r mem _; rfl
  | succ f ih =>
    intro r mem hr
    rcases h : M.step r with ⟨a, nx⟩ | ⟨a, v, nx⟩ | ⟨m, hm, nx⟩ | ⟨x, nx⟩ | _
    · rw [run_succ_read M O f r mem h, run_succ_read M O' f r mem h,
        ih _ _ (hs r _ hr (by rw [h]; exact ⟨mem a, rfl⟩))]
    · rw [run_succ_write M O f r mem h, run_succ_write M O' f r mem h,
        ih _ _ (hs r _ hr (by rw [h]; rfl))]
    · rw [run_succ_sample M O f r mem h, run_succ_sample M O' f r mem h]
      congr 1
      funext i
      exact ih _ _ (hs r _ hr (by rw [h]; exact ⟨i, rfl⟩))
    · rw [run_succ_query M O f r mem h, run_succ_query M O' f r mem h, hO x (hq r x nx hr h)]
      exact ih _ _ (hs r _ hr (by rw [h]; exact ⟨O' x, rfl⟩))
    · rw [run_succ_halt M O f r mem h, run_succ_halt M O' f r mem h]
def InvD (r : Regs w 990) : Prop :=
  dn r = true ∨ (pcv r = 0 ∧ r 0 ≠ Word.zero w) ∨ (pcv r ≠ 0 ∧ ¬ (100 ≤ pcv r ∧ pcv r ≤ 131))
theorem invD_setCnt (r : Regs w 990) (k : ℕ) (h : InvD r) : InvD (setCnt r k) := by
  unfold InvD at h ⊢
  rw [dn_setCnt, pcv_setCnt, CombX.Look.setCnt_lo r k 0 (by decide)]
  exact h
theorem invD_fixS (s : Regs w 990) (k : ℕ) (h : InvD s) : InvD (fixS dn s k) := by
  unfold fixS; split_ifs
  · exact invD_setCnt s 0 h
  · exact invD_setCnt s k h
theorem invD_hi (r : Regs w 990) (h1 : pcv r ≠ 0) (h2 : ¬ (100 ≤ pcv r ∧ pcv r ≤ 131)) : InvD r :=
  Or.inr (Or.inr ⟨h1, h2⟩)
theorem guardOp_succ (D : Regs w 990 → Bool) (Cm : Regs w 990 → ℕ) (Sm : ℕ) (r : Regs w 990)
    (op : Op w 990) (s : Regs w 990) (h : Succ (guardOp D Cm Sm r op) s) :
    s = r ∨ ∃ s' k, Succ op s' ∧ s = fixS D s' k := by
  cases op with
  | read a nx =>
    simp only [guardOp] at h
    split_ifs at h
    · obtain ⟨v, rfl⟩ := h; exact Or.inr ⟨nx v, _, ⟨v, rfl⟩, rfl⟩
    · unfold stuck at h; obtain ⟨_, rfl⟩ := h; exact Or.inl rfl
  | write a v nx =>
    simp only [guardOp] at h
    split_ifs at h
    · exact Or.inr ⟨nx, _, rfl, h⟩
    · unfold stuck at h; obtain ⟨_, rfl⟩ := h; exact Or.inl rfl
  | sample m hm nx =>
    simp only [guardOp] at h
    obtain ⟨i, rfl⟩ := h; exact Or.inr ⟨nx i, _, ⟨i, rfl⟩, rfl⟩
  | query x nx =>
    simp only [guardOp] at h
    obtain ⟨v, rfl⟩ := h; exact Or.inr ⟨nx v, _, ⟨v, rfl⟩, rfl⟩
  | halt => simp only [guardOp, Succ] at h
theorem guardOp_query (D : Regs w 990 → Bool) (Cm : Regs w 990 → ℕ) (Sm : ℕ) (r : Regs w 990)
    (op : Op w 990) (x : Fin 3 → Word w) (nx : Word w → Regs w 990)
    (h : guardOp D Cm Sm r op = .query x nx) : ∃ nx', op = .query x nx' := by
  cases op with
  | read a f => simp only [guardOp] at h; split_ifs at h <;> simp [stuck] at h
  | write a v f => simp only [guardOp] at h; split_ifs at h <;> simp [stuck] at h
  | sample m hm f => simp [guardOp] at h
  | query y f => simp only [guardOp, Op.query.injEq] at h; exact ⟨f, by rw [h.1]⟩
  | halt => simp [guardOp] at h
theorem guardOp_halt (D : Regs w 990 → Bool) (Cm : Regs w 990 → ℕ) (Sm : ℕ) (r : Regs w 990)
    (op : Op w 990) (h : guardOp D Cm Sm r op = .halt) : op = .halt := by
  cases op with
  | read a f => simp only [guardOp] at h; split_ifs at h <;> simp [stuck] at h
  | write a v f => simp only [guardOp] at h; split_ifs at h <;> simp [stuck] at h
  | sample m hm f => simp [guardOp] at h
  | query y f => simp [guardOp] at h
  | halt => rfl
theorem callOp_succ (c : CallS w) (r s : Regs w 990) (h : Succ (callOp c r) s) :
    s = c.ret r ∨ s = r ∨ (∃ (x : Regs w 960) (k : ℕ), s = setCnt (ext r x) k) ∨
      ∃ x : Regs w 960, s = ext r x := by
  unfold callOp at h
  rcases hst : c.M.step (rd h960 r) with ⟨a, nx⟩ | ⟨a, v, nx⟩ | ⟨m, hm, nx⟩ | ⟨x, nx⟩ | _ <;>
    rw [hst] at h <;> simp only at h
  · split_ifs at h
    · obtain ⟨v, rfl⟩ := h; exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · unfold stuck at h; obtain ⟨_, rfl⟩ := h; exact Or.inr (Or.inl rfl)
  · split_ifs at h
    · exact Or.inr (Or.inr (Or.inl ⟨_, _, h⟩))
    · unfold stuck at h; obtain ⟨_, rfl⟩ := h; exact Or.inr (Or.inl rfl)
  · obtain ⟨i, rfl⟩ := h; exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
  · obtain ⟨v, rfl⟩ := h; exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
  · obtain ⟨_, rfl⟩ := h; exact Or.inl rfl
theorem callOp_query (c : CallS w) (r : Regs w 990) (x : Fin 3 → Word w)
    (nx : Word w → Regs w 990) (h : callOp c r = .query x nx) :
    ∃ nx', c.M.step (rd h960 r) = .query x nx' := by
  unfold callOp at h
  rcases hst : c.M.step (rd h960 r) with ⟨a, f⟩ | ⟨a, v, f⟩ | ⟨m, hm, f⟩ | ⟨y, f⟩ | _ <;>
    rw [hst] at h
  · simp only at h; split_ifs at h <;> simp [stuck] at h
  · simp only at h; split_ifs at h <;> simp [stuck] at h
  · cases h
  · cases h; exact ⟨f, rfl⟩
  · cases h
theorem callOp_ne_halt (c : CallS w) (r : Regs w 990) : callOp c r ≠ .halt := by
  unfold callOp
  rcases c.M.step (rd h960 r) with ⟨a, f⟩ | ⟨a, v, f⟩ | ⟨m, hm, f⟩ | ⟨y, f⟩ | _ <;> simp only <;>
    (try split_ifs) <;> simp [stuck]
theorem entO_nq (r : Regs w 990) (W : Regs w 960) (pc : ℕ) (x : Fin 3 → Word w)
    (nx : Word w → Regs w 990) : entO r W pc ≠ .query x nx := by
  unfold entO; intro h; cases h
theorem ctlRD_nq (q : RDP) (r : Regs w 990) (x : Fin 3 → Word w) (nx : Word w → Regs w 990) :
    ctlRD q r ≠ .query x nx := by
  unfold ctlRD; split_ifs <;> (intro h; cases h)
theorem ctlBL_nq (q : BLP w) (r : Regs w 990) (x : Fin 3 → Word w) (nx : Word w → Regs w 990) :
    ctlBL q r ≠ .query x nx := by
  unfold ctlBL; split_ifs <;> (intro h; cases h)
theorem fin_nq (r : Regs w 990) (x : Fin 3 → Word w) (nx : Word w → Regs w 990) :
    (Op.sample 1 Nat.one_pos (fun _ => fin r) : Op w 990) ≠ .query x nx := by
  intro h; cases h
theorem ctlG_nq (g : BG w) (r : Regs w 990) (h1 : 132 ≤ pcv r) (x : Fin 3 → Word w)
    (nx : Word w → Regs w 990) : ctlG g r ≠ .query x nx := by
  intro h
  unfold ctlG at h
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h
  by_cases c4 : pcv r = 140
  · rw [if_pos c4] at h; exact entO_nq _ _ _ _ _ h
  rw [if_neg c4] at h
  by_cases c5 : pcv r = 150 ∨ pcv r = 152
  · rw [if_pos c5] at h; exact ctlRD_nq _ _ _ _ h
  rw [if_neg c5] at h
  by_cases c6 : pcv r = 160
  · rw [if_pos c6] at h; exact entO_nq _ _ _ _ _ h
  rw [if_neg c6] at h
  by_cases c7 : pcv r = 170 ∨ pcv r = 172
  · rw [if_pos c7] at h; exact ctlBL_nq _ _ _ _ h
  rw [if_neg c7] at h
  by_cases c8 : pcv r = 180
  · rw [if_pos c8] at h; exact entO_nq _ _ _ _ _ h
  rw [if_neg c8] at h
  by_cases c9 : pcv r = 190
  · rw [if_pos c9] at h; exact entO_nq _ _ _ _ _ h
  rw [if_neg c9] at h
  by_cases c10 : pcv r = 200
  · rw [if_pos c10] at h; exact entO_nq _ _ _ _ _ h
  rw [if_neg c10] at h
  by_cases c11 : pcv r = 220
  · rw [if_pos c11] at h; exact entO_nq _ _ _ _ _ h
  rw [if_neg c11] at h
  by_cases c12 : pcv r = 230
  · rw [if_pos c12] at h; exact entO_nq _ _ _ _ _ h
  rw [if_neg c12] at h
  by_cases c13 : pcv r = 240
  · rw [if_pos c13] at h; exact fin_nq _ _ _ h
  rw [if_neg c13] at h
  exact fin_nq r x nx (by cases h)
theorem ctlE_nq (e : EG w) (r : Regs w 990) (x : Fin 3 → Word w) (nx : Word w → Regs w 990) :
    ctlE e r ≠ .query x nx := by
  intro h
  unfold ctlE at h
  by_cases c1 : pcv r = 300
  · rw [if_pos c1] at h; exact entO_nq _ _ _ _ _ h
  rw [if_neg c1] at h
  by_cases c2 : pcv r = 310 ∨ pcv r = 312
  · rw [if_pos c2] at h; exact ctlBL_nq _ _ _ _ h
  rw [if_neg c2] at h
  by_cases c3 : pcv r = 320
  · rw [if_pos c3] at h; exact entO_nq _ _ _ _ _ h
  rw [if_neg c3] at h
  by_cases c4 : pcv r = 330
  · rw [if_pos c4] at h; exact entO_nq _ _ _ _ _ h
  rw [if_neg c4] at h
  by_cases c5 : pcv r = 340
  · rw [if_pos c5] at h; exact entO_nq _ _ _ _ _ h
  rw [if_neg c5] at h
  by_cases c6 : pcv r = 350
  · rw [if_pos c6] at h; exact entO_nq _ _ _ _ _ h
  rw [if_neg c6] at h
  by_cases c7 : pcv r = 360
  · rw [if_pos c7] at h; exact entO_nq _ _ _ _ _ h
  rw [if_neg c7] at h
  by_cases c8 : pcv r = 370
  · rw [if_pos c8] at h; exact fin_nq _ _ _ h
  rw [if_neg c8] at h
  cases h
section ctl
variable (hw : 16 ≤ w)
include hw
theorem ctlG_succ_hi (g : BG w) (r s : Regs w 990) (h1 : 132 ≤ pcv r) (h2 : pcv r ≤ 240)
    (h : Succ (ctlG g r) s) : InvD s := by
  have hi : ∀ s : Regs w 990, 132 ≤ pcv s → InvD s := fun s hs => invD_hi s (by omega) (by omega)
  unfold ctlG at h
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h
  by_cases c4 : pcv r = 140
  · rw [if_pos c4] at h; exact hi s (by have := entO_succ hw _ _ _ (by norm_num) s h; omega)
  rw [if_neg c4] at h
  by_cases c5 : pcv r = 150 ∨ pcv r = 152
  · rw [if_pos c5] at h; exact hi s (by have := ctlRD_succ hw _ r s c5 h; omega)
  rw [if_neg c5] at h
  by_cases c6 : pcv r = 160
  · rw [if_pos c6] at h; exact hi s (by have := entO_succ hw _ _ _ (by norm_num) s h; omega)
  rw [if_neg c6] at h
  by_cases c7 : pcv r = 170 ∨ pcv r = 172
  · rw [if_pos c7] at h
    have := ctlBL_succ hw g.qBL r s (by simp only [BG.qBL]; norm_num) c7 h
    simp only [BG.qBL] at this; exact hi s (by omega)
  rw [if_neg c7] at h
  by_cases c8 : pcv r = 180
  · rw [if_pos c8] at h; exact hi s (by have := entO_succ hw _ _ _ (by norm_num) s h; omega)
  rw [if_neg c8] at h
  by_cases c9 : pcv r = 190
  · rw [if_pos c9] at h; exact hi s (by have := entO_succ hw _ _ _ (by norm_num) s h; omega)
  rw [if_neg c9] at h
  by_cases c10 : pcv r = 200
  · rw [if_pos c10] at h; exact hi s (by have := entO_succ hw _ _ _ (by norm_num) s h; omega)
  rw [if_neg c10] at h
  by_cases c11 : pcv r = 220
  · rw [if_pos c11] at h; exact hi s (by have := entO_succ hw _ _ _ (by norm_num) s h; omega)
  rw [if_neg c11] at h
  by_cases c12 : pcv r = 230
  · rw [if_pos c12] at h; exact hi s (by have := entO_succ hw _ _ _ (by norm_num) s h; omega)
  rw [if_neg c12] at h
  by_cases c13 : pcv r = 240
  · rw [if_pos c13] at h; exact Or.inl (fin_succ hw r s h)
  rw [if_neg c13] at h
  have := stuck_succ hw r s h; subst this; exact hi _ h1
theorem ctlO_succ_inv (o : OG w) (r s : Regs w 990) (hr : InvD r) (hd : dn r = false)
    (h : Succ (ctlO o r) s) : InvD s := by
  unfold ctlO at h
  rw [if_neg (by simp [hd])] at h
  by_cases h0 : pcv r = 0
  · rw [if_pos h0] at h
    have hr0 : r 0 ≠ Word.zero w := by
      rcases hr with h' | h' | h'
      · rw [hd] at h'; cases h'
      · exact h'.2
      · exact absurd h0 h'.1
    by_cases a1 : r 0 = wd w 1
    · rw [if_pos a1] at h; unfold lookCtl at h; rw [if_pos h0] at h
      obtain ⟨_, rfl⟩ := h
      exact invD_hi _ (by rw [pcv_s1 hw]; norm_num) (by rw [pcv_s1 hw]; omega)
    rw [if_neg a1, if_neg hr0] at h
    by_cases a3 : r 0 = wd w 2
    · rw [if_pos a3] at h
      obtain ⟨_, rfl⟩ := h
      exact invD_hi _ (by rw [pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]; norm_num)
        (by rw [pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]; omega)
    rw [if_neg a3] at h
    rw [stuck_succ hw r s h]; exact hr
  rw [if_neg h0] at h
  by_cases h1 : pcv r = 11 ∨ pcv r = 13 ∨ pcv r = 15
  · rw [if_pos h1] at h; unfold lookCtl at h; rw [if_neg h0] at h
    rcases h1 with h1 | h1 | h1
    · rw [if_pos h1] at h
      split_ifs at h <;> obtain ⟨_, rfl⟩ := h <;>
        exact invD_hi _ (by rw [pcv_s12 hw]; norm_num) (by rw [pcv_s12 hw]; omega)
    · rw [if_neg (by omega), if_pos h1] at h
      obtain ⟨_, rfl⟩ := h
      exact invD_hi _ (by rw [pcv_s14 hw]; norm_num) (by rw [pcv_s14 hw]; omega)
    · rw [if_neg (by omega), if_neg (by omega), if_pos h1] at h
      exact Or.inl (fin_succ hw r s h)
  rw [if_neg h1] at h
  by_cases h2 : 100 ≤ pcv r ∧ pcv r ≤ 240
  · rw [if_pos h2] at h
    have h132 : 132 ≤ pcv r := by
      rcases hr with h' | h' | h'
      · rw [hd] at h'; cases h'
      · exact absurd h'.1 h0
      · omega
    exact ctlG_succ_hi hw o.e.g r s h132 h2.2 h
  rw [if_neg h2] at h
  by_cases h3 : 300 ≤ pcv r ∧ pcv r ≤ 370
  · rw [if_pos h3] at h
    rcases ctlE_succ hw o.e r s h3.1 h3.2 h with h' | h'
    · exact Or.inl h'
    · exact invD_hi _ (by omega) (by omega)
  rw [if_neg h3] at h
  rw [stuck_succ hw r s h]; exact hr
omit hw in
theorem ctlO_query (o : OG w) (r : Regs w 990) (hr : InvD r) (x : Fin 3 → Word w)
    (nx : Word w → Regs w 990) (h : ctlO o r = .query x nx) : x 1 = wd w o.p.dom := by
  unfold ctlO at h
  by_cases hd : dn r = true
  · rw [if_pos hd] at h; cases h
  rw [if_neg hd] at h
  by_cases h0 : pcv r = 0
  · rw [if_pos h0] at h
    split_ifs at h <;> first | (unfold lookCtl at h; rw [if_pos h0] at h; cases h) | cases h
  rw [if_neg h0] at h
  by_cases h1 : pcv r = 11 ∨ pcv r = 13 ∨ pcv r = 15
  · rw [if_pos h1] at h; unfold lookCtl at h; rw [if_neg h0] at h
    split_ifs at h <;> (cases h) <;> rfl
  rw [if_neg h1] at h
  by_cases h2 : 100 ≤ pcv r ∧ pcv r ≤ 240
  · rw [if_pos h2] at h
    have h132 : 132 ≤ pcv r := by
      rcases hr with h' | h' | h'
      · exact absurd h' hd
      · exact absurd h'.1 h0
      · omega
    exact absurd h (ctlG_nq o.e.g r h132 x nx)
  rw [if_neg h2] at h
  by_cases h3 : 300 ≤ pcv r ∧ pcv r ≤ 370
  · rw [if_pos h3] at h
    exact absurd h (ctlE_nq o.e r x nx)
  rw [if_neg h3] at h
  unfold stuck at h; cases h
end ctl
theorem PO_ret (o : OG w) (r : Regs w 990) (c : CallS w) (h : PO o r = some c) :
    ∃ k : ℕ, (∀ s, c.ret s = setPc s k) ∧ k ≠ 0 ∧ k < 65536 ∧ ¬ (100 ≤ k ∧ k ≤ 131) := by
  unfold PO at h
  by_cases h1 : pcv r ≤ 15
  · rw [if_pos h1] at h
    by_cases h12 : pcv r = 12 ∧ ¬ (r uR).val < o.p.B
    · rw [if_pos h12] at h; cases h
    rw [if_neg h12] at h
    unfold lookP at h
    split_ifs at h <;> cases h <;> exact ⟨_, fun _ => rfl, by norm_num [BG.qBL, EG.qBE], by norm_num [BG.qBL, EG.qBE],
      by norm_num [BG.qBL, EG.qBE]⟩
  rw [if_neg h1] at h
  by_cases h2 : 100 ≤ pcv r ∧ pcv r ≤ 240
  · rw [if_pos h2] at h
    unfold selG at h
    split_ifs at h <;> cases h <;> exact ⟨_, fun _ => rfl, by norm_num [BG.qBL, EG.qBE], by norm_num [BG.qBL, EG.qBE],
      by norm_num [BG.qBL, EG.qBE]⟩
  rw [if_neg h2] at h
  by_cases h3 : 300 ≤ pcv r ∧ pcv r ≤ 370
  · rw [if_pos h3] at h
    unfold selE at h
    split_ifs at h <;> cases h <;> exact ⟨_, fun _ => rfl, by norm_num [BG.qBL, EG.qBE], by norm_num [BG.qBL, EG.qBE],
      by norm_num [BG.qBL, EG.qBE]⟩
  rw [if_neg h3] at h; cases h
theorem PO_pc_ne (o : OG w) (r : Regs w 990) (c : CallS w) (h : PO o r = some c) : pcv r ≠ 0 := by
  intro h0; rw [PO_pc0 o r h0] at h; cases h
theorem lookupCmdX_zero {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
    (q : Option (Word w)) : lookupCmdX S₁ S₂ q 0 = Word.ofNat w 1 := by
  cases q with
  | none => rfl
  | some k => simp only [lookupCmdX]; split_ifs <;> rfl
theorem ofNat_ne_zero (hw : 16 ≤ w) {k : ℕ} (h0 : 0 < k) (hk : k < 65536) :
    Word.ofNat w k ≠ Word.zero w := by
  intro e
  have := congrArg Fin.val e
  simp only [Word.ofNat, Word.zero] at this
  rw [Nat.mod_eq_of_lt (small_lt hw hk)] at this
  omega
section comb
variable (o : OG w) (hk : OGOK o)
include hk
theorem invD_step (r s : Regs w 990) (hr : InvD r)
    (h : Succ ((gM (PO o) dn (cmOf o) o.Sm (ctlO o)).step r) s) : InvD s := by
  have hw := hk.hw
  rcases hP : PO o r with _ | c
  · rw [gstep r hP] at h
    rcases guardOp_succ dn (cmOf o) o.Sm r (ctlO o r) s h with rfl | ⟨s', k, hs', rfl⟩
    · exact hr
    · refine invD_fixS s' k ?_
      by_cases hd : dn r = true
      · unfold ctlO at hs'; rw [if_pos hd] at hs'; exact hs'.elim
      · exact ctlO_succ_inv hw o r s' hr (by simpa using hd) hs'
  · have hst : (gM (PO o) dn (cmOf o) o.Sm (ctlO o)).step r = callOp c r := by
      unfold gM; exact callM_step _ _ r c hP
    rw [hst] at h
    have hp0 := PO_pc_ne o r c hP
    have hrt : ¬ (100 ≤ pcv r ∧ pcv r ≤ 131) := by
      rcases hr with h' | h' | h'
      · exact absurd (dn_pcv r h') hp0
      · exact absurd h'.1 hp0
      · exact h'.2
    rcases callOp_succ c r s h with rfl | rfl | ⟨x, k, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨k, hret, hk0, hk1, hk2⟩ := PO_ret o r c hP
      rw [hret]; exact invD_hi _ (by rw [pcv_setPc hw _ hk1]; exact hk0) (by rw [pcv_setPc hw _ hk1]; exact hk2)
    · exact hr
    · exact invD_hi _ (by rw [pcv_setCnt, pcv_ext]; exact hp0) (by rw [pcv_setCnt, pcv_ext]; exact hrt)
    · exact invD_hi _ (by rw [pcv_ext]; exact hp0) (by rw [pcv_ext]; exact hrt)
theorem qD_step (dD : ℕ) (hdD : wd w o.p.dom ≠ wd w dD)
    (hsub : ∀ r c, PO o r = some c → ∀ ri x nx, c.M.step ri = .query x nx → x 1 ≠ wd w dD)
    (r : Regs w 990) (x : Fin 3 → Word w) (nx : Word w → Regs w 990) (hr : InvD r)
    (h : (gM (PO o) dn (cmOf o) o.Sm (ctlO o)).step r = .query x nx) : x 1 ≠ wd w dD := by
  have hw := hk.hw
  rcases hP : PO o r with _ | c
  · rw [gstep r hP] at h
    obtain ⟨nx', h'⟩ := guardOp_query dn (cmOf o) o.Sm r (ctlO o r) x nx h
    rw [ctlO_query o r hr x nx' h']; exact hdD
  · have hst : (gM (PO o) dn (cmOf o) o.Sm (ctlO o)).step r = callOp c r := by
      unfold gM; exact callM_step _ _ r c hP
    rw [hst] at h
    obtain ⟨nx', h'⟩ := callOp_query c r x nx h
    exact hsub r c hP _ x nx' h'
variable (dD : ℕ) (hdD : wd w o.p.dom ≠ wd w dD)
  (hsub : ∀ r c, PO o r = some c → ∀ ri x nx, c.M.step ri = .query x nx → x 1 ≠ wd w dD)
  (O O' : Oracle w) (hO : ∀ x : Fin 3 → Word w, x 1 ≠ wd w dD → O x = O' x)
include hdD hsub hO
theorem run_congrD (f : ℕ) (r : Regs w 990) (mem : Mem w) (hr : InvD r) :
    (gM (PO o) dn (cmOf o) o.Sm (ctlO o)).run O f r mem =
      (gM (PO o) dn (cmOf o) o.Sm (ctlO o)).run O' f r mem :=
  run_congr_inv _ InvD (fun x => x 1 ≠ wd w dD) (fun r x nx hr h => qD_step o hk dD hdD hsub r x nx hr h)
    (fun r s hr h => invD_step o hk r s hr h) O O' hO f r mem hr
omit hdD hsub hO in
theorem dn_of_halt (r : Regs w 990) (h : (gM (PO o) dn (cmOf o) o.Sm (ctlO o)).step r = .halt) :
    dn r = true := by
  rcases hP : PO o r with _ | c
  · rw [gstep r hP] at h
    exact (guardOK o hk).haltD r (guardOp_halt _ _ _ _ _ h)
  · have hst : (gM (PO o) dn (cmOf o) o.Sm (ctlO o)).step r = callOp c r := by
      unfold gM; exact callM_step _ _ r c hP
    rw [hst] at h; exact absurd h (callOp_ne_halt c r)
omit hdD hsub hO in
theorem invD_setIn (r : Regs w 990) (h : (gM (PO o) dn (cmOf o) o.Sm (ctlO o)).step r = .halt)
    (cmd : Fin 3 → Word w) (hc : cmd 0 ≠ Word.zero w) : InvD (setIn r cmd) := by
  have hp : pcv r = 0 := dn_pcv r (dn_of_halt o hk r h)
  refine Or.inr (Or.inl ⟨?_, ?_⟩)
  · unfold pcv at hp ⊢; simp only [setIn]; rw [dif_neg (by simp [pcR])]; exact hp
  · simp only [setIn]; rw [dif_pos (by norm_num)]; exact hc
omit hk hdD hsub hO in
theorem lookups_halt {n m₁ m₂ : ℕ} (fuel : ℕ) (Ox : Oracle w) (a : OblivHT.Adversary w n)
    (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) :
    ∀ (T : ℕ) (r : Regs w 990) (mem : Mem w) (h : LHist w),
      (gM (PO o) dn (cmOf o) o.Sm (ctlO o)).step r = .halt →
      ∀ r2 mem2 h2, some (r2, mem2, h2) ∈
        (realLookupsX (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel Ox a S₁ S₂ T r mem h).support →
        (gM (PO o) dn (cmOf o) o.Sm (ctlO o)).step r2 = .halt := by
  intro T
  induction T with
  | zero =>
    intro r mem h hr r2 mem2 h2 hx
    simp only [realLookupsX, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq,
      Prod.mk.injEq] at hx
    obtain ⟨h1, -, -⟩ := hx; subst h1; exact hr
  | succ T ih =>
    intro r mem h hr r2 mem2 h2 hx
    simp only [realLookupsX] at hx
    rw [PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    rcases y with _ | ⟨r', mem', tr⟩
    · simp at hx
    · exact ih r' mem' _ (halt_of_mem_support _ _ _ _ _ r' mem' tr hy) r2 mem2 h2 hx
theorem lookups_congrD {n m₁ m₂ : ℕ} (fuel : ℕ) (a : OblivHT.Adversary w n)
    (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) :
    ∀ (T : ℕ) (r : Regs w 990) (mem : Mem w) (h : LHist w),
      (gM (PO o) dn (cmOf o) o.Sm (ctlO o)).step r = .halt →
      realLookupsX (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel O a S₁ S₂ T r mem h =
        realLookupsX (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel O' a S₁ S₂ T r mem h := by
  intro T
  induction T with
  | zero => intro r mem h _; rfl
  | succ T ih =>
    intro r mem h hr
    simp only [realLookupsX]
    rw [run_congrD o hk dD hdD hsub O O' hO fuel _ mem (invD_setIn o hk r hr _ (by
      rw [lookupCmdX_zero]; exact ofNat_ne_zero hk.hw (by norm_num) (by norm_num)))]
    refine CombX.Junk2.bind_congr_supp _ _ _ fun y hy => ?_
    rcases y with _ | ⟨r', mem', tr⟩
    · rfl
    · exact ih r' mem' _ (halt_of_mem_support _ _ _ _ _ r' mem' tr hy)
theorem postB_congrD {n : ℕ} (m₁ m₂ fuel : ℕ) (a : OblivHT.Adversary w n) (T : ℕ)
    (r1 : Regs w 990) (mem1 : Mem w) (tb : Trace)
    (hr : (gM (PO o) dn (cmOf o) o.Sm (ctlO o)).step r1 = .halt) :
    postB m₁ m₂ (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel O a T r1 mem1 tb =
      postB m₁ m₂ (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel O' a T r1 mem1 tb := by
  unfold postB
  dsimp only
  rw [lookups_congrD o hk dD hdD hsub O O' hO fuel a _ _ T r1 mem1 [] hr]
  refine CombX.Junk2.bind_congr_supp _ _ _ fun y hy => ?_
  rcases y with _ | ⟨r2, mem2, h2⟩
  · rfl
  · have h2h := lookups_halt o fuel O' a _ _ T r1 mem1 [] hr r2 mem2 h2 hy
    simp only
    rw [run_congrD o hk dD hdD hsub O O' hO fuel _ mem2 (invD_setIn o hk r2 h2h _
      (ofNat_ne_zero hk.hw (by norm_num) (by norm_num)))]
theorem gpost_congrD {n m₁ m₂ : ℕ} (fuel : ℕ) (a : OblivHT.Adversary w n) (T : ℕ) (tpre : Trace)
    (y : Regs w 990 × Mem w × Trace)
    (hy : (gM (PO o) dn (cmOf o) o.Sm (ctlO o)).step y.1 = .halt) :
    Gpost (m₁ := m₁) (m₂ := m₂) (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel O a T tpre (some y) =
      Gpost (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel O' a T tpre (some y) :=
  postB_congrD o hk dD hdD hsub O O' hO m₁ m₂ fuel a T y.1 y.2.1 _ hy
end comb
end CombX.OracleD
end
section
set_option autoImplicit false
namespace CombX.CoarseGe
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.CallGe CombX.LoopGe CombX.BuildGe CombX.LatGe CombX.PreGe CombX.LatGe2 SmallX.EmbedR960 OblivRAMLib.Machine CombX.Wrap CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Real140 CombX.Real140Ge CombX.Real140Q CombX.Close140 CombX.JunkGe CombX.JunkB
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
variable {w : ℕ}
theorem map_tag_apply {X Y : Type*} (p : PMF (Option X)) (f : X → Y) (hf : Function.Injective f)
    (x : X) : (p.map (Option.map f)) (some (f x)) = p (some x) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (some x) (fun o ho => by
    rcases o with _ | x'
    · simp
    · have : f x ≠ f x' := fun e => ho (by rw [hf e])
      simp [this])]
  simp
theorem tsum_map_inj {X Y : Type*} (p : PMF (Option X)) (f : X → Y) (hf : Function.Injective f)
    (H : Y → ℝ≥0∞) :
    ∑' y, (p.map (Option.map f)) (some y) * H y = ∑' x, p (some x) * H (f x) := by
  classical
  refine (hf.tsum_eq (f := fun y => (p.map (Option.map f)) (some y) * H y) ?_).symm.trans ?_
  · intro y hy
    by_contra hr
    apply hy
    have : (p.map (Option.map f)) (some y) = 0 := by
      rw [PMF.map_apply]
      refine ENNReal.tsum_eq_zero.mpr fun o => ?_
      rcases o with _ | x'
      · simp
      · have : y ≠ f x' := fun e => hr ⟨x', e.symm⟩
        simp [this]
    simp [this]
  · exact tsum_congr fun x => by simp only [map_tag_apply p f hf x]
noncomputable def SGT {C X γ : Type*} (N : C → X → Prop) (G : C → Option X → PMF γ)
    (p : PMF (Option (C × X))) (z : γ) : ℝ≥0∞ := by
  classical
  exact ∑' x, p (some x) * (if N x.1 x.2 then G x.1 (some x.2) z else 0)
theorem SGT_mono {C X γ : Type*} (N : C → X → Prop) (G : C → Option X → PMF γ)
    {p q : PMF (Option (C × X))} (h : LeS p q) (z : γ) : SGT N G p z ≤ SGT N G q z := by
  classical
  exact ENNReal.tsum_le_tsum fun x => by gcongr; exact h x
theorem SGT_bind {α C X γ : Type*} (N : C → X → Prop) (G : C → Option X → PMF γ) (μ : PMF α)
    (f : α → PMF (Option (C × X))) (z : γ) :
    SGT N G (μ.bind f) z = ∑' a, μ a * SGT N G (f a) z := by
  classical
  unfold SGT
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
open Classical in
theorem SGT_tag {C X γ : Type*} (N : C → X → Prop) (G : C → Option X → PMF γ) (c : C)
    (p : PMF (Option X)) (z : γ) :
    SGT N G (p.map (Option.map fun x => (c, x))) z = SG (N c) (G c) p z := by
  unfold SGT SG
  exact tsum_map_inj p (fun x => (c, x)) (fun a b e => (Prod.mk.inj e).2)
    (fun y => if N y.1 y.2 then G y.1 (some y.2) z else 0)
section lat
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ) (ht : t.length = g.q.B) (hK : ∀ x ∈ t, x < 2 ^ w)
section tails
variable {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (hc : BCtl g P ctl0 Cm Sm)
include hc hg ht hK in
theorem latent150_geC (hμ : g.q.μ < 2 ^ w) (hw : 1 ≤ w)
    (hG : ∀ j < g.q.B, Lf t j ≤ CombX.RouteA.cntL β g.q.n j ∧ Lf t j ≤ g.q.μ)
    (hs : t.sum = g.q.nK) (Oc : (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → Oracle w)
    (r : Regs w 990) (cn : ℕ) (hb : cn + KRD g < g.C)
    (hZ : ∀ π, Zr g (Zm g (mTJ g β J π t))) :
    LeS ((PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))).bind (fun π =>
        (L160L g β hβ J t (Oc (cvec g β hβ t π)) π (rB g r) (cn + KRD g)).map
          (Option.map fun y => (cvec g β hβ t π, addT (tRD g) y))))
      ((PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))).bind (fun π =>
        ((gM P dn Cm Sm ctl0).run (Oc (cvec g β hβ t π)) (F150 g) (sA r 150 cn)
          (Zm g (mTJ g β J π t))).map (Option.map fun y => (cvec g β hβ t π, y)))) := by
  have hC := hg.hC
  have e1 : ∀ π, LeS ((piF g.qRD.B fun _ => PMF.uniformOfFintype (Circuit.Tape (ccRD w g.qRD.μ))).bind
      fun u => (((gM P dn Cm Sm ctl0).run (Oc (cvec g β hβ t π)) (F160 g) (sA (rB g r) 160 (cn + KRD g))
        (memRD g.qRD (Zm g (mTJ g β J π t)) (ofT g.qRD u))).map (Option.map (addT (tRD g)))).map
          (Option.map fun y => (cvec g β hβ t π, y)))
      (((gM P dn Cm Sm ctl0).run (Oc (cvec g β hβ t π)) (F150 g) (sA r 150 cn)
        (Zm g (mTJ g β J π t))).map (Option.map fun y => (cvec g β hβ t π, y))) := by
    intro π
    have := t150_ge (Oc (cvec g β hβ t π)) g hc hg r cn (Zm g (mTJ g β J π t)) hb
      (fun p => (gM P dn Cm Sm ctl0).run (Oc (cvec g β hβ t π)) (F160 g)
        (sA (baseRD g.qRD r p) 160 (cn + KRD g))
        (memRD g.qRD (Zm g (mTJ g β J π t)) p)) (fun p _ => leS_refl _)
    have eq : ((lawRD g).bind fun p =>
        ((gM P dn Cm Sm ctl0).run (Oc (cvec g β hβ t π)) (F160 g)
          (sA (baseRD g.qRD r p.1) 160 (cn + KRD g))
          (memRD g.qRD (Zm g (mTJ g β J π t)) p.1)).map (Option.map (addT p.2))) =
        (piF g.qRD.B fun _ => PMF.uniformOfFintype (Circuit.Tape (ccRD w g.qRD.μ))).bind
        fun u => ((gM P dn Cm Sm ctl0).run (Oc (cvec g β hβ t π)) (F160 g)
          (sA (rB g r) 160 (cn + KRD g))
          (memRD g.qRD (Zm g (mTJ g β J π t)) (ofT g.qRD u))).map (Option.map (addT (tRD g))) := by
      rw [lawRD_eq, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun u => ?_)
      simp only [Function.comp_apply, baseRD_ofT]
    rw [eq] at this
    have h2 := leS_map _ _ this (fun y => (cvec g β hβ t π, y))
    rw [PMF.map_bind] at h2
    exact h2
  refine leS_trans ?_ (leS_bind _ _ _ e1)
  unfold cvec
  rw [fict_real g hg β hβ J t ht hK hμ hw hG (fun c mem =>
    (((gM P dn Cm Sm ctl0).run (Oc c) (F160 g) (sA (rB g r) 160 (cn + KRD g)) mem).map
      (Option.map (addT (tRD g)))).map (Option.map fun y => (c, y)))]
  refine leS_bind _ _ _ fun π => ?_
  have h3 := lam160_latent_ge g hg β hβ J t ht hK hc hw hG hs (Oc (fun i => coarse (RoJ g β hβ π t i)))
    π (rB g r) (cn + KRD g) (by omega) (hZ _)
  have h4 := leS_map _ _ (leS_map _ _ h3 (addT (tRD g))) (fun y => ((fun i => coarse (RoJ g β hβ π t i)), y))
  simp only [PMF.map_comp, PMF.map_bind] at h4 ⊢
  have eo : (Option.map fun (y : R3 w) => ((fun i => coarse (RoJ g β hβ π t i)), y)) ∘
      Option.map (addT (tRD g)) =
      Option.map fun (y : R3 w) => ((fun i => coarse (RoJ g β hβ π t i)), addT (tRD g) y) :=
    Option.map_comp_map _ _
  rw [eo] at h4 ⊢
  exact h4
end tails
section realC
variable {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (hc : BCtl g P ctl0 Cm Sm)
include hg in
theorem PT_LL140 (O : Oracle w) (r : Regs w 990) (cn : ℕ) (π : Equiv.Perm (Fin g.q.n)) (y : R3 w)
    (hy : some y ∈ (LL140 g β hβ J t O r cn π).support) : PT (3 * g.q.n) y.2.2 := by
  refine PT_Lat140 O g hg β hβ J t r cn y ?_
  rw [lat140_eq, PMF.mem_support_bind_iff]
  exact ⟨π, by simp, hy⟩
open Classical in
include hc hg ht hK in
theorem real140_geQC {γ : Type} (Oc : (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → Oracle w)
    (Q : (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → R3 w → Prop)
    (G : (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → Option (R3 w) → PMF γ)
    (hG : ∀ c, InsensQ g (Q c) (G c)) (hμ : g.q.μ < 2 ^ w) (hw : 1 ≤ w)
    (hL : ∀ j < g.q.B, Lf t j ≤ CombX.RouteA.cntL β g.q.n j ∧ Lf t j ≤ g.q.μ)
    (hs : t.sum = g.q.nK) (r : Regs w 990) (cn : ℕ)
    (hz0 : ∀ π : Equiv.Perm (Fin g.q.n), ∀ a, 3 * g.q.n ≤ a → a < 3 * g.q.n + (cTC w g.q.n).cost →
      Zm g (mRt g.q β (loadArr (J ∘ ⇑π)) t) (g.q.ovA + a) = Word.zero w)
    (hb : cn + 2 * (ccTC w g.q.n).cost + KRD g < g.C)
    (hZ : ∀ π, Zr g (Zm g (mTJ g β J π t))) (z : γ) :
    ∑' π, (PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))) π *
      ∑' y, (LL140 g β hβ J t (Oc (cvec g β hβ t π)) r cn π) (some y) *
        (if Q (cvec g β hβ t π) y then G (cvec g β hβ t π) (some y) z else 0) ≤
      ((PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))).bind (fun π =>
        ((gM P dn Cm Sm ctl0).run (Oc (cvec g β hβ t π)) (F140 g) (sA r 140 cn)
          (mRt g.q β (loadArr (J ∘ ⇑π)) t)).bind (G (cvec g β hβ t π)))) z := by
  set u := PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))
  set cv := cvec g β hβ t
  set N : (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → R3 w → Prop := fun c x => N3 g x ∧ Q c x
  have hL150 := latent150_geC g hg β hβ J t ht hK hc hμ hw hL hs Oc (r140 g r)
    (cn + 2 * (ccTC w g.q.n).cost) hb hZ
  set tc := relT g.q.ovA (circTrace (ccTC w g.q.n))
  have eL : ∀ π, ((L160L g β hβ J t (Oc (cv π)) π (rB g (r140 g r))
      (cn + 2 * (ccTC w g.q.n).cost + KRD g)).map
        (Option.map fun y => (cv π, addT (tRD g) y))).map
        (Option.map fun x => (x.1, addT tc x.2)) =
      (LL140 g β hβ J t (Oc (cv π)) r cn π).map (Option.map fun y => (cv π, y)) := by
    intro π
    unfold LL140
    simp only [PMF.map_comp]
    congr 1
    funext o; cases o <;> rfl
  calc ∑' π, u π * ∑' y, (LL140 g β hβ J t (Oc (cv π)) r cn π) (some y) *
        (if Q (cv π) y then G (cv π) (some y) z else 0)
      = ∑' π, u π * SG (N (cv π)) (G (cv π)) (LL140 g β hβ J t (Oc (cv π)) r cn π) z := by
        refine tsum_congr fun π => congrArg _ ?_
        unfold SG
        refine tsum_congr fun y => ?_
        by_cases hy : some y ∈ (LL140 g β hβ J t (Oc (cv π)) r cn π).support
        · have hN := noRd_of_PT _ _ (PT_LL140 g hg β hβ J t (Oc (cv π)) r cn π y hy)
          by_cases hq : Q (cv π) y
          · rw [if_pos hq, if_pos ⟨hN, hq⟩]
          · rw [if_neg hq, if_neg (fun h => hq h.2)]
        · rw [PMF.mem_support_iff, not_not] at hy; rw [hy, zero_mul, zero_mul]
    _ = SGT N G (u.bind fun π => ((L160L g β hβ J t (Oc (cv π)) π (rB g (r140 g r))
          (cn + 2 * (ccTC w g.q.n).cost + KRD g)).map
          (Option.map fun y => (cv π, addT (tRD g) y))).map
          (Option.map fun x => (x.1, addT tc x.2))) z := by
        rw [SGT_bind]
        refine tsum_congr fun π => congrArg _ ?_
        rw [eL, SGT_tag]
    _ ≤ SGT N G ((u.bind fun π => ((gM P dn Cm Sm ctl0).run (Oc (cv π)) (F150 g)
          (sA (r140 g r) 150 (cn + 2 * (ccTC w g.q.n).cost)) (Zm g (mTJ g β J π t))).map
          (Option.map fun y => (cv π, y))).map (Option.map fun x => (x.1, addT tc x.2))) z := by
        refine SGT_mono N G ?_ z
        have h := leS_map _ _ hL150 (fun x => (x.1, addT tc x.2))
        simp only [PMF.map_bind] at h
        rw [PMF.map_bind]
        exact h
    _ = SGT N G (u.bind fun π => (((gM P dn Cm Sm ctl0).run (Oc (cv π)) (F150 g)
          (sA (r140 g r) 150 (cn + 2 * (ccTC w g.q.n).cost)) (Zm g (mTJ g β J π t))).map
          (Option.map (addT tc))).map (Option.map fun y => (cv π, y))) z := by
        rw [PMF.map_bind]
        congr 1
        refine congrArg _ (funext fun π => ?_)
        simp only [PMF.map_comp]
        congr 1
        funext o; cases o <;> rfl
    _ ≤ SGT N G (u.bind fun π => ((gM P dn Cm Sm ctl0).run (Oc (cv π)) (F140 g) (sA r 140 cn)
          (Zm g (mRt g.q β (loadArr (J ∘ ⇑π)) t))).map (Option.map fun y => (cv π, y))) z := by
        refine SGT_mono N G (leS_bind _ _ _ fun π => ?_) z
        refine leS_map _ _ ?_ _
        refine t140_ge (Oc (cv π)) g hc hg r cn _ (hz0 π) (by omega) _ ?_
        rw [mT_Zm g hg]
        exact leS_refl _
    _ = ∑' π, u π * SG (N (cv π)) (G (cv π)) ((gM P dn Cm Sm ctl0).run (Oc (cv π)) (F140 g)
          (sA r 140 cn) (Zm g (mRt g.q β (loadArr (J ∘ ⇑π)) t))) z := by
        rw [SGT_bind]
        refine tsum_congr fun π => congrArg _ ?_
        rw [SGT_tag]
    _ ≤ ∑' π, u π * ((gM P dn Cm Sm ctl0).run (Oc (cv π)) (F140 g) (sA r 140 cn)
          (mRt g.q β (loadArr (J ∘ ⇑π)) t)).bind (G (cv π)) z := by
        refine ENNReal.tsum_le_tsum fun π => mul_le_mul_of_nonneg_left ?_ zero_le
        exact sg140Q (Oc (cv π)) g (Q (cv π)) (G (cv π)) (hG _) _ _ _ z
    _ = _ := (PMF.bind_apply _ _ _).symm
end realC
end lat
end CombX.CoarseGe
end
section
set_option autoImplicit false
namespace CombX.Close140C
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.CallGe CombX.LoopGe CombX.BuildGe CombX.LatGe CombX.PreGe CombX.LatGe2 CombX.JunkGe CombX.JunkB CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.Real140Q CombX.CoarseGe CombX.HybPost CombX.Close140Q CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.LkB CombX.QPBranch SmallX.EmbedR960 CombX.Wrap
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
variable {w : ℕ}
section sand
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
open Classical in
theorem R140C_le_LL {γ : Type} (Good : Equiv.Perm (Fin g.q.n) → Prop)
    (Oπ : Equiv.Perm (Fin g.q.n) → Oracle w) (Q : Equiv.Perm (Fin g.q.n) → R3 w → Prop)
    (G : Equiv.Perm (Fin g.q.n) → Option (R3 w) → PMF γ) (r : Regs w 990) (cn : ℕ)
    (hgood : ∀ π, Good π → L160L g β hβ J t (Oπ π) π (rB g (r140 g r))
      (cn + 2 * (ccTC w g.q.n).cost + KRD g) =
      L160G g β hβ J t (Oπ π) π (rB g (r140 g r)) (cn + 2 * (ccTC w g.q.n).cost + KRD g))
    (z : γ) :
    R140C g β hβ J t Good Oπ Q G r cn z ≤
      ∑' π, (PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))) π *
        ∑' y, (LL140 g β hβ J t (Oπ π) r cn π) (some y) *
          (if Q π y then G π (some y) z else 0) := by
  classical
  unfold R140C
  refine ENNReal.tsum_le_tsum fun π => mul_le_mul_of_nonneg_left ?_ zero_le
  refine ENNReal.tsum_le_tsum fun y => mul_le_mul_of_nonneg_right ?_ zero_le
  split_ifs with h
  · unfold LG140 LL140; rw [hgood π h]
  · exact zero_le
open Classical in
theorem R140C_mass {γ : Type} (Good : Equiv.Perm (Fin g.q.n) → Prop)
    (Oπ : Equiv.Perm (Fin g.q.n) → Oracle w) (Q : Equiv.Perm (Fin g.q.n) → R3 w → Prop)
    (G : Equiv.Perm (Fin g.q.n) → Option (R3 w) → PMF γ) (r : Regs w 990) (cn : ℕ) :
    ∑' z, R140C g β hβ J t Good Oπ Q G r cn z =
      ∑' π, (PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))) π *
        ∑' y, (if Good π then (if Q π y then LG140 g β hβ J t (Oπ π) r cn π (some y) else 0)
          else 0) := by
  unfold R140C
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun π => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  have e : ∀ z, ∑' y, (if Good π then LG140 g β hβ J t (Oπ π) r cn π (some y) else 0) *
      (if Q π y then G π (some y) z else 0) =
      ∑' y, (if Good π then (if Q π y then LG140 g β hβ J t (Oπ π) r cn π (some y) else 0)
        else 0) * G π (some y) z := fun z =>
    tsum_congr fun y => by split_ifs <;> simp
  simp only [e]
  exact mass_cont _ (fun y => G π (some y))
end sand
section real
variable {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (g : BG w) (hc : BCtl g P ctl0 Cm Sm)
  (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ) (ht : t.length = g.q.B) (hK : ∀ x ∈ t, x < 2 ^ w)
include hc hg ht hK in
theorem R140C_le_real {γ : Type} (Good : Equiv.Perm (Fin g.q.n) → Prop)
    (Oc : (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → Oracle w)
    (Q : (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → R3 w → Prop)
    (G : (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → Option (R3 w) → PMF γ)
    (hG : ∀ c, InsensQ g (Q c) (G c)) (hμ : g.q.μ < 2 ^ w) (hw : 1 ≤ w)
    (hL : ∀ j < g.q.B, Lf t j ≤ CombX.RouteA.cntL β g.q.n j ∧ Lf t j ≤ g.q.μ)
    (hs : t.sum = g.q.nK) (r : Regs w 990) (cn : ℕ)
    (hz0 : ∀ π : Equiv.Perm (Fin g.q.n), ∀ a, 3 * g.q.n ≤ a → a < 3 * g.q.n + (cTC w g.q.n).cost →
      Zm g (mRt g.q β (loadArr (J ∘ ⇑π)) t) (g.q.ovA + a) = Word.zero w)
    (hb : cn + 2 * (ccTC w g.q.n).cost + KRD g < g.C)
    (hZ : ∀ π, Zr g (Zm g (mTJ g β J π t)))
    (hgood : ∀ π, Good π → L160L g β hβ J t (Oc (cvec g β hβ t π)) π (rB g (r140 g r))
      (cn + 2 * (ccTC w g.q.n).cost + KRD g) =
      L160G g β hβ J t (Oc (cvec g β hβ t π)) π (rB g (r140 g r))
        (cn + 2 * (ccTC w g.q.n).cost + KRD g))
    (z : γ) :
    R140C g β hβ J t Good (fun π => Oc (cvec g β hβ t π)) (fun π => Q (cvec g β hβ t π))
        (fun π => G (cvec g β hβ t π)) r cn z ≤
      ((PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))).bind (fun π =>
        ((gM P dn Cm Sm ctl0).run (Oc (cvec g β hβ t π)) (F140 g) (sA r 140 cn)
          (mRt g.q β (loadArr (J ∘ ⇑π)) t)).bind (G (cvec g β hβ t π)))) z :=
  le_trans (R140C_le_LL g β hβ J t Good _ _ _ r cn hgood z)
    (real140_geQC g hg β hβ J t ht hK hc Oc Q G hG hμ hw hL hs r cn hz0 hb hZ z)
end real
section bad
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (hJ : DistinctKeys J) (t : List ℕ) (ht : t.length = g.q.B)
  {jP mP sP : ℕ} {RepP : Oracle w → (Fin (g.q.n - g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec g.MP HP g.fuP jP mP sP RepP StP tbP teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec g.MB HB g.fuBn jB m s L Λ act lay stp ν Z κE θ' Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo g m cOff)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec g.MC HC g.fuC jC mC sC RepC StC tb teC LTC)
open Classical in
include hg hJ ht SP S hstp hCG SC in
theorem deficit140C_avg {γ : Type} (Q : Oracle w → Equiv.Perm (Fin g.q.n) → R3 w → Prop)
    (hQ : ∀ O π tr y, Q O π (addT tr y) ↔ Q O π y)
    (G : Oracle w → Equiv.Perm (Fin g.q.n) → Option (R3 w) → PMF γ)
    (Φ : Oracle w → Equiv.Perm (Fin g.q.n) → Oracle w) (r : Oracle w → Regs w 990)
    (cn : Oracle w → ℕ)
    (hQg : ∀ O π, Good140 (HP := HP) (HB := HB) g β hβ J t (jP := jP) (sP := sP) (jB := jB) (s := s)
        (Φ O π) π →
      GBr g β hβ J t (HB := HB) (lay := lay) (stp := stp) (Rep := Rep) (jC := jC) (sC := sC)
        (HC := HC) (Q O π) (Φ O π) π (rB g (r140 g (r O))) (cn O + 2 * (ccTC w g.q.n).cost + KRD g))
    (TB : ℕ) (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < g.q.st) ∧ tr.length ≤ TB)
    (htb : ∀ e ∈ tb, e.2 < g.SpC)
    (hb : ∀ O, cn O + 2 * (ccTC w g.q.n).cost + KRD g + tbP.length + g.q.B * TB + 2 * (2 * g.NI) +
      tb.length + K200 g < g.C)
    (hC : g.C < 2 ^ w * 2 ^ w) (εP εB εC : ℝ) (hεP : 0 ≤ εP) (hεB : 0 ≤ εB)
    (hPb : ∀ π, uprob (fun O => ¬ OblivHTSpec.GoodC jP sP (HP (Φ O π)) (pIn g β J t π)) ≤ εP)
    (hBb : ∀ π, uprob (fun O => ∃ j : Fin g.q.B,
      ¬ OblivHTSpec.GoodC jB s (HB (Φ O π)) (Xb g J (RoJ g β hβ π t) j)) ≤ εB)
    (hCb : ∀ π (l : Fin g.q.B → Λ) (σ : Fin g.q.B → Equiv.Perm (Fin m)),
      uprob (fun O => ¬ OblivHTSpec.GoodC jC sC (HC (Φ O π)) (combI (fun j =>
        stS g J (RoJ g β hβ π t) (stp := stp) (HB (Φ O π)) (l j) (σ j) j))) ≤ εC) :
    ∑' O, (PMF.uniformOfFintype (Oracle w)) O *
      (1 - ∑' z, R140C g β hβ J t (fun π => Good140 (HP := HP) (HB := HB) g β hβ J t (jP := jP)
        (sP := sP) (jB := jB) (s := s) (Φ O π) π) (Φ O) (Q O) (G O) (r O) (cn O) z) ≤
      ENNReal.ofReal (εP + εB + εC) := by
  set u := PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))
  set uO := PMF.uniformOfFintype (Oracle w)
  set Gd : Oracle w → Equiv.Perm (Fin g.q.n) → Prop := fun O π =>
    Good140 (HP := HP) (HB := HB) g β hβ J t (jP := jP) (sP := sP) (jB := jB) (s := s) (Φ O π) π
    with hGdef
  set EC : Oracle w → Equiv.Perm (Fin g.q.n) → ℝ≥0∞ := fun O π =>
    (lpU (Λ × Equiv.Perm (Fin m)) g.q.B).toOuterMeasure
      {c | BadC (HB := HB) (HC := HC) g β hβ J t (stp := stp) (jC := jC) (sC := sC) (Φ O π) π c}
    with hECdef
  have step1 : ∀ O, 1 - ∑' z, R140C g β hβ J t (Gd O) (Φ O) (Q O) (G O) (r O) (cn O) z ≤
      ∑' π, u π * ((if Gd O π then 0 else 1) + EC O π) := by
    intro O
    rw [R140C_mass]
    have hX : ∀ π, ∑' y, (if Gd O π then (if Q O π y then LG140 g β hβ J t (Φ O π) (r O) (cn O) π
        (some y) else 0) else 0) =
        if Gd O π then 1 - (L160G g β hβ J t (Φ O π) π (rB g (r140 g (r O)))
          (cn O + 2 * (ccTC w g.q.n).cost + KRD g)).toOuterMeasure (Nq (Q O π)) else 0 := by
      intro π
      split_ifs with h
      · rw [some_mass_Q]
        unfold LG140
        rw [PMF.toOuterMeasure_map_apply, Nq_pre (Q O π) _ (hQ O π _), PMF.toOuterMeasure_map_apply,
          Nq_pre (Q O π) _ (hQ O π _)]
      · simp
    simp only [hX]
    refine le_trans (deficit_le _ _ ?_)
      (ENNReal.tsum_le_tsum fun π => mul_le_mul_of_nonneg_left ?_ zero_le)
    · intro π
      split_ifs
      · exact tsub_le_self
      · exact zero_le
    · have hg2 := good_badQ_le g hg β hβ J hJ t ht SP S hstp hCG SC (Q O π) (hQ O π) (Φ O π) π _ _
        (hQg O π) TB hν htb (by have := hb O; omega) hC
      split_ifs at hg2 ⊢ with h
      · rw [zero_add]
        exact le_trans (ENNReal.sub_sub_cancel ENNReal.one_ne_top (om_le_one _ _)).le hg2
      · simp
  have step2 : ∑' O, uO O * ∑' π, u π * ((if Gd O π then 0 else 1) + EC O π) =
      ∑' π, u π * (uO.toOuterMeasure {O | ¬ Gd O π} + ∑' O, uO O * EC O π) := by
    simp only [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun π => ?_
    rw [← sum_ind uO (fun O => Gd O π), ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun O => ?_
    ring
  have hP' : ∀ π, uO.toOuterMeasure {O | ¬ Gd O π} ≤ ENNReal.ofReal εP + ENNReal.ofReal εB := by
    intro π
    have hsub : {O | ¬ Gd O π} ⊆
        {O | ¬ OblivHTSpec.GoodC jP sP (HP (Φ O π)) (pIn g β J t π)} ∪
        {O | ∃ j : Fin g.q.B, ¬ OblivHTSpec.GoodC jB s (HB (Φ O π)) (Xb g J (RoJ g β hβ π t) j)} := by
      intro O hO
      simp only [Set.mem_ofPred_eq, hGdef, Good140, not_and_or, not_forall] at hO
      exact hO
    refine le_trans (MeasureTheory.measure_mono hsub)
      (le_trans (MeasureTheory.measure_union_le _ _) (add_le_add ?_ ?_))
    · rw [unif_outer]; exact ENNReal.ofReal_le_ofReal (hPb π)
    · rw [unif_outer]; exact ENNReal.ofReal_le_ofReal (hBb π)
  have hC' : ∀ π, ∑' O, uO O * EC O π ≤ ENNReal.ofReal εC :=
    fun π => avg_swap _ (fun O c => BadC (HB := HB) (HC := HC) g β hβ J t (stp := stp) (jC := jC)
      (sC := sC) (Φ O π) π c) εC fun c =>
        hCb π (fun j => (c.getD j.val (Classical.arbitrary Λ, 1)).1)
          (fun j => (c.getD j.val (Classical.arbitrary Λ, 1)).2)
  calc ∑' O, uO O * (1 - ∑' z, R140C g β hβ J t (Gd O) (Φ O) (Q O) (G O) (r O) (cn O) z)
      ≤ ∑' O, uO O * ∑' π, u π * ((if Gd O π then 0 else 1) + EC O π) :=
        ENNReal.tsum_le_tsum fun O => mul_le_mul_of_nonneg_left (step1 O) zero_le
    _ = ∑' π, u π * (uO.toOuterMeasure {O | ¬ Gd O π} + ∑' O, uO O * EC O π) := step2
    _ ≤ ∑' π, u π * (ENNReal.ofReal εP + ENNReal.ofReal εB + ENNReal.ofReal εC) :=
        ENNReal.tsum_le_tsum fun π => mul_le_mul_of_nonneg_left (add_le_add (hP' π) (hC' π)) zero_le
    _ = ENNReal.ofReal (εP + εB + εC) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.ofReal_add (by linarith) ?_,
          ENNReal.ofReal_add hεP hεB]
        exact le_trans (OblivRAMLib.uprob_nonneg _) (hCb 1 (fun _ => Classical.arbitrary Λ) fun _ => 1)
end bad
section tag
open CombX.BadG OblivRAMLib2.Retag
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (hJ : DistinctKeys J) (t : List ℕ) (ht : t.length = g.q.B)
  {τP bP τB bB τC bC : ℕ}
  {jP mP sP : ℕ} {RepP : Oracle w → (Fin (g.q.n - g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec g.MP (fun O => O ∘ tagF τP bP) g.fuP jP mP sP RepP StP tbP teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec g.MB (fun O => O ∘ tagF τB bB) g.fuBn jB m s L Λ act lay stp ν Z κE θ'
    Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo g m cOff)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec g.MC (fun O => O ∘ tagF τC bC) g.fuC jC mC sC RepC StC tb teC LTC)
open Classical in
include hg hJ ht SP S hstp hCG SC in
theorem deficit140C_tag {γ : Type} (Q : Oracle w → Equiv.Perm (Fin g.q.n) → R3 w → Prop)
    (hQ : ∀ O π tr y, Q O π (addT tr y) ↔ Q O π y)
    (G : Oracle w → Equiv.Perm (Fin g.q.n) → Option (R3 w) → PMF γ)
    (hw : 1 ≤ w) {N : ℕ} (q : Equiv.Perm (Fin g.q.n) → Fin N → (Fin 3 → Word w))
    (v : Equiv.Perm (Fin g.q.n) → Fin N → Word w)
    (r : Oracle w → Regs w 990) (cn : Oracle w → ℕ)
    (hQg : ∀ O π, Good140 (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB) g β hβ J t
        (jP := jP) (sP := sP) (jB := jB) (s := s) (CombX.Fact0.updM (q π) O (v π)) π →
      GBr g β hβ J t (HB := fun O => O ∘ tagF τB bB) (lay := lay) (stp := stp) (Rep := Rep)
        (jC := jC) (sC := sC) (HC := fun O => O ∘ tagF τC bC) (Q O π)
        (CombX.Fact0.updM (q π) O (v π)) π
        (rB g (r140 g (r O))) (cn O + 2 * (ccTC w g.q.n).cost + KRD g))
    (TB : ℕ) (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < g.q.st) ∧ tr.length ≤ TB)
    (htb : ∀ e ∈ tb, e.2 < g.SpC)
    (hb : ∀ O, cn O + 2 * (ccTC w g.q.n).cost + KRD g + tbP.length + g.q.B * TB + 2 * (2 * g.NI) +
      tb.length + K200 g < g.C)
    (hC : g.C < 2 ^ w * 2 ^ w)
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hmP : 16 * (g.q.n - g.q.nK) ≤ 2 ^ jP)
    (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w) (hmB : 16 * g.q.μ ≤ 2 ^ jB)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w) (hmC : 16 * (g.q.B * m) ≤ 2 ^ jC)
    (hdisj : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hqP : ∀ π p, q π p ∉ tagS τP bP) (hqB : ∀ π p, q π p ∉ tagS τB bB)
    (hqC : ∀ π p, q π p ∉ tagS τC bC) :
    ∑' O, (PMF.uniformOfFintype (Oracle w)) O *
      (1 - ∑' z, R140C g β hβ J t (fun π => Good140 (HP := fun O => O ∘ tagF τP bP)
        (HB := fun O => O ∘ tagF τB bB) g β hβ J t (jP := jP) (sP := sP) (jB := jB) (s := s)
        (CombX.Fact0.updM (q π) O (v π)) π) (fun π => CombX.Fact0.updM (q π) O (v π)) (Q O) (G O)
        (r O) (cn O) z) ≤
      ENNReal.ofReal (4 * ((sP + 1).factorial : ℝ) / (32 * ((g.q.n - g.q.nK : ℕ) : ℝ)) ^ (sP + 1) +
        g.q.B * (4 * ((s + 1).factorial : ℝ) / (32 * (g.q.μ : ℝ)) ^ (s + 1)) +
        4 * ((sC + 1).factorial : ℝ) / (32 * ((g.q.B * m : ℕ) : ℝ)) ^ (sC + 1)) :=
  deficit140C_avg g hg β hβ J hJ t ht SP S hstp hCG SC Q hQ G
    (fun O π => CombX.Fact0.updM (q π) O (v π)) r cn hQg TB hν htb hb hC _ _ _
    (by positivity) (by positivity)
    (fun π => pile_bad hw g β J hJ t π hjP τP bP hbP hmP (q π) (hqP π) (v π))
    (fun π => bins_bad hw g J hJ (RoJ g β hβ π t) hjB τB bB hbB hmB (q π) (hqB π) (v π))
    (fun π l σ => combS_bad hw g J hJ (RoJ g β hβ π t) stp hstp l σ hjC τB bB τC bC hbC hdisj hmC
      (q π) (hqB π) (hqC π) (v π))
end tag
end CombX.Close140C
end
section
set_option autoImplicit false
namespace CombX.Close140A
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.CallGe CombX.LoopGe CombX.BuildGe CombX.LatGe CombX.PreGe CombX.LatGe2 CombX.JunkGe CombX.JunkB CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.Real140Q CombX.CoarseGe CombX.HybPost CombX.Close140Q CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.LkB CombX.QPBranch CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
variable {w : ℕ}
theorem del140_nonneg (g : BG w) (sP s sC m : ℕ) : 0 ≤ del140 g sP s sC m := by
  unfold del140; positivity
end CombX.Close140A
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
theorem βf_upd (q : RA) (mem0 : Mem w) (hinj : Function.Injective (rpt q mem0))
    (O : Oracle w) (v : Fin q.n → Word w) (p : Fin q.n) :
    βf q (updM (rpt q mem0) O v) mem0 p.val = (v p).val % q.B := by
  unfold βf
  have e : (if mem0 (3 * p.val) = Word.zero w then ![CombX.Look.wd w p.val, CombX.Look.wd w q.domD,
      CombX.Look.wd w q.tau] else ![mem0 (3 * p.val + 1), CombX.Look.wd w q.dom,
      CombX.Look.wd w q.tau]) = rpt q mem0 p := rfl
  rw [e, updM_q _ hinj]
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
theorem fact0_idx {β : Type} (q : RA) (mem0 : Mem w) (hinj : Function.Injective (rpt q mem0))
    (π : Equiv.Perm (Fin q.n)) (F : Oracle w → PMF β) :
    (PMF.uniformOfFintype (Oracle w)).bind F =
      (PMF.uniformOfFintype (Fin q.n → Word w)).bind (fun v =>
        (PMF.uniformOfFintype (Oracle w)).bind (fun O => F (updM (rpt q mem0) O (v ∘ π)))) := by
  rw [oracle_resample (rpt q mem0) hinj F]
  have e : (PMF.uniformOfFintype (Fin q.n → Word w)).map (fun v => v ∘ π) =
      PMF.uniformOfFintype (Fin q.n → Word w) :=
    uniform_map_equiv (Equiv.arrowCongr π.symm (Equiv.refl (Word w)))
  conv_lhs => rw [← e, PMF.bind_map]
  rfl
theorem cW_val {B K : ℕ} (hBK : K * B = 2 ^ w) (b : Fin B) (u : Fin K) :
    (cW hBK b u).val = b.val + B * u.val := by
  simp [cW, finProdFinEquiv_apply_val]
theorem cW_mod {B K : ℕ} (hBK : K * B = 2 ^ w) (b : Fin B) (u : Fin K) :
    (cW hBK b u).val % B = b.val := by
  rw [cW_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
theorem uniform_vec_divmod {n B K : ℕ} [NeZero B] [NeZero K] (hBK : K * B = 2 ^ w)
    {γ : Type} (G : (Fin n → Word w) → PMF γ) :
    (PMF.uniformOfFintype (Fin n → Word w)).bind G =
      (PMF.uniformOfFintype (Fin n → Fin B)).bind (fun b =>
        (PMF.uniformOfFintype (Fin n → Fin K)).bind (fun u =>
          G (fun i => cW hBK (b i) (u i)))) := by
  let eV : (Fin n → Fin B) × (Fin n → Fin K) ≃ (Fin n → Word w) :=
    ((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin B) (fun _ => Fin K)).symm).trans
      (Equiv.arrowCongr (Equiv.refl _)
        ((Equiv.prodComm (Fin B) (Fin K)).trans (finProdFinEquiv.trans (finCongr hBK))))
  rw [← uniform_map_equiv eV, PMF.bind_map, uniform_prod_bind']
  rfl
theorem fact0_route {β : Type} (q : RA) (hw : 1 ≤ w) (hnw : q.n < 2 ^ w)
    (hdom : CombX.Look.wd w q.dom ≠ CombX.Look.wd w q.domD)
    (J : Fin q.n → Elem w) (hJ : DistinctKeys J) {K : ℕ} [NeZero q.B] [NeZero K]
    (hBK : K * q.B = 2 ^ w) (F : Equiv.Perm (Fin q.n) → Oracle w → PMF β) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin q.n))).bind (fun π =>
        (PMF.uniformOfFintype (Oracle w)).bind (F π)) =
      (PMF.uniformOfFintype (Fin q.n → Fin q.B)).bind (fun b =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin q.n))).bind (fun π =>
          (PMF.uniformOfFintype (Fin q.n → Fin K)).bind (fun u =>
            (PMF.uniformOfFintype (Oracle w)).bind (fun O =>
              F π (updM (rpt q (loadArr (J ∘ π))) O
                ((fun i => cW hBK (b i) (u i)) ∘ π)))))) := by
  have hJπ : ∀ π : Equiv.Perm (Fin q.n), DistinctKeys (J ∘ π) := fun π i j k v v' hi hj =>
    π.injective (hJ (π i) (π j) k v v' hi hj)
  have s1 : ∀ π : Equiv.Perm (Fin q.n), (PMF.uniformOfFintype (Oracle w)).bind (F π) =
      (PMF.uniformOfFintype (Fin q.n → Fin q.B)).bind (fun b =>
        (PMF.uniformOfFintype (Fin q.n → Fin K)).bind (fun u =>
          (PMF.uniformOfFintype (Oracle w)).bind (fun O =>
            F π (updM (rpt q (loadArr (J ∘ π))) O ((fun i => cW hBK (b i) (u i)) ∘ π))))) := by
    intro π
    rw [fact0_idx q _ (rpt_inj q hw hnw hdom _ (hJπ π)) π (F π)]
    exact uniform_vec_divmod hBK (fun v => (PMF.uniformOfFintype (Oracle w)).bind (fun O =>
      F π (updM (rpt q (loadArr (J ∘ π))) O (v ∘ π))))
  simp only [s1]
  rw [PMF.bind_comm]
theorem βf_route (q : RA) (hw : 1 ≤ w) (hnw : q.n < 2 ^ w)
    (hdom : CombX.Look.wd w q.dom ≠ CombX.Look.wd w q.domD)
    (J : Fin q.n → Elem w) (hJ : DistinctKeys J) {K : ℕ} (hBK : K * q.B = 2 ^ w)
    (π : Equiv.Perm (Fin q.n)) (b : Fin q.n → Fin q.B) (u : Fin q.n → Fin K) (O : Oracle w)
    (p : Fin q.n) :
    βf q (updM (rpt q (loadArr (J ∘ π))) O ((fun i => cW hBK (b i) (u i)) ∘ π))
      (loadArr (J ∘ π)) p.val = (b (π p)).val := by
  have hJπ : DistinctKeys (J ∘ π) := fun i j k v v' hi hj =>
    π.injective (hJ (π i) (π j) k v v' hi hj)
  rw [βf_upd q _ (rpt_inj q hw hnw hdom _ hJπ)]
  exact cW_mod hBK _ _
end CombX.Fact0I
end
section
set_option autoImplicit false
namespace CombX.Outer140
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.RouteA CombX.RouteB CombX.Samp CombX.CoarseGe CombX.Fact0 CombX.Fact0X CombX.Fact0I
open OblivCircuit (Rec readRecs Circuit)
variable {w : ℕ}
theorem cntL_congr (β β' : ℕ → ℕ) (n : ℕ) (hβ : ∀ p < n, β p = β' p) (p j : ℕ) (hp : p ≤ n) :
    cntL β p j = cntL β' p j := by
  unfold cntL
  congr 1
  refine Finset.filter_congr fun x hx => ?_
  rw [hβ x (by simp at hx; omega)]
theorem mA_congr (q : RA) (β β' : ℕ → ℕ) (hβ : ∀ p < q.n, β p = β' p) (mem0 : Mem w) :
    mA q β mem0 q.n = mA q β' mem0 q.n := by
  funext a
  unfold mA
  split_ifs with h1 h2 h3
  · rw [hβ _ (by omega)]
  · rw [hβ _ (by omega), cntL_congr β β' q.n hβ _ _ (by omega)]
  · rw [cntL_congr β β' q.n hβ _ _ le_rfl]
  · rfl
theorem mR_congr (q : RL) (β β' : ℕ → ℕ) (hβ : ∀ p < q.n, β p = β' p) (mem0 : Mem w)
    (t : List ℕ) : mR q β mem0 t = mR q β' mem0 t := by
  unfold mR; congr 1; exact mA_congr q.qA β β' hβ mem0
theorem mRt_congr (q : RL) (β β' : ℕ → ℕ) (hβ : ∀ p < q.n, β p = β' p) (mem0 : Mem w)
    (t : List ℕ) : mRt q β mem0 t = mRt q β' mem0 t := by
  unfold mRt; rw [mR_congr q β β' hβ mem0 t]
theorem trAll_congr (q : RL) (β β' : ℕ → ℕ) (hβ : ∀ p < q.n, β p = β' p) :
    trAll q β = trAll q β' := by
  unfold trAll
  have e1 : (List.range q.n).flatMap (trA q.qA β) = (List.range q.n).flatMap (trA q.qA β') := by
    refine List.flatMap_congr fun p hp => ?_
    have hp' : p < q.n := List.mem_range.mp hp
    unfold trA; rw [hβ p hp']
  have e2 : ∀ p ∈ List.range q.n,
      [((false, q.βA + p) : Bool × ℕ), (false, q.rkA + p), (false, q.LA + β p)] ++
        (List.range 3).flatMap (fun i =>
          [((false, 3 * p + i) : Bool × ℕ), (true, bAd q.qB (β p) (cntL β p (β p)) + i),
            (true, q.ovA + 3 * p + i)]) =
      [((false, q.βA + p) : Bool × ℕ), (false, q.rkA + p), (false, q.LA + β' p)] ++
        (List.range 3).flatMap (fun i =>
          [((false, 3 * p + i) : Bool × ℕ), (true, bAd q.qB (β' p) (cntL β' p (β' p)) + i),
            (true, q.ovA + 3 * p + i)]) := by
    intro p hp
    have hp' : p < q.n := List.mem_range.mp hp
    rw [hβ p hp', cntL_congr β β' q.n hβ _ _ hp'.le]
  rw [e1, List.flatMap_congr e2]
theorem bOf_rho (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (t : List ℕ) (p : Fin g.q.n) :
    bOf g β hβ t (coarse (rho (μ := g.q.μ) (Lf t) β (fun p _ => hβ p) p)) = ⟨β p, hβ p⟩ := by
  classical
  by_cases hk : kp g.q.μ (Lf t) β p
  · have e : rho (μ := g.q.μ) (Lf t) β (fun p _ => hβ p) p =
        Sum.inl (⟨β p, hβ p⟩, ⟨rk β p, hk.2⟩) := by unfold rho; rw [dif_pos hk]
    rw [e]; rfl
  · set qq : Fin g.q.n := ⟨ovr g.q.μ (Lf t) β p, lt_of_le_of_lt (cntP_le _ _) p.2⟩ with hqq
    have e : rho (μ := g.q.μ) (Lf t) β (fun p _ => hβ p) p = Sum.inr qq := by
      unfold rho; rw [dif_neg hk]
    rw [e]
    have hex : ∃ p' : Fin g.q.n, rho (μ := g.q.μ) (Lf t) β (fun p _ => hβ p) p' = Sum.inr qq :=
      ⟨p, e⟩
    simp only [coarse, bOf, dif_pos hex]
    have hc := Classical.choose_spec hex
    have hcp := rho_inj (Lf t) β (fun p _ => hβ p) (hc.trans e.symm)
    exact Fin.ext (by simp only; rw [hcp])
theorem bOf_cvec (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (t : List ℕ)
    (π : Equiv.Perm (Fin g.q.n)) (i : Fin g.q.n) :
    bOf g β hβ t (cvec g β hβ t π i) = ⟨β (π.symm i), hβ _⟩ := by
  unfold cvec
  exact bOf_rho g β hβ t (π.symm i)
theorem qR_inj (q : RA) (hw : 1 ≤ w) (hnw : q.n < 2 ^ w)
    (hdom : CombX.Look.wd w q.dom ≠ CombX.Look.wd w q.domD) (J : Fin q.n → Elem w)
    (hJ : DistinctKeys J) : Function.Injective (qR q J) :=
  rptI_inj q hw hnw hdom J hJ 1
theorem rptI_dom (q : RA) (J : Fin q.n → Elem w) (π : Equiv.Perm (Fin q.n)) (i : Fin q.n)
    (h : rptI q J π i 1 ≠ CombX.Look.wd w q.domD) : rptI q J π i = qR q J i := by
  unfold qR rptI at *
  rcases hJi : J i with _ | ⟨k, v⟩
  · rw [hJi] at h; exact absurd rfl h
  · rfl
theorem agree_offD (q : RA) (hw : 1 ≤ w) (hnw : q.n < 2 ^ w)
    (hdom : CombX.Look.wd w q.dom ≠ CombX.Look.wd w q.domD) (J : Fin q.n → Elem w)
    (hJ : DistinctKeys J) (π : Equiv.Perm (Fin q.n)) (O : Oracle w) (v : Fin q.n → Word w)
    (x : Fin 3 → Word w) (hx : x 1 ≠ CombX.Look.wd w q.domD) :
    updM (rpt q (loadArr (J ∘ ⇑π))) O (v ∘ ⇑π) x = updM (qR q J) O v x := by
  have hJπ : DistinctKeys (J ∘ ⇑π) := fun i j k v v' hi hj =>
    π.injective (hJ (π i) (π j) k v v' hi hj)
  have hinj := rpt_inj q hw hnw hdom (J ∘ ⇑π) hJπ
  have hinjR := qR_inj q hw hnw hdom J hJ
  by_cases hex : ∃ p, rpt q (loadArr (J ∘ ⇑π)) p = x
  · obtain ⟨p, rfl⟩ := hex
    rw [updM_q _ hinj]
    have e := rpt_eq q hw J π p
    rw [e] at hx ⊢
    rw [rptI_dom q J π (π p) hx, updM_q _ hinjR]
    rfl
  · push Not at hex
    rw [updM_other _ O _ x hex, updM_other _ O _ x]
    intro i hi
    by_cases hr : (qR q J i) 1 = CombX.Look.wd w q.domD
    · rw [hi] at hr; exact hx hr
    · apply hex (π.symm i)
      rw [rpt_eq q hw J π, Equiv.apply_symm_apply, ← hi]
      have hr' : rptI q J π i 1 ≠ CombX.Look.wd w q.domD := by
        unfold qR rptI at hr; unfold rptI
        rcases hJi : J i with _ | ⟨k, v⟩
        · rw [hJi] at hr; exact absurd rfl hr
        · rw [hJi] at hr; exact hr
      exact rptI_dom q J π i hr'
theorem reorder {n B K nK : ℕ} [NeZero B] [NeZero K] {γ : Type}
    (X : (Fin n → Fin B) → List ℕ → (Fin n → Fin K) → Oracle w → Equiv.Perm (Fin n) → PMF γ) :
    ((PMF.uniformOfFintype (Fin n → Fin B)).bind fun b =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
        (PMF.uniformOfFintype (Fin n → Fin K)).bind fun u =>
          (PMF.uniformOfFintype (Oracle w)).bind fun O =>
            (CombX.Mult.seqL B nK).bind fun t => X (b ∘ ⇑π) t u O π) =
      (Wa n B K nK).bind fun a =>
        (PMF.uniformOfFintype (Oracle w)).bind fun O =>
          (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π => X a.1 a.2.1 a.2.2 O π := by
  set ub := PMF.uniformOfFintype (Fin n → Fin B)
  set uπ := PMF.uniformOfFintype (Equiv.Perm (Fin n))
  set uu := PMF.uniformOfFintype (Fin n → Fin K)
  set uO := PMF.uniformOfFintype (Oracle w)
  set sL := CombX.Mult.seqL B nK
  have e1 : ∀ (b : Fin n → Fin B) (π : Equiv.Perm (Fin n)), (uu.bind fun u => uO.bind fun O => sL.bind fun t => X (b ∘ ⇑π) t u O π) =
      sL.bind fun t => uu.bind fun u => uO.bind fun O => X (b ∘ ⇑π) t u O π := by
    intro b π
    have h1 : ∀ u, (uO.bind fun O => sL.bind fun t => X (b ∘ ⇑π) t u O π) =
        sL.bind fun t => uO.bind fun O => X (b ∘ ⇑π) t u O π := fun u => PMF.bind_comm uO sL _
    simp only [h1]
    exact PMF.bind_comm uu sL _
  simp only [e1]
  rw [PMF.bind_comm ub uπ]
  have e2 : ∀ π : Equiv.Perm (Fin n), (ub.bind fun b => sL.bind fun t => uu.bind fun u =>
      uO.bind fun O => X (b ∘ ⇑π) t u O π) =
      ub.bind fun βv => sL.bind fun t => uu.bind fun u => uO.bind fun O => X βv t u O π := by
    intro π
    let e : (Fin n → Fin B) ≃ (Fin n → Fin B) :=
      ⟨fun b => b ∘ ⇑π, fun b => b ∘ ⇑π.symm, fun b => by funext i; simp,
        fun b => by funext i; simp⟩
    have hu : ub = ub.map e := (OblivRAMLib.uniform_map_equiv e).symm
    conv_rhs => rw [hu]
    rw [PMF.bind_map]
    rfl
  simp only [e2]
  rw [← PMF.bind_comm ub uπ]
  have e3 : ∀ βv, (uπ.bind fun π => sL.bind fun t => uu.bind fun u => uO.bind fun O =>
      X βv t u O π) = sL.bind fun t => uu.bind fun u => uO.bind fun O => uπ.bind fun π =>
      X βv t u O π := by
    intro βv
    rw [PMF.bind_comm uπ sL]
    refine congrArg (PMF.bind sL) (funext fun t => ?_)
    rw [PMF.bind_comm uπ uu]
    refine congrArg (PMF.bind uu) (funext fun u => ?_)
    rw [PMF.bind_comm uπ uO]
  simp only [e3]
  unfold Wa
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind ub) (funext fun βv => ?_)
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind sL) (funext fun t => ?_)
  rw [PMF.bind_map]
  rfl
section outer
open CombX.OutM CombX.OracleD CombX.PostQ CombX.Junk2 CombX.Look CombX.Ctl
theorem s0B_pcv : pcv (s0B (w := w)) = 0 := by
  unfold pcv s0B; simp only [setIn]; rw [dif_neg (by simp [pcR])]; rfl
theorem s0B_cnt : cnt (s0B (w := w)) = 0 := by
  unfold cnt s0B; simp only [setIn]
  rw [dif_neg (by simp [iHi]), dif_neg (by simp [iLo])]; simp [Word.zero]
theorem s0B_cmd : (s0B (w := w)) 0 = Word.zero w := by
  unfold s0B; simp only [setIn]; rw [dif_pos (by norm_num)]; rfl
theorem s0B_dn (hw : 16 ≤ w) : dn (s0B (w := w)) = false := by
  simp only [dn, decide_eq_false_iff_not]
  rintro ⟨-, h⟩
  unfold s0B at h; simp only [setIn] at h; rw [dif_pos (by norm_num)] at h
  exact ofNat_ne_zero hw (k := 4) (by norm_num) (by norm_num) h.symm
theorem loadArr_hi0 {n : ℕ} (I : Fin n → Elem w) (a : ℕ) (h : 3 * n ≤ a) :
    loadArr I a = Word.zero w := by
  unfold loadArr; rw [dif_neg (by omega)]
variable (o : OG w) (hk : OGOK o) (hg : BGOK o.e.g)
include hk hg
end outer
end CombX.Outer140
end
section
set_option autoImplicit false
namespace CombX.RealCloseQ
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.CallGe CombX.LoopGe CombX.BuildGe CombX.LatGe CombX.PreGe CombX.LatGe2 CombX.JunkGe CombX.JunkB CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.Real140Q CombX.CoarseGe CombX.HybPost CombX.Close140Q CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.LkB CombX.QPBranch CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.OracleD CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
variable {w : ℕ}
theorem gdL_len (g : BG w) {K : ℕ} (a : Lat g K) (h : GdL g a) : a.2.1.length = g.q.B :=
  CombX.Samp.seqL_len _ _ _ h.1
theorem gdL_lt (g : BG w) (hg : BGOK g) {K : ℕ} (a : Lat g K) (h : GdL g a) :
    ∀ x ∈ a.2.1, x < 2 ^ w :=
  fun x hx => lt_of_le_of_lt (seqL_mem_le _ _ _ h.1 x hx) hg.hnK
theorem gdL_sum (g : BG w) [iB : NeZero g.q.B] {K : ℕ} (a : Lat g K) (h : GdL g a) :
    a.2.1.sum = g.q.nK :=
  seqL_sum _ _ _ (Nat.pos_of_ne_zero iB.out) h.1
theorem hz0_of (g : BG w) (hg : BGOK g) (J : Fin g.q.n → Elem w) {K : ℕ} (a : Lat g K)
    (h : GdL g a) (π : Equiv.Perm (Fin g.q.n)) (x : ℕ) (hx : 3 * g.q.n ≤ x) :
    Zm g (mRt g.q (βfun g a.1) (loadArr (J ∘ ⇑π)) a.2.1) (g.q.ovA + x) = Word.zero w := by
  rw [Zm_ag g _ _ (by omega)]
  rw [mRt_hi g hg (βfun g a.1) (βfun_lt g a.1) _ a.2.1 (gdL_len g a h) _
    (by simp only [RL.top]; omega)]
  exact loadArr_hi0 _ _ (by omega)
theorem hZ_of (g : BG w) (hg : BGOK g) (J : Fin g.q.n → Elem w) {K : ℕ} (a : Lat g K)
    (π : Equiv.Perm (Fin g.q.n)) :
    Zr g (Zm g (mTJ g (βfun g a.1) J π a.2.1)) := by
  intro x h1 h2
  have hW := hg.hW0
  have hb := zr_binA g hg
  have hbo := binA_ovA g
  rw [Zm_ag g _ _ (by simp only [BG.zA] at h1; omega)]
  show mT g (mRt g.q (βfun g a.1) (loadArr (J ∘ ⇑π)) a.2.1) x = Word.zero w
  unfold mT
  rw [merge_lo _ _ _ _ _ (by omega)]
  rw [mRt_lo g.q (βfun g a.1) _ a.2.1 x (by omega)]
  exact loadArr_hi0 _ _ (by simp only [BG.zA] at h1; omega)
end CombX.RealCloseQ
end
section
set_option autoImplicit false
namespace CombX.GdLMass
open OblivRAM OblivRAMLib CombX.BuildG CombX.RoleMem CombX.Outer140 CombX.RealCloseQ CombX.Load OptBins
open OblivCircuit (uprob)
open scoped ENNReal
variable {w : ℕ}
theorem close_good {A γ : Type*} (W : PMF A) (G : A → Prop) (P Q : A → PMF γ)
    (hPQ : ∀ a, G a → P a = Q a) :
    Close (W.bind P) (W.bind Q) ((W.toOuterMeasure {a | ¬ G a}).toReal) := by
  classical
  have hfin : W.toOuterMeasure {a | ¬ G a} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [PMF.toOuterMeasure_apply, ← PMF.tsum_coe W]
      exact ENNReal.tsum_le_tsum fun a => Set.indicator_le_self _ _ a)
  refine CombX.Close140X.close_mix W P Q (fun a z => if G a then P a z else 0)
    (fun a z => by split_ifs <;> simp)
    (fun a z => by
      by_cases h : G a
      · simp [h, hPQ a h]
      · simp [h])
    (fun a => if G a then 0 else 1) (fun a => ?_) _ ENNReal.toReal_nonneg ?_
  · split_ifs with h
    · simp
    · simp
  · rw [ENNReal.ofReal_toReal hfin, PMF.toOuterMeasure_apply]
    refine le_of_eq (tsum_congr fun a => ?_)
    by_cases h : G a
    · simp [h]
    · simp [h, Set.indicator]
theorem ofFn_load_mem (B N : ℕ) [iB : NeZero B] (f : Fin N → Fin B) :
    List.ofFn (load f) ∈ (CombX.Mult.seqL B N).support := by
  obtain ⟨B', rfl⟩ := Nat.exists_eq_succ_of_ne_zero iB.out
  rw [CombX.Mult.seqL_eq, PMF.support_map]
  exact ⟨f, by simp, rfl⟩
theorem Lf_ofFn {B N : ℕ} (f : Fin N → Fin B) (j : ℕ) (hj : j < B) :
    Lf (List.ofFn (load f)) j = load f ⟨j, hj⟩ := by
  unfold Lf
  simp [List.getD_eq_getElem?_getD, hj]
theorem cntL_βfun (g : BG w) (βv : Fin g.q.n → Fin g.q.B) (j : ℕ) (hj : j < g.q.B) :
    CombX.RouteA.cntL (βfun g βv) g.q.n j = load βv ⟨j, hj⟩ := by
  unfold CombX.RouteA.cntL load
  symm
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨i.2, ?_⟩
    unfold βfun; rw [dif_pos i.2]; simp [hi]
  · intro a _ b _ h; exact Fin.ext h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨⟨x, hx1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold βfun at hx2; rw [dif_pos hx1] at hx2
    exact Fin.ext hx2
theorem gdL_iff (g : BG w) [iB : NeZero g.q.B] {K : ℕ} (βv : Fin g.q.n → Fin g.q.B)
    (f : Fin g.q.nK → Fin g.q.B) (u : Fin g.q.n → Fin K) :
    GdL g ((βv, List.ofFn (load f), u) : Lat g K) ↔ GLoad g.q.μ βv f := by
  unfold GdL GLoad
  simp only
  constructor
  · rintro ⟨-, h⟩ j
    have := h j.val j.2
    rw [Lf_ofFn f j.val j.2, cntL_βfun g βv j.val j.2] at this
    exact this
  · intro h
    refine ⟨ofFn_load_mem _ _ f, fun j hj => ?_⟩
    rw [Lf_ofFn f j hj, cntL_βfun g βv j hj]
    exact h ⟨j, hj⟩
theorem wa_marg (n B K nK : ℕ) [iB : NeZero B] [iK : NeZero K] :
    (Wa n B K nK).map (fun a => (a.1, a.2.1)) =
      (PMF.uniformOfFintype ((Fin n → Fin B) × (Fin nK → Fin B))).map
        (fun p => (p.1, List.ofFn (load p.2))) := by
  obtain ⟨B', rfl⟩ := Nat.exists_eq_succ_of_ne_zero iB.out
  unfold Wa
  rw [PMF.map_bind]
  have e1 : ∀ βv : Fin n → Fin (B' + 1),
      ((CombX.Mult.seqL (B' + 1) nK).bind fun t =>
        (PMF.uniformOfFintype (Fin n → Fin K)).map fun u => (βv, t, u)).map
          (fun a => (a.1, a.2.1)) =
      (PMF.uniformOfFintype (Fin nK → Fin (B' + 1))).bind fun f =>
        PMF.pure (βv, List.ofFn (load f)) := by
    intro βv
    rw [PMF.map_bind, CombX.Mult.seqL_eq, PMF.bind_map]
    refine congrArg _ (funext fun f => ?_)
    simp only [Function.comp, PMF.map_comp]
    exact PMF.map_const (PMF.uniformOfFintype (Fin n → Fin K)) (βv, List.ofFn (load f))
  simp only [e1]
  rw [PMF.map, CombX.Fact0.uniform_prod_bind']
  rfl
theorem wa_bad (n B K nK : ℕ) [iB : NeZero B] [iK : NeZero K]
    (P : (Fin n → Fin B) → List ℕ → Prop) (E : (Fin n → Fin B) → (Fin nK → Fin B) → Prop)
    (hP : ∀ βv f, P βv (List.ofFn (load f)) ↔ E βv f) :
    (Wa n B K nK).toOuterMeasure {a | ¬ P a.1 a.2.1} =
      ENNReal.ofReal (uprob fun p : (Fin n → Fin B) × (Fin nK → Fin B) => ¬ E p.1 p.2) := by
  have hne : Nonempty (Fin nK → Fin B) := ⟨fun _ => ⟨0, Nat.pos_of_ne_zero iB.out⟩⟩
  have e : {a : (Fin n → Fin B) × List ℕ × (Fin n → Fin K) | ¬ P a.1 a.2.1} =
      (fun a => (a.1, a.2.1)) ⁻¹' {x | ¬ P x.1 x.2} := rfl
  rw [e, ← PMF.toOuterMeasure_map_apply, wa_marg, PMF.toOuterMeasure_map_apply]
  have e2 : (fun p : (Fin n → Fin B) × (Fin nK → Fin B) => (p.1, List.ofFn (load p.2))) ⁻¹'
      {x | ¬ P x.1 x.2} = {p | ¬ E p.1 p.2} := by
    ext p; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hP]
  rw [e2]
  exact CombX.Close140X.unif_outer _
theorem gdL_bad (g : BG w) [iB : NeZero g.q.B] {K : ℕ} [iK : NeZero K] :
    (Wa g.q.n g.q.B K g.q.nK).toOuterMeasure {a | ¬ GdL g a} =
      ENNReal.ofReal (uprob fun p : (Fin g.q.n → Fin g.q.B) × (Fin g.q.nK → Fin g.q.B) =>
        ¬ GLoad g.q.μ p.1 p.2) := by
  have := wa_bad g.q.n g.q.B K g.q.nK (fun βv t => GdL g ((βv, t, 0) : Lat g K))
    (fun βv f => GLoad g.q.μ βv f) (fun βv f => gdL_iff g βv f 0)
  rw [← this]
  rfl
end CombX.GdLMass
end
section
set_option autoImplicit false
namespace CombX.HybS
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.CallGe CombX.LoopGe CombX.BuildGe CombX.LatGe CombX.PreGe CombX.LatGe2 CombX.JunkGe CombX.JunkB CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.Real140Q CombX.CoarseGe CombX.HybPost CombX.Close140Q CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.LkB CombX.QPBranch CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.OracleD CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.GdLMass CombX.Load
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
variable {w : ℕ}
section close
variable (g : BG w) (hg : BGOK g) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
  {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (hc : BCtl g P ctl0 Cm Sm)
  {τP bP τB bB τC bC : ℕ}
  {jP mP sP : ℕ} {RepP : Oracle w → (Fin (g.q.n - g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec g.MP (fun O => O ∘ tagF τP bP) g.fuP jP mP sP RepP StP tbP teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec g.MB (fun O => O ∘ tagF τB bB) g.fuBn jB m s L Λ act lay stp ν Z κE θ'
    Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo g m cOff)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec g.MC (fun O => O ∘ tagF τC bC) g.fuC jC mC sC RepC StC tb teC LTC)
open Classical in
include hg hJ hc SP S hstp hCG SC in
theorem close140S {A γ : Type} (Wa : PMF A) (Gd : A → Prop) (β : A → ℕ → ℕ)
    (hβ : ∀ a p, β a p < g.q.B)
    (t : A → List ℕ) (ht : ∀ a, Gd a → (t a).length = g.q.B)
    (hK : ∀ a, Gd a → ∀ x ∈ t a, x < 2 ^ w)
    (hL : ∀ a, Gd a → ∀ j < g.q.B, Lf (t a) j ≤ CombX.RouteA.cntL (β a) g.q.n j ∧ Lf (t a) j ≤ g.q.μ)
    (hs : ∀ a, Gd a → (t a).sum = g.q.nK)
    (r : A → Oracle w → Regs w 990) (cn : A → Oracle w → ℕ)
    {N : ℕ} (q : A → (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → Fin N → (Fin 3 → Word w))
    (v : A → (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → Fin N → Word w)
    (Qc : A → Oracle w → (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → R3 w → Prop)
    (hQ : ∀ a O c tr y, Qc a O c (addT tr y) ↔ Qc a O c y)
    (Gc : A → Oracle w → (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → Option (R3 w) → PMF γ)
    (hG : ∀ a, Gd a → ∀ O c, InsensQ g (Qc a O c) (Gc a O c))
    (hμ : g.q.μ < 2 ^ w) (hw : 1 ≤ w)
    (hz0 : ∀ a, Gd a → ∀ π : Equiv.Perm (Fin g.q.n), ∀ x, 3 * g.q.n ≤ x →
      x < 3 * g.q.n + (cTC w g.q.n).cost →
      Zm g (mRt g.q (β a) (loadArr (J ∘ ⇑π)) (t a)) (g.q.ovA + x) = Word.zero w)
    (hZ : ∀ a, Gd a → ∀ π, Zr g (Zm g (mTJ g (β a) J π (t a))))
    (hQg : ∀ a, Gd a → ∀ O π, Good140 (HP := fun O => O ∘ tagF τP bP)
        (HB := fun O => O ∘ tagF τB bB) g (β a)
        (hβ a) J (t a) (jP := jP) (sP := sP) (jB := jB) (s := s)
        (Oc g q v a O (cvec g (β a) (hβ a) (t a) π)) π →
      GBr g (β a) (hβ a) J (t a) (HB := fun O => O ∘ tagF τB bB) (lay := lay) (stp := stp)
        (Rep := Rep) (jC := jC) (sC := sC) (HC := fun O => O ∘ tagF τC bC)
        (Qc a O (cvec g (β a) (hβ a) (t a) π)) (Oc g q v a O (cvec g (β a) (hβ a) (t a) π)) π
        (rB g (r140 g (r a O))) (cn a O + 2 * (ccTC w g.q.n).cost + KRD g))
    (TB : ℕ) (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < g.q.st) ∧ tr.length ≤ TB)
    (htbP : ∀ e ∈ tbP, e.2 < g.SpP) (htb : ∀ e ∈ tb, e.2 < g.SpC)
    (hb : ∀ a, Gd a → ∀ O, cn a O + 2 * (ccTC w g.q.n).cost + KRD g + tbP.length + g.q.B * TB +
      2 * (2 * g.NI) + tb.length + K200 g < g.C)
    (hC : g.C < 2 ^ w * 2 ^ w)
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hmP : 16 * (g.q.n - g.q.nK) ≤ 2 ^ jP)
    (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w) (hmB : 16 * g.q.μ ≤ 2 ^ jB)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w) (hmC : 16 * (g.q.B * m) ≤ 2 ^ jC)
    (hdisj : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hqP : ∀ a c p, q a c p ∉ tagS τP bP) (hqB : ∀ a c p, q a c p ∉ tagS τB bB)
    (hqC : ∀ a c p, q a c p ∉ tagS τC bC)
    (Sw : A → Oracle w → PMF γ)
    (hS : ∀ a, Gd a → ∀ O z, RA g τP bP τB bB jP sP jB s β hβ J t r cn q v Qc Gc a O z ≤ Sw a O z) :
    Close
      (Wa.bind fun a => (PMF.uniformOfFintype (Oracle w)).bind fun O =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))).bind fun π =>
          ((gM P dn Cm Sm ctl0).run (Oc g q v a O (cvec g (β a) (hβ a) (t a) π)) (F140 g)
            (sA (r a O) 140 (cn a O)) (mRt g.q (β a) (loadArr (J ∘ ⇑π)) (t a))).bind
              (Gc a O (cvec g (β a) (hβ a) (t a) π)))
      (Wa.bind fun a => (PMF.uniformOfFintype (Oracle w)).bind fun O =>
        if Gd a then Sw a O else
        (PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))).bind fun π =>
            ((gM P dn Cm Sm ctl0).run (Oc g q v a O (cvec g (β a) (hβ a) (t a) π)) (F140 g)
              (sA (r a O) 140 (cn a O)) (mRt g.q (β a) (loadArr (J ∘ ⇑π)) (t a))).bind
                (Gc a O (cvec g (β a) (hβ a) (t a) π)))
      (del140 g sP s sC m) := by
  refine close_mix2 Wa _ _
    (fun a O z => if Gd a then RA g τP bP τB bB jP sP jB s β hβ J t r cn q v Qc Gc a O z
      else ((PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))).bind fun π =>
          ((gM P dn Cm Sm ctl0).run (Oc g q v a O (cvec g (β a) (hβ a) (t a) π)) (F140 g)
            (sA (r a O) 140 (cn a O)) (mRt g.q (β a) (loadArr (J ∘ ⇑π)) (t a))).bind
              (Gc a O (cvec g (β a) (hβ a) (t a) π))) z)
    (fun a O z => ?_) (fun a O z => ?_) _ (del140_nonneg g sP s sC m) (fun a => ?_)
  · by_cases hga : Gd a
    · simp only [if_pos hga]
      exact R140C_le_real g hc hg (β a) (hβ a) J (t a) (ht a hga) (hK a hga) _ (Oc g q v a O)
        (Qc a O) (Gc a O) (hG a hga O) hμ hw (hL a hga) (hs a hga) (r a O) (cn a O) (hz0 a hga)
        (by have := hb a hga O; omega) (hZ a hga)
        (fun π hπ => L160L_eq g (β a) (hβ a) J hJ (t a) SP S _ π _ _ hπ.1 hπ.2 htbP TB hν
          (by have := hb a hga O; omega) hC) z
    · simp only [if_neg hga]; exact le_rfl
  · by_cases hga : Gd a
    · simp only [if_pos hga]
      exact hS a hga O z
    · simp only [if_neg hga]; exact le_rfl
  · by_cases hga : Gd a
    · simp only [if_pos hga]
      exact deficit140C_tag g hg (β a) (hβ a) J hJ (t a) (ht a hga) SP S hstp hCG SC
        (fun O π => Qc a O (cvec g (β a) (hβ a) (t a) π)) (fun O π => hQ a O _)
        (fun O π => Gc a O (cvec g (β a) (hβ a) (t a) π)) hw
        (fun π => q a (cvec g (β a) (hβ a) (t a) π)) (fun π => v a (cvec g (β a) (hβ a) (t a) π))
        (r a) (cn a) (hQg a hga) TB hν htb (hb a hga) hC hjP hbP hmP hjB hbB hmB hjC hbC hmC hdisj
        (fun π => hqP a _) (fun π => hqB a _) (fun π => hqC a _)
    · simp only [if_neg hga, PMF.tsum_coe, tsub_self, mul_zero, tsum_zero]
      exact zero_le
end close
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
theorem swapS (g : BG w) [iB : NeZero g.q.B] {K : ℕ} [iK : NeZero K] {γ : Type}
    (R : PMF γ) (H X Y : Lat g K → Oracle w → PMF γ) (ε : ℝ)
    (h : Close R ((Wa g.q.n g.q.B K g.q.nK).bind fun a =>
      (PMF.uniformOfFintype (Oracle w)).bind fun O => if GdL g a then H a O else X a O) ε) :
    Close R ((Wa g.q.n g.q.B K g.q.nK).bind fun a =>
      (PMF.uniformOfFintype (Oracle w)).bind fun O => if GdL g a then H a O else Y a O)
      (ε + uprob fun p : (Fin g.q.n → Fin g.q.B) × (Fin g.q.nK → Fin g.q.B) =>
        ¬ GLoad g.q.μ p.1 p.2) := by
  have h2 := close_good (Wa g.q.n g.q.B K g.q.nK) (GdL g)
    (fun a => (PMF.uniformOfFintype (Oracle w)).bind fun O => if GdL g a then H a O else X a O)
    (fun a => (PMF.uniformOfFintype (Oracle w)).bind fun O => if GdL g a then H a O else Y a O)
    (fun a ha => by simp only [if_pos ha])
  rw [gdL_bad g, ENNReal.toReal_ofReal (uprob_nonneg _)] at h2
  exact OblivRAMLib.close_trans h h2
end outer
end CombX.HybS
end
section
set_option autoImplicit false
namespace CombX.C6XW
open OblivRAM OblivHT OblivHT2
open scoped ENNReal
variable {w n : ℕ}
open Classical in
noncomputable def keyU (I : Fin n → Elem w) (U : Finset (Fin n)) (k : Word w) : Option (Fin n) :=
  if h : ∃ i, i ∈ U ∧ ∃ v, I i = some (k, v) then some (Classical.choose h) else none
end CombX.C6XW
end
section
set_option autoImplicit false
namespace CombX.C6XS
open OblivRAM OblivHT OblivHT2 CombX.BuildG CombX.FictBins CombX.Roles CombX.PreSub CombX.SubIn CombX.PileLat CombX.RoleMem CombX.C6XW CombX.CombSIn
variable {w n : ℕ}
def SubK (s : Elem w → Elem w) (κ : Word w → Word w) : Prop :=
  ∀ e, (s e).map Prod.fst = (e.map Prod.fst).map κ
section gen
variable {s : Elem w → Elem w} {κ : Word w → Word w}
theorem SubK.isSome (hs : SubK s κ) (e : Elem w) : (s e).isSome = e.isSome := by
  have := congrArg Option.isSome (hs e)
  simpa using this
end gen
noncomputable def sE (I : Fin n → Elem w) (U : Finset (Fin n)) (γ : Equiv.Perm (Fin n)) :
    Elem w → Elem w
  | none => none
  | some (k, v) =>
    match keyU I U k with
    | none => some (k, v)
    | some i => I (γ i)
end CombX.C6XS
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
namespace OblivRAMLib2.CkxMach
open OblivRAMLib
open OblivRAM OblivHT OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3
variable {w K : ℕ}
def hph : Fin (960 + 3) := 20
def hk : Fin (960 + 3) := 22
end OblivRAMLib2.CkxMach
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxM
open OblivRAM OblivHT OblivRAMLib OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3 OblivRAMLib2.CkxMach
variable {w K : ℕ}
theorem run_prefix {M : Machine w K} {O : Oracle w} {r : Regs w K} {m : Mem w} {r' : Regs w K}
    {m' : Mem w} {t : Trace} {k : ℕ} (h : DetExec M O r m r' m' t k) :
    ∀ f, M.run O (f + k) r m =
      (M.run O f r' m').map (Option.map fun x => (x.1, x.2.1, t ++ x.2.2)) := by
  induction h with
  | refl r m =>
    intro f
    simp only [add_zero, List.nil_append]
    have : (Option.map fun x : Regs w K × Mem w × Trace => (x.1, x.2.1, x.2.2)) = id := by
      funext o; cases o <;> rfl
    rw [this, PMF.map_id]
  | @read r m a nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_read M O _ _ _ hs, ih f,
      PMF.map_comp]
    congr 1; funext o; cases o <;> rfl
  | @write r m a v nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_write M O _ _ _ hs, ih f,
      PMF.map_comp]
    congr 1; funext o; cases o <;> rfl
  | @skip r m hk nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_skip M O _ _ _ hs, ih f]
  | @query r m x nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_query M O _ _ _ hs, ih f]
def wd (w a : ℕ) : Word w := Word.ofNat w a
def sc : Fin (960 + 3) := 25
def sk : Fin (960 + 3) := 26
def sph : Fin (960 + 3) := 27
def sb : Fin (960 + 3) := 28
end OblivRAMLib2.CkxM
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxM
open OblivRAM OblivHT OblivRAMLib OblivRAMLib2.SecXComb OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3 OblivRAMLib2.CkxMach
variable {w : ℕ}
def sE (m : ℕ) (r : Rg w) : Rg w := fun i =>
  if i = 0 then wd w 6 else if i = sc ∨ i = sb then Word.zero w else if i = sk then wd w m
  else if i = sph then Word.zero w else r i
end OblivRAMLib2.CkxM
end
open OblivRAM OblivHT OblivHT2
section
set_option autoImplicit false
namespace CombXA.PostQ
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.CallGe CombX.LoopGe CombX.BuildGe CombX.LatGe CombX.PreGe CombX.LatGe2 CombX.JunkGe CombX.JunkB CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.LkB CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.Close140 CombX.Close140X CombX.Real140Q CombX.HybQ CombX.Close140Q SmallX.EmbedR960 CombX.Wrap CombX.ExpORP CombX.HybRep CombX.ExtG CombX.PostJunk CombX.PostQ CombX.PostGood CombX.LkJunk
open OblivRAMLib2.SecX SmallX CombX.Junk2 CombX.ExtJunk CombX.SetCall CombX
variable {w : ℕ}
theorem qpA_addT {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
    {ctl0 : Regs w 990 → Op w 990} (p : LkP w) {nP nB LB nC : ℕ}
    (RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop)
    (RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop)
    (RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop) (O : Oracle w) (e : EG w)
    (n m₁ m₂ : ℕ) (T fuel : ℕ) (tr : Trace) (y : R3 w) :
    QPA (P := P) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) p RepP RepB RepC O e n m₁ m₂ T fuel
        (addT tr y) ↔
      QPA (P := P) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) p RepP RepB RepC O e n m₁ m₂ T fuel y :=
  Iff.rfl
theorem gpostA_some {K n m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (ab : Trace → OblivHT.Adversary w n) (T : ℕ) (tpre : Trace) (y : Regs w K × Mem w × Trace) :
    GpostA (m₁ := m₁) (m₂ := m₂) M fuel O ab T tpre (some y) =
      Gpost (m₁ := m₁) (m₂ := m₂) M fuel O (ab (tpre ++ y.2.2)) T tpre (some y) := rfl
section comb
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0) (e : EG w)
  (hc : ECtl e P ctl0) (he : EGOK e)
variable {nP jP m₁P fP : ℕ} {HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)}
  {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
  {teP : Trace} {LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC m₁C fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {teC : Trace} {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
include h hc he in
theorem insensQ_postA (g : BG w) (SP : LkX p.MP fP jP HP RepP teP LTP)
    (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ p.Cl)
    (hbP : 3 * g.q.n ≤ p.bB) (hl : Lay e (3 * g.q.n))
    {m₁ m₂ : ℕ} (ab : Trace → OblivHT.Adversary w g.q.n) (T fuel : ℕ) (hfL : fL fP fB fC ≤ fuel)
    (hfE : 1 + F300 e ≤ fuel) (tpre : Trace) :
    InsensQ g (QPA (P := P) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) p RepP RepB RepC O e g.q.n m₁ m₂
      T fuel) (GpostA (m₁ := m₁) (m₂ := m₂) (gM P dn Cm Sm ctl0) fuel O ab T tpre) := by
  intro y y' hQ h1 h2 h3
  rw [gpostA_some, gpostA_some, ← h2]
  exact insensQ_post O h e hc he g SP SB SC hP0 hB0 hC0 hlay haP haB haC hb hbP hl
    (ab (tpre ++ y.2.2)) T fuel hfL hfE tpre y y' (hQ _) h1 h2 h3
end comb
section branch
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (hJ : DistinctKeys J) (t : List ℕ) (ht : t.length = g.q.B)
  {jP mP sP : ℕ} {RepP : Oracle w → (Fin (g.q.n - g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec g.MP HP g.fuP jP mP sP RepP StP tbP teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo g m cOff) {pB cB : ℕ} (hE : EGeo g pB cB)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec g.MC HC g.fuC jC mC sC RepC StC tb teC LTC)
omit iF iN in
include hg hJ ht SP hstp hCG hE SC in
theorem qp_branchA (hw : 16 ≤ w)
    {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
    {ctl0 : Regs w 990 → Op w 990} (p : LkP w) (hL : LkOK p P ctl0) (e : EG w) (heg : e.g = g)
    {fP jP' fB m₁B fC jC' : ℕ} {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
    {teP' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
    {HBf : Oracle w → Word w → SmallX.Bins jB}
    {Λ₁ : Type} [iF₁ : Fintype Λ₁] [iN₁ : Nonempty Λ₁] {act₁ : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ₁}
    {lay₁ : (Fin g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin L → Option (Fin g.q.μ)}
    {stp₁ : (Fin g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin m₁B → Option (Fin g.q.μ)}
    {ν₁ : PMF Trace} {Z₁ : Type} {κE₁ : (Fin L → Bool) → PMF Z₁}
    {θ₁ : (Fin L → Bool) → Z₁ → Fin g.q.μ → Option (Fin L)}
    {GoodB : Oracle w → (Fin g.q.μ → Elem w) → Prop} {teB : Trace} {LTB : SmallX.Bins jB → Trace}
    {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
    {teC' : Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
    (SPl : LkX p.MP fP jP' HPf RepP teP' LTP')
    (SBl : CombX.SpecB2 p.MB fB jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
    (SCl : LkX p.MC fC jC' HCf RepC teC' LTC')
    (SPe : LkX e.g.MP e.fuPe jP' HPf RepP teP' LTP')
    (SBe : CombX.SpecB2 e.g.MB e.fuBe jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
    (SCe : LkX e.g.MC e.fuCe jC' HCf RepC teC' LTC')
    (O : Oracle w)
    (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, Rep O ℓ X r m → Rep O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hbP : p.bP = g.q.ovA) (hSP : p.SpP = g.SpP) (hbB : p.bB = g.q.binA) (hSB : p.SpB = g.q.st)
    (hpB : p.B = g.q.B) (hbC : p.bC = g.bC) (hSC : p.SpC = g.SpC)
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (haP : ∀ a, ∀ e ∈ LTP' a, e.2 < p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC' c, e.2 < p.SpC)
    (hb : ∀ a b c, (LTP' a).length + (LTB b).length + (LTC' c).length ≤ p.Cl)
    (hX : g.bC + g.SpC ≤ e.XA + 3 * e.NT) (hCw : g.C < 2 ^ w * 2 ^ w)
    (htP : ∀ a ∈ teP', a.2 < g.SpP) (htB : ∀ a ∈ teB, a.2 < g.q.st)
    (htC : ∀ a ∈ teC', a.2 < g.SpC)
    (hcn : teP'.length + g.q.B * teB.length + teC'.length + K330 e < g.C)
    (htbP : ∀ e ∈ tbP, e.2 < g.SpP) (hsP : 3 * (g.q.n - g.q.nK) ≤ g.SpP)
    (htb : ∀ e ∈ tb, e.2 < g.SpC)
    {m₁ m₂ : ℕ} (T fuel : ℕ) (hfL : fL fP fB fC ≤ fuel)
    (π : Equiv.Perm (Fin g.q.n)) (hP : OblivHTSpec.GoodC jP sP (HP O) (pIn g β J t π))
    (r : Regs w 990) (cn : ℕ) :
    GBr g β hβ J t (HB := HB) (lay := lay) (stp := stp) (Rep := Rep) (jC := jC) (sC := sC)
      (HC := HC) (QPA (P := P) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) p RepP Rep RepC O e g.q.n m₁ m₂
        T fuel) O π r cn := by
  intro x hx h hl cL sL hBF hGC y hy a
  exact CombX.QPBranch.qp_branch g hg β hβ J hJ t ht SP hstp hCG hE SC hw p hL e heg SPl SBl SCl SPe SBe SCe O hP0
    hB0 hC0 hbP hSP hbB hSB hpB hbC hSC hlay haP haB haC hb hX hCw htP htB htC hcn htbP hsP htb a T
    fuel hfL π hP r cn x hx h hl cL sL hBF hGC y hy
end branch
end CombXA.PostQ
end
section
set_option autoImplicit false
namespace CombXA.OuterA
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.RouteA CombX.RouteB CombX.Samp CombX.CoarseGe CombX.Fact0 CombX.Fact0X CombX.Fact0I CombX.OutM CombX.OracleD CombX.PostQ CombX.Junk2 CombX.Look CombX.Ctl CombX.Outer140 CombXA.PostQ OblivHTXA
open OblivCircuit (Rec readRecs Circuit)
variable {w : ℕ}
section tail
variable (o : OG w) (hk : OGOK o)
  (dD : ℕ) (hdD : wd w o.p.dom ≠ wd w dD)
  (hsub : ∀ r c, PO o r = some c → ∀ ri x nx, c.M.step ri = .query x nx → x 1 ≠ wd w dD)
  (O O' : Oracle w) (hO : ∀ x : Fin 3 → Word w, x 1 ≠ wd w dD → O x = O' x)
include hk hdD hsub hO
theorem tail_congrDA {n m₁ m₂ : ℕ} (f fuel : ℕ) (ab : Trace → OblivHT.Adversary w n) (T : ℕ)
    (tpre : Trace) (r : Regs w 990) (mem : Mem w) (hr : InvD r) :
    ((gM (PO o) dn (cmOf o) o.Sm (ctlO o)).run O f r mem).bind
        (GpostA (m₁ := m₁) (m₂ := m₂) (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel O ab T tpre) =
      ((gM (PO o) dn (cmOf o) o.Sm (ctlO o)).run O' f r mem).bind
        (GpostA (m₁ := m₁) (m₂ := m₂) (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel O' ab T tpre) := by
  rw [run_congrD o hk dD hdD hsub O O' hO f r mem hr]
  refine CombX.Junk2.bind_congr_supp _ _ _ fun y hy => ?_
  rcases y with _ | y
  · rfl
  · exact gpost_congrD o hk dD hdD hsub O O' hO fuel (ab (tpre ++ y.2.2)) T tpre y
      (halt_of_mem_support _ _ _ _ _ y.1 y.2.1 y.2.2 hy)
end tail
section outer
noncomputable def XoA (o : OG w) {m₁ m₂ : ℕ} (fuel : ℕ) (I : Fin o.e.g.q.n → Elem w)
    (ab : Trace → OblivHT.Adversary w o.e.g.q.n) (T : ℕ)
    {K : ℕ} (hBK : K * o.e.g.q.B = 2 ^ w) (βv : Fin o.e.g.q.n → Fin o.e.g.q.B) (t : List ℕ)
    (u : Fin o.e.g.q.n → Fin K) (O : Oracle w) (π : Equiv.Perm (Fin o.e.g.q.n)) :
    PMF (Option (OutcomeX w o.e.g.q.n m₁ m₂)) :=
  ((gM (PO o) dn (cmOf o) o.Sm (ctlO o)).run
      (OcD o.e.g I hBK (βv, t, u) O (cvec o.e.g (βfun o.e.g βv) (βfun_lt o.e.g βv) t π))
      (F140 o.e.g) (sA s0B 140 (c1 o.e.g)) (mRt o.e.g.q (βfun o.e.g βv) (loadArr (I ∘ ⇑π)) t)).bind
    (GpostA (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel
      (OcD o.e.g I hBK (βv, t, u) O (cvec o.e.g (βfun o.e.g βv) (βfun_lt o.e.g βv) t π))
      ab T (trAll o.e.g.q (βfun o.e.g βv)))
variable (o : OG w) (hk : OGOK o) (hg : BGOK o.e.g)
include hk hg
theorem real_outerA {m₁ m₂ : ℕ} (fuel : ℕ) (hfuel : fuel = 1 + F100 o.e.g)
    (I : Fin o.e.g.q.n → Elem w) (hJ : DistinctKeys I)
    (ab : Trace → OblivHT.Adversary w o.e.g.q.n) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] (hBK : K * o.e.g.q.B = 2 ^ w)
    (hdom : CombX.Look.wd w o.e.g.q.dom ≠ CombX.Look.wd w o.e.g.q.domD)
    (hdD : wd w o.p.dom ≠ wd w o.e.g.q.domD)
    (hsub : ∀ r c, PO o r = some c → ∀ ri x nx, c.M.step ri = .query x nx →
      x 1 ≠ wd w o.e.g.q.domD) :
    realExpXA m₁ m₂ (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel I ab T =
      (Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK).bind fun a =>
        (PMF.uniformOfFintype (Oracle w)).bind fun O =>
          (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind fun π =>
            XoA o (m₁ := m₁) (m₂ := m₂) fuel I ab T hBK a.1 a.2.1 a.2.2 O π := by
  have hw : 16 ≤ w := hk.hw
  set M := gM (PO o) dn (cmOf o) o.Sm (ctlO o) with hM
  have e1 : ∀ O π, realWithXA m₁ m₂ M fuel O I ab T π =
      (M.run O fuel s0B (loadArr (I ∘ ⇑π))).bind (GpostA M fuel O ab T []) := by
    intro O π
    unfold realWithXA
    congr 1
    funext x
    rcases x with _ | ⟨r1, mem1, tb⟩ <;> rfl
  unfold realExpXA
  simp only [e1]
  rw [PMF.bind_comm]
  have e3 : ∀ (b : Fin o.e.g.q.n → Fin o.e.g.q.B) (π : Equiv.Perm (Fin o.e.g.q.n))
      (u : Fin o.e.g.q.n → Fin K) (O : Oracle w),
      (M.run (updM (rpt o.e.g.q.qA (loadArr (I ∘ ⇑π))) O ((fun i => cW hBK (b i) (u i)) ∘ ⇑π))
          fuel s0B (loadArr (I ∘ ⇑π))).bind
        (GpostA M fuel (updM (rpt o.e.g.q.qA (loadArr (I ∘ ⇑π))) O
          ((fun i => cW hBK (b i) (u i)) ∘ ⇑π)) ab T []) =
      (CombX.Mult.seqL o.e.g.q.B o.e.g.q.nK).bind fun t =>
        XoA o (m₁ := m₁) (m₂ := m₂) fuel I ab T hBK (b ∘ ⇑π) t u O π := by
    intro b π u O
    set Os := updM (rpt o.e.g.q.qA (loadArr (I ∘ ⇑π))) O ((fun i => cW hBK (b i) (u i)) ∘ ⇑π)
      with hOs
    set mem := loadArr (I ∘ ⇑π) with hmem
    have hrun : M.run Os fuel s0B mem = (CombX.Mult.seqL o.e.g.q.B o.e.g.q.nK).bind fun t =>
        (M.run Os (F140 o.e.g) (sA s0B 140 (c1 o.e.g)) (m1 Os o.e.g mem t)).map
          (Machine.appendOut (trAll o.e.g.q (βR Os o.e.g mem))) := by
      rw [hfuel, F100]
      exact build_run Os o.e.g (bCtl o hk) hg s0B s0B_pcv (s0B_dn hw) s0B_cmd s0B_cnt mem
        (fun a ha => loadArr_hi0 _ a ha) (F140 o.e.g)
    rw [hrun, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun t => ?_)
    rw [PMF.bind_map]
    have hap : (GpostA M fuel Os ab T [] ∘ Machine.appendOut (trAll o.e.g.q (βR Os o.e.g mem))) =
        GpostA (m₁ := m₁) (m₂ := m₂) M fuel Os ab T (trAll o.e.g.q (βR Os o.e.g mem)) := by
      funext x; rcases x with _ | ⟨r, mm, tt⟩ <;> rfl
    rw [hap]
    have hβe : ∀ p < o.e.g.q.n, βR Os o.e.g mem p = βfun o.e.g (b ∘ ⇑π) p := by
      intro p hp
      unfold βfun; rw [dif_pos hp]
      exact βf_route o.e.g.q.qA (by omega) hg.hnw hdom I hJ hBK π b u O ⟨p, hp⟩
    have hm1 : m1 Os o.e.g mem t = mRt o.e.g.q (βfun o.e.g (b ∘ ⇑π)) mem t :=
      mRt_congr o.e.g.q _ _ hβe mem t
    rw [hm1, trAll_congr o.e.g.q _ _ hβe]
    have hInv : InvD (sA s0B 140 (c1 o.e.g)) :=
      Or.inr (Or.inr ⟨by rw [pcv_sA hw _ _ _ (by norm_num)]; norm_num,
        by rw [pcv_sA hw _ _ _ (by norm_num)]; omega⟩)
    rw [tail_congrDA o hk o.e.g.q.domD hdD hsub Os (updM (qR o.e.g.q.qA I) O (fun i => cW hBK (b i) (u i)))
      (fun x hx => agree_offD o.e.g.q.qA (by omega) hg.hnw hdom I hJ π O _ x hx)
      (F140 o.e.g) fuel ab T _ _ _ hInv]
    have hOc : updM (qR o.e.g.q.qA I) O (fun i => cW hBK (b i) (u i)) =
        OcD o.e.g I hBK (b ∘ ⇑π, t, u) O
          (cvec o.e.g (βfun o.e.g (b ∘ ⇑π)) (βfun_lt o.e.g (b ∘ ⇑π)) t π) := by
      unfold OcD CombX.Close140A.Oc
      congr 1
      funext i
      have hb := bOf_cvec o.e.g (βfun o.e.g (b ∘ ⇑π)) (βfun_lt o.e.g (b ∘ ⇑π)) t π i
      have hb2 : (⟨βfun o.e.g (b ∘ ⇑π) (π.symm i), βfun_lt _ _ _⟩ : Fin o.e.g.q.B) = b i := by
        ext; simp only [βfun, dif_pos (π.symm i).2, Function.comp_apply, Fin.eta]
        exact congrArg (fun x => (b x).val) (π.apply_symm_apply i)
      show cW hBK (b i) (u i) = cW hBK (bOf o.e.g (βfun o.e.g (b ∘ ⇑π)) (βfun_lt o.e.g (b ∘ ⇑π)) t
        (cvec o.e.g (βfun o.e.g (b ∘ ⇑π)) (βfun_lt o.e.g (b ∘ ⇑π)) t π i)) (u i)
      rw [hb, hb2]
    rw [hOc]
    rfl
  have iBA : NeZero o.e.g.q.qA.B := iB
  refine (fact0_route o.e.g.q.qA (by omega) hg.hnw hdom I hJ hBK
    (fun π O => (M.run O fuel s0B (loadArr (I ∘ ⇑π))).bind (GpostA M fuel O ab T []))).trans ?_
  refine (congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun π =>
    congrArg (PMF.bind _) (funext fun u => congrArg (PMF.bind _) (funext fun O =>
      e3 b π u O))))).trans ?_
  exact reorder (fun βv t u O π => XoA o (m₁ := m₁) (m₂ := m₂) fuel I ab T hBK βv t u O π)
end outer
end CombXA.OuterA
end
section
set_option autoImplicit false
namespace CombXA.HybSA
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.CallGe CombX.LoopGe CombX.BuildGe CombX.LatGe CombX.PreGe CombX.LatGe2 CombX.JunkGe CombX.JunkB CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.Real140Q CombX.CoarseGe CombX.HybPost CombX.Close140Q CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.LkB CombX.QPBranch CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.OracleD CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.GdLMass CombX.Load CombX.HybS CombXA.PostQ CombXA.OuterA OblivHTXA CombX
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
include hk hg SP S hstp hCG SC in
theorem real_closeSA {m₁ m₂ : ℕ} (fuel : ℕ) (hfuel : fuel = 1 + F100 o.e.g)
    (I : Fin o.e.g.q.n → Elem w) (hJ : DistinctKeys I)
    (ab : Trace → OblivHT.Adversary w o.e.g.q.n) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] (hBK : K * o.e.g.q.B = 2 ^ w)
    (hdom : CombX.Look.wd w o.e.g.q.dom ≠ CombX.Look.wd w o.e.g.q.domD)
    (hdD : wd w o.p.dom ≠ wd w o.e.g.q.domD)
    (hsub : ∀ r c, PO o r = some c → ∀ ri x nx, c.M.step ri = .query x nx →
      x 1 ≠ wd w o.e.g.q.domD)
    (Gd : Lat o.e.g K → Prop)
    (ht : ∀ a, Gd a → a.2.1.length = o.e.g.q.B) (hK : ∀ a, Gd a → ∀ x ∈ a.2.1, x < 2 ^ w)
    (hL : ∀ a, Gd a → ∀ j < o.e.g.q.B, Lf a.2.1 j ≤ CombX.RouteA.cntL (βfun o.e.g a.1) o.e.g.q.n j ∧
      Lf a.2.1 j ≤ o.e.g.q.μ)
    (hs : ∀ a, Gd a → a.2.1.sum = o.e.g.q.nK)
    (Qc : Lat o.e.g K → Oracle w → (Fin o.e.g.q.n → Fin o.e.g.q.B ⊕ Fin o.e.g.q.n) → R3 w → Prop)
    (hQ : ∀ a O c tr y, Qc a O c (addT tr y) ↔ Qc a O c y)
    (hG : ∀ a, Gd a → ∀ O c, InsensQ o.e.g (Qc a O c)
      (GpostA (m₁ := m₁) (m₂ := m₂) (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel
        (OcD o.e.g I hBK a O c) ab T (trAll o.e.g.q (βfun o.e.g a.1))))
    (hμ : o.e.g.q.μ < 2 ^ w)
    (hz0 : ∀ a, Gd a → ∀ π : Equiv.Perm (Fin o.e.g.q.n), ∀ x, 3 * o.e.g.q.n ≤ x →
      x < 3 * o.e.g.q.n + (cTC w o.e.g.q.n).cost →
      Zm o.e.g (mRt o.e.g.q (βfun o.e.g a.1) (loadArr (I ∘ ⇑π)) a.2.1) (o.e.g.q.ovA + x) =
        Word.zero w)
    (hZ : ∀ a, Gd a → ∀ π, Zr o.e.g (Zm o.e.g (mTJ o.e.g (βfun o.e.g a.1) I π a.2.1)))
    (hQg : ∀ a, Gd a → ∀ O π, Good140 (HP := fun O => O ∘ tagF τP bP)
        (HB := fun O => O ∘ tagF τB bB) o.e.g (βfun o.e.g a.1)
        (βfun_lt o.e.g a.1) I a.2.1 (jP := jP) (sP := sP) (jB := jB) (s := s)
        (OcD o.e.g I hBK a O (cvec o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) a.2.1 π)) π →
      GBr o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) I a.2.1
        (HB := fun O => O ∘ tagF τB bB) (lay := lay) (stp := stp)
        (Rep := Rep) (jC := jC) (sC := sC) (HC := fun O => O ∘ tagF τC bC)
        (Qc a O (cvec o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) a.2.1 π))
        (OcD o.e.g I hBK a O (cvec o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) a.2.1 π)) π
        (rB o.e.g (r140 o.e.g s0B)) (c1 o.e.g + 2 * (ccTC w o.e.g.q.n).cost + KRD o.e.g))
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
    (Sw : Lat o.e.g K → Oracle w → PMF (Option (OutcomeX w o.e.g.q.n m₁ m₂)))
    (hS : ∀ a, Gd a → ∀ O z, RA o.e.g τP bP τB bB jP sP jB s (fun a => βfun o.e.g a.1)
      (fun a => βfun_lt o.e.g a.1) I (fun a => a.2.1) (fun _ _ => s0B) (fun _ _ => c1 o.e.g)
      (fun _ _ => qR o.e.g.q.qA I) (vD o.e.g hBK) Qc
      (fun a O c => GpostA (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel
        (OcD o.e.g I hBK a O c) ab T (trAll o.e.g.q (βfun o.e.g a.1))) a O z ≤ Sw a O z) :
    Close (realExpXA m₁ m₂ (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel I ab T)
      ((Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK).bind fun a =>
        (PMF.uniformOfFintype (Oracle w)).bind fun O =>
          if Gd a then Sw a O else
          (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind fun π =>
            XoA o (m₁ := m₁) (m₂ := m₂) fuel I ab T hBK a.1 a.2.1 a.2.2 O π)
      (del140 o.e.g sP s sC m) := by
  rw [real_outerA o hk hg fuel hfuel I hJ ab T hBK hdom hdD hsub]
  exact close140S o.e.g hg I hJ (bCtl o hk) SP S hstp hCG SC
    (Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK) Gd (fun a => βfun o.e.g a.1) (fun a => βfun_lt o.e.g a.1)
    (fun a => a.2.1) ht hK hL hs (fun _ _ => s0B) (fun _ _ => c1 o.e.g)
    (fun _ _ => qR o.e.g.q.qA I) (vD o.e.g hBK) Qc hQ
    (fun a O c => GpostA (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel
      (OcD o.e.g I hBK a O c) ab T (trAll o.e.g.q (βfun o.e.g a.1)))
    hG hμ (by have := hk.hw; omega) hz0 hZ hQg TB hν htbP htb (fun _ _ _ => hb) hg.hC
    hjP hbP hmP hjB hbB hmB hjC hbC hmC hdisj (fun _ _ p => hqP p) (fun _ _ p => hqB p)
    (fun _ _ p => hqC p) Sw hS
open Classical in
include hk hg SP S hstp hCG hE he SC SPl SBl SCl SPe SBe SCe in
theorem real_closeQSA {m₁ m₂ : ℕ} (fuel : ℕ) (hfuel : fuel = 1 + F100 o.e.g)
    (I : Fin o.e.g.q.n → Elem w) (hJ : DistinctKeys I)
    (ab : Trace → OblivHT.Adversary w o.e.g.q.n) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] (hBK : K * o.e.g.q.B = 2 ^ w)
    (hdom : CombX.Look.wd w o.e.g.q.dom ≠ CombX.Look.wd w o.e.g.q.domD)
    (hdD : wd w o.p.dom ≠ wd w o.e.g.q.domD)
    (hsub : ∀ r c, PO o r = some c → ∀ ri x nx, c.M.step ri = .query x nx →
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
    (Sw Y : Lat o.e.g K → Oracle w → PMF (Option (OutcomeX w o.e.g.q.n m₁ m₂)))
    (hS : ∀ a, GdL o.e.g a → ∀ O z, RAQA o RepP Rep RepC m₁ m₂ I ab T fuel hBK τP bP τB bB jP sP jB s
      a O z ≤ Sw a O z) :
    Close (realExpXA m₁ m₂ (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel I ab T)
      ((Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK).bind fun a =>
        (PMF.uniformOfFintype (Oracle w)).bind fun O =>
          if GdL o.e.g a then Sw a O else Y a O)
      (del140 o.e.g sP s sC m + uprob fun p : (Fin o.e.g.q.n → Fin o.e.g.q.B) ×
        (Fin o.e.g.q.nK → Fin o.e.g.q.B) => ¬ GLoad o.e.g.q.μ p.1 p.2) := by
  have hw := hk.hw
  refine swapS o.e.g _ Sw _ Y _ (real_closeSA o hk hg SP S hstp hCG SC fuel hfuel I hJ ab T hBK hdom hdD hsub (GdL o.e.g)
    (fun a h => gdL_len o.e.g a h) (fun a h => gdL_lt o.e.g hg a h) (fun a h => h.2)
    (fun a h => gdL_sum o.e.g a h)
    (QcRA o RepP Rep RepC m₁ m₂ T fuel I hBK)
    (fun a O c tr y => qpA_addT o.p RepP Rep RepC _ o.e o.e.g.q.n m₁ m₂ T fuel tr y)
    (fun a _ O c => insensQ_postA (OcD o.e.g I hBK a O c) (lkOK o hk) o.e (eCtl o hk) he
      o.e.g SPl SBl SCl (hP0 _) (hB0 _) (hC0 _) hlay haP haB haC hbL hbP3 hl ab T fuel hfL hfE
      (trAll o.e.g.q (βfun o.e.g a.1)))
    hμ
    (fun a h π x hx _ => hz0_of o.e.g hg I a h π x hx)
    (fun a _ π => hZ_of o.e.g hg I a π)
    (fun a h O π hgood => qp_branchA o.e.g hg (βfun o.e.g a.1) (βfun_lt o.e.g a.1) I hJ a.2.1
      (gdL_len o.e.g a h) SP hstp hCG hE SC hw o.p (lkOK o hk) o.e rfl SPl SBl SCl SPe SBe SCe
      _ (hP0 _) (hB0 _) (hC0 _) hpbP hpSP hpbB hpSB hpB hpbC hpSC hlay haP haB haC hbL hX
      hg.hC htP htB htC hcn htbP hsP htb T fuel hfL π hgood.1 _ _)
    TB hν htbP htb hb hjP hbP hmP hjB hbB hmB hjC hbC hmC hdisj hqP hqB hqC Sw hS)
end outer
end CombXA.HybSA
end

-- ===== solution =====
open OblivRAM OblivHT OblivHT2
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins
  CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub
  CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat
  CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe
  CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG
  OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ
  CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk
  CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.HybS CombXA.PostQ OblivHTXA CombX
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
open CombXA CombXA.HybSA

variable {w : ℕ}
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
theorem solution {m₁ m₂ : ℕ} (fuel : ℕ) (hfuel : fuel = 1 + F100 o.e.g)
    (I : Fin o.e.g.q.n → Elem w) (hJ : DistinctKeys I)
    (ab : Trace → OblivHT.Adversary w o.e.g.q.n) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] (hBK : K * o.e.g.q.B = 2 ^ w)
    (hdom : CombX.Look.wd w o.e.g.q.dom ≠ CombX.Look.wd w o.e.g.q.domD)
    (hdD : wd w o.p.dom ≠ wd w o.e.g.q.domD)
    (hsub : ∀ r c, PO o r = some c → ∀ ri x nx, c.M.step ri = .query x nx →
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
    (Sw Y : Lat o.e.g K → Oracle w → PMF (Option (OutcomeX w o.e.g.q.n m₁ m₂)))
    (hS : ∀ a, GdL o.e.g a → ∀ O z, RAQA o RepP Rep RepC m₁ m₂ I ab T fuel hBK τP bP τB bB jP sP jB s
      a O z ≤ Sw a O z) :
    Close (realExpXA m₁ m₂ (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel I ab T)
      ((Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK).bind fun a =>
        (PMF.uniformOfFintype (Oracle w)).bind fun O =>
          if GdL o.e.g a then Sw a O else Y a O)
      (del140 o.e.g sP s sC m + uprob fun p : (Fin o.e.g.q.n → Fin o.e.g.q.B) ×
        (Fin o.e.g.q.nK → Fin o.e.g.q.B) => ¬ GLoad o.e.g.q.μ p.1 p.2) :=
  @CombXA.HybSA.real_closeQSA w o hk hg τP bP τB bB τC bC jP mP sP RepP StP tbP teP LTP SP jB m s L Λ iF iN act lay stp ν Z κE θ' Rep te LT S hstp cOff hCG pB cB hE he jC mC sC RepC StC tb teC LTC SC fP jP' fB m₁B fC jC' HPf teP' LTP' HBf Λ₁ iF₁ iN₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ GoodB teB LTB HCf teC' LTC' SPl SBl SCl SPe SBe SCe m₁ m₂ fuel hfuel I hJ ab T K iB iK hBK hdom hdD hsub hμ hP0 hB0 hC0 hpbP hpSP hpbB hpSB hpB hpbC hpSC hlay haP haB haC hbL hX htP htB htC hcn hsP hbP3 hl hfL hfE TB hν htbP htb hb hjP hbP hmP hjB hbB hmB hjC hbC hmC hdisj hqP hqB hqC Sw Y hS
