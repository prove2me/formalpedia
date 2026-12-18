-- Prove2me | solution 1 for DynApproxIdx.Main.static_errata_staged_output
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T09:45:01.837888+00:00
-- url     : https://prove2.me/submissions/8aebb55b-07dd-4bf4-95a4-02510aae56a5

import Definitions.hex_c2.hex_31.Def_DynApproxIdx_Main_StaticIntervalMachine
import Theorems.hex_f9.hex_99.Thm_DynApproxIdx_Main_static_errata_interval_decomposition
set_option autoImplicit false
namespace DynApproxIdx.Main.MachineLemmas

open DynBrooks

variable {w : ℕ}

theorem run_succ (P : Program) (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    run P ω c (t+1) = run P ω (step P ω c) t := by
  simp only [run]; exact Function.iterate_succ_apply _ _ _

theorem run_add_glue (P : Program) (ω : ℕ → BitVec w) (c : Config w) (m n : ℕ) :
    run P ω c (m + n) = run P ω (run P ω c n) m := by
  simp only [run]; exact Function.iterate_add_apply _ _ _ _

theorem toNat_lt (x : BitVec w) : x.toNat < 2 ^ w := x.isLt

theorem toNat_add_of_lt (x y : BitVec w) (h : x.toNat + y.toNat < 2 ^ w) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

theorem toNat_sub_of_le (x y : BitVec w) (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub]
  have hx := x.isLt
  have hy := y.isLt
  generalize 2 ^ w = M at *
  have e : M - y.toNat + x.toNat = (x.toNat - y.toNat) + M := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem toNat_umod (x y : BitVec w) : (BitVec.umod x y).toNat = x.toNat % y.toNat := by
  simp [BitVec.toNat_umod]

theorem toNat_udiv (x y : BitVec w) : (BitVec.udiv x y).toNat = x.toNat / y.toNat := by
  simp [BitVec.toNat_udiv]

theorem toNat_one (hw : 1 < 2 ^ w) : (1 : BitVec w).toNat = 1 := by
  show (BitVec.ofNat w 1).toNat = 1
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw

theorem toNat_mul_of_lt (x y : BitVec w) (h : x.toNat * y.toNat < 2 ^ w) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt h

theorem toNat_shl_one (l : BitVec w) (h : 2 ^ l.toNat < 2 ^ w) :
    ((1 : BitVec w) <<< l.toNat).toNat = 2 ^ l.toNat := by
  have hw : 1 < 2 ^ w := lt_of_le_of_lt (Nat.one_le_two_pow) h
  rw [BitVec.toNat_shiftLeft, toNat_one hw, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt h

theorem toNat_shr (x l : BitVec w) : (x >>> l.toNat).toNat = x.toNat / 2 ^ l.toNat := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem msb_sub_zero (x : BitVec w) (hx : x.toNat < 2 ^ (w-1)) (hpos : 0 < x.toNat) :
    ((0 : BitVec w) - x).msb = true := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hx; omega
    · omega⟩
  have e : ((0 : BitVec (v+1)) - x).toNat = 2 ^ (v+1) - x.toNat := by
    rw [BitVec.toNat_sub]
    change (2 ^ (v+1) - x.toNat + 0) % 2 ^ (v+1) = _
    rw [Nat.add_zero]
    apply Nat.mod_eq_of_lt
    omega
  have h2 : 2 ^ (v+1) = 2 * 2 ^ v := by ring
  simp only [Nat.add_sub_cancel] at hx
  rw [BitVec.msb_eq_decide, e]
  simp only [Nat.add_sub_cancel, decide_eq_true_eq]
  omega

theorem msb_false_of_lt (x : BitVec w) (h : x.toNat < 2 ^ (w-1)) : x.msb = false := by
  rw [BitVec.msb_eq_decide]
  simp only [decide_eq_false_iff_not, Nat.not_le]
  exact h

theorem zero_sub_zero_msb : ((0 : BitVec w) - 0).msb = false := by
  simp [BitVec.msb_eq_decide]

theorem step_straight (P : Program) (ω : ℕ → BitVec w) (c : Config w) (ins : Instr)
    (h : P[c.pc]? = some ins) (hs : IsStraight ins) :
    (step P ω c).pc = c.pc + 1 ∧ (step P ω c).mem = memStep ins c.mem := by
  cases ins <;> simp_all [IsStraight, step, memStep, Config.assign]

theorem run_straight (P : Program) (ω : ℕ → BitVec w) :
    ∀ (L : List Instr) (base : ℕ) (c : Config w), At P base L → (∀ ins ∈ L, IsStraight ins) →
      c.pc = base →
      (run P ω c L.length).pc = base + L.length ∧
      (run P ω c L.length).mem = memRun L c.mem := by
  intro L
  induction L with
  | nil => intro base c _ _ hpc; exact ⟨by simpa [run] using hpc, rfl⟩
  | cons ins L ih =>
    intro base c hAt hS hpc
    have h0 : P[c.pc]? = some ins := by
      have := hAt 0 (by simp)
      simpa [hpc] using this
    obtain ⟨hp, hm⟩ := step_straight P ω c ins h0 (hS ins (by simp))
    have hAt' : At P (base+1) L := by
      intro i hi
      have := hAt (i+1) (by simpa using Nat.succ_lt_succ hi)
      rw [show base+1+i=base+(i+1) by omega]
      simpa using this
    obtain ⟨ih1, ih2⟩ := ih (base+1) (step P ω c) hAt' (fun x hx => hS x (by simp [hx])) (by rw [hp, hpc])
    rw [List.length_cons, run_succ]
    refine ⟨by rw [ih1]; omega, ?_⟩
    rw [ih2, hm]; rfl

theorem val_update_self (m : ℕ → BitVec w) (a : ℕ) (v : BitVec w) :
    (Function.update m a v) a = v := by simp

theorem val_update_ne (m : ℕ → BitVec w) {a b : ℕ} (v : BitVec w) (h : b ≠ a) :
    (Function.update m a v) b = m b := by simp [Function.update_apply, h]

theorem step_bltz_taken (P : Program) (ω : ℕ → BitVec w) (c : Config w) {i l : ℕ}
    (h : P[c.pc]? = some (Instr.bltz i l)) (hm : (c.mem i).msb = true) :
    (step P ω c).pc = l ∧ (step P ω c).mem = c.mem := by
  simp [step, h, hm]

theorem step_bltz_fall (P : Program) (ω : ℕ → BitVec w) (c : Config w) {i l : ℕ}
    (h : P[c.pc]? = some (Instr.bltz i l)) (hm : (c.mem i).msb = false) :
    (step P ω c).pc = c.pc + 1 ∧ (step P ω c).mem = c.mem := by
  simp [step, h, hm]

end DynApproxIdx.Main.MachineLemmas
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native

open DynBrooks (Config Instr feed)
open DynApproxIdx.Main.ErrataDivergence (Word lcp)

section Machine

variable {w : ℕ}

theorem run_zero (P : OracleProgram) (corpus : Corpus) (x : Config w) :
    run P corpus x 0 = x := rfl

theorem run_succ_apply (P : OracleProgram) (corpus : Corpus) (x : Config w) (t : ℕ) :
    run P corpus x (t+1) = run P corpus (step P corpus x) t := by
  simp only [run]; exact Function.iterate_succ_apply _ _ _

theorem run_add (P : OracleProgram) (corpus : Corpus) (x : Config w) (m n : ℕ) :
    run P corpus x (m + n) = run P corpus (run P corpus x n) m := by
  simp only [run]; exact Function.iterate_add_apply _ _ _ _

theorem underlying_get (P : OracleProgram) (n : ℕ) (i : Instr)
    (h : P[n]? = some (.word i)) : (P.map underlying)[n]? = some i := by
  simp [List.getElem?_map, h, underlying]

theorem step_word (P : OracleProgram) (corpus : Corpus) (x : Config w) (i : Instr)
    (h : P[x.pc]? = some (.word i)) :
    step P corpus x = DynBrooks.step (P.map underlying) (fun _ => 0) x := by
  simp [step, h]

theorem run_eq_dyn (P : OracleProgram) (corpus : Corpus) :
    ∀ (t : ℕ) (x : Config w),
      (∀ j < t, IsWordAt P (run P corpus x j).pc) →
      run P corpus x t = DynBrooks.run (P.map underlying) (fun _ => 0) x t := by
  intro t
  induction t with
  | zero => intro x _; rfl
  | succ t ih =>
    intro x hw
    obtain ⟨i, hi⟩ : IsWordAt P x.pc := by simpa [run] using hw 0 (Nat.succ_pos t)
    have hs := step_word P corpus x i hi
    have hw' : ∀ j < t, IsWordAt P (run P corpus (step P corpus x) j).pc := by
      intro j hj
      have := hw (j+1) (by omega)
      rwa [run_succ_apply] at this
    rw [run_succ_apply, ih _ hw', hs]
    simp only [DynBrooks.run]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem toNat_ofNat_of_lt {n : ℕ} (h : n < 2^w) : (BitVec.ofNat w n).toNat = n := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem mem_le_sum : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ l.sum
  | [], a, h => by simp at h
  | b :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := mem_le_sum l a h
      simp; omega

theorem wordAt_length_le {N alphabet : ℕ} {corpus : Corpus} {db : Dictionary}
    (hv : Valid N alphabet corpus db) (h : ℕ) : (wordAt corpus h).length ≤ N := by
  obtain ⟨_, hsum, _⟩ := hv
  unfold wordAt
  by_cases hh : h < corpus.size
  · have hmem : (corpus[h]?.getD []).length ∈ corpus.toList.map List.length := by
      simp only [Array.getElem?_eq_getElem hh, Option.getD_some]
      exact List.mem_map.mpr ⟨corpus[h], by simp, rfl⟩
    exact le_trans (mem_le_sum _ _ hmem) hsum
  · simp [Array.getElem?_eq_none (by omega : corpus.size ≤ h)]

theorem width_fit {d N a w : ℕ} (hd : 1 ≤ d) (hw : d * Nat.clog 2 (N+a+3) ≤ w) :
    N + a + 3 ≤ 2^w := by
  have h1 : Nat.clog 2 (N+a+3) ≤ w := le_trans (Nat.le_mul_of_pos_left _ hd) hw
  calc N + a + 3 ≤ 2 ^ Nat.clog 2 (N+a+3) := Nat.le_pow_clog (by norm_num) _
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) h1

theorem assign_pc (x : Config w) (a : ℕ) (v : BitVec w) : (x.assign a v).pc = x.pc + 1 := rfl

theorem assign_mem_self (x : Config w) (a : ℕ) (v : BitVec w) : (x.assign a v).mem a = v := by
  simp [DynBrooks.Config.assign]

theorem assign_mem_ne (x : Config w) (a b : ℕ) (v : BitVec w) (h : b ≠ a) :
    (x.assign a v).mem b = x.mem b := by
  simp [DynBrooks.Config.assign, Function.update, h]

theorem step_read (P : OracleProgram) (corpus : Corpus) (x : Config w) (r v : ℕ) (rest : List ℕ)
    (h : P[x.pc]? = some (.word (.read r))) (hin : x.input = v :: rest) :
    step P corpus x = { x.assign r (BitVec.ofNat w v) with input := rest } := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying, hin]

theorem step_length (P : OracleProgram) (corpus : Corpus) (x : Config w) (d hd : ℕ)
    (h : P[x.pc]? = some (.length d hd)) :
    step P corpus x = x.assign d (BitVec.ofNat w (wordAt corpus (x.mem hd).toNat).length) := by
  simp [step, h]

theorem step_letter (P : OracleProgram) (corpus : Corpus) (x : Config w) (d hd off : ℕ)
    (h : P[x.pc]? = some (.letter d hd off)) :
    step P corpus x = x.assign d
      (BitVec.ofNat w ((wordAt corpus (x.mem hd).toNat)[(x.mem off).toNat]?.getD 0)) := by
  simp [step, h]

theorem step_lce (P : OracleProgram) (corpus : Corpus) (x : Config w) (d h1 i1 h2 i2 : ℕ)
    (h : P[x.pc]? = some (.lce d h1 i1 h2 i2)) :
    step P corpus x = x.assign d
      (BitVec.ofNat w (lcp ((wordAt corpus (x.mem h1).toNat).drop (x.mem i1).toNat)
        ((wordAt corpus (x.mem h2).toNat).drop (x.mem i2).toNat))) := by
  simp [step, h]

theorem lcp_le_right (s t : Word) : lcp s t ≤ t.length := by
  induction s generalizing t with
  | nil => simp [lcp]
  | cons x xs ih =>
    cases t with
    | nil => simp [lcp]
    | cons y ys =>
      have := ih ys
      rw [lcp, List.length_cons]
      split <;> omega

theorem lce_value (P : OracleProgram) (corpus : Corpus) (x : Config w) (d h1 i1 h2 i2 : ℕ)
    (h : P[x.pc]? = some (.lce d h1 i1 h2 i2))
    (fit : (wordAt corpus (x.mem h2).toNat).length < 2^w) :
    ((step P corpus x).mem d).toNat =
      lcp ((wordAt corpus (x.mem h1).toNat).drop (x.mem i1).toNat)
        ((wordAt corpus (x.mem h2).toNat).drop (x.mem i2).toNat) := by
  rw [step_lce P corpus x d h1 i1 h2 i2 h, assign_mem_self]
  apply toNat_ofNat_of_lt
  refine lt_of_le_of_lt (lcp_le_right _ _) (lt_of_le_of_lt ?_ fit)
  simp

theorem length_value (P : OracleProgram) (corpus : Corpus) (x : Config w) (d hd : ℕ)
    (h : P[x.pc]? = some (.length d hd))
    (fit : (wordAt corpus (x.mem hd).toNat).length < 2^w) :
    ((step P corpus x).mem d).toNat = (wordAt corpus (x.mem hd).toNat).length := by
  rw [step_length P corpus x d hd h, assign_mem_self]
  exact toNat_ofNat_of_lt fit

theorem Frame.refl (x : Config w) (W : Set ℕ) : Frame x x W := fun _ _ => rfl

theorem Frame.mono {x y : Config w} {W V : Set ℕ} (h : Frame x y W) (hWV : W ⊆ V) :
    Frame x y V := fun j hj => h j (fun hjW => hj (hWV hjW))

theorem Frame.trans {x y z : Config w} {W V : Set ℕ} (h1 : Frame x y W) (h2 : Frame y z V) :
    Frame x z (W ∪ V) := by
  intro j hj
  rw [h2 j (fun h => hj (Or.inr h)), h1 j (fun h => hj (Or.inl h))]

theorem frame_assign (x : Config w) (a : ℕ) (v : BitVec w) : Frame x (x.assign a v) {a} := by
  intro j hj
  exact assign_mem_ne x a j v (by simpa using hj)

theorem usedCells_assign_le (x : Config w) (a : ℕ) (v : BitVec w) :
    usedCells (x.assign a v) ≤ usedCells x + 1 := by
  unfold usedCells
  have hsub : {j | (x.assign a v).mem j ≠ 0} ⊆ insert a {j | x.mem j ≠ 0} := by
    intro j hj
    by_cases hja : j = a
    · exact Or.inl hja
    · right
      simpa [DynBrooks.Config.assign, Function.update, hja] using hj
  have h1 : ({j | (x.assign a v).mem j ≠ 0} : Set ℕ).encard ≤
      (insert a {j | x.mem j ≠ 0} : Set ℕ).encard := by
    first
      | exact Set.encard_le_encard hsub
      | exact Set.encard_mono hsub
      | exact Set.encard_le_card hsub
  exact h1.trans (Set.encard_insert_le _ _)

theorem usedCells_le_of_frame {x y : Config w} {W : Set ℕ} (h : Frame x y W) :
    usedCells y ≤ usedCells x + W.encard := by
  unfold usedCells
  have hsub : {j | y.mem j ≠ 0} ⊆ {j | x.mem j ≠ 0} ∪ W := by
    intro j hj
    by_cases hjW : j ∈ W
    · exact Or.inr hjW
    · left
      have := h j hjW
      simpa [this] using hj
  have h1 : ({j | y.mem j ≠ 0} : Set ℕ).encard ≤ ({j | x.mem j ≠ 0} ∪ W : Set ℕ).encard := by
    first
      | exact Set.encard_le_encard hsub
      | exact Set.encard_mono hsub
      | exact Set.encard_le_card hsub
  exact h1.trans (Set.encard_union_le _ _)

theorem usedCells_low_slack {x z : Config w} (h : ∀ j ≥ 128, x.mem j = z.mem j) :
    usedCells x ≤ usedCells z + 128 := by
  have hf : Frame z x (Set.Iio 128) := by
    intro j hj
    exact h j (by simpa using hj)
  have := usedCells_le_of_frame hf
  have hcard : (Set.Iio 128 : Set ℕ).encard = 128 := by
    have : (Set.Iio 128 : Set ℕ) = ((Finset.range 128 : Finset ℕ) : Set ℕ) := by
      ext j; simp
    rw [this, Set.encard_coe_eq_coe_finsetCard]
    simp
  rwa [hcard] at this

theorem leReal_of_le_nat {x : ℕ∞} {n : ℕ} {S : ℝ} (hx : x ≤ n) (hS : (n : ℝ) ≤ S) :
    LeReal x S := by
  have hne : x ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top n) hx
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  refine ⟨m, hm.symm, ?_⟩
  have hmn : m ≤ n := by
    rw [← hm] at hx
    exact_mod_cast hx
  exact le_trans (by exact_mod_cast hmn) hS

theorem not_completed_of_noRead {P : OracleProgram} {x : Config w} (h : NoRead P x.pc) :
    ¬ Completed P x := fun hc => by
  obtain ⟨_, r, hr⟩ := hc
  exact h r hr

theorem not_completed_of_input_ne {P : OracleProgram} {x : Config w} (h : x.input ≠ []) :
    ¬ Completed P x := fun hc => h hc.1

theorem Silent.add {P : OracleProgram} {corpus : Corpus} {x : Config w} {m n : ℕ}
    (hm : Silent P corpus x m) (hn : Silent P corpus (run P corpus x m) n) :
    Silent P corpus x (m + n) := by
  intro j hj
  by_cases hjm : j < m
  · exact hm j hjm
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + m := ⟨j - m, by omega⟩
    rw [run_add]
    exact hn j' (by omega)

theorem read_state (P : OracleProgram) (corpus : Corpus) (start : Config w) (R r h : ℕ)
    (hR : P[R]? = some (.word (.read r))) (hpc : start.pc = R) (hin : start.input = [h])
    (hfit : h < 2^w) :
    (step P corpus start).pc = R + 1 ∧ (step P corpus start).input = [] ∧
    (step P corpus start).output = start.output ∧
    ((step P corpus start).mem r).toNat = h ∧
    (∀ j, j ≠ r → (step P corpus start).mem j = start.mem j) := by
  have hR' : P[start.pc]? = some (.word (.read r)) := by rw [hpc]; exact hR
  rw [step_read P corpus start r h [] hR' hin]
  refine ⟨by simp [DynBrooks.Config.assign, hpc], rfl, rfl, ?_, ?_⟩
  · simp [DynBrooks.Config.assign]
    exact toNat_ofNat_of_lt hfit
  · intro j hj
    simp [DynBrooks.Config.assign, Function.update, hj]

theorem completesAt_loop (P : OracleProgram) (corpus : Corpus) (start : Config w)
    (R r h t0 : ℕ)
    (hR : P[R]? = some (.word (.read r))) (hin : start.input = [h])
    (hsil : Silent P corpus (step P corpus start) t0)
    (hpc' : (run P corpus (step P corpus start) t0).pc = R)
    (hin' : (run P corpus (step P corpus start) t0).input = []) :
    CompletesAt P corpus start (t0 + 1) := by
  refine ⟨?_, ?_⟩
  · rw [run_succ_apply]
    exact ⟨hin', r, by rw [hpc']; exact hR⟩
  · intro j hj
    cases j with
    | zero =>
      apply not_completed_of_input_ne
      simp [run_zero, hin]
    | succ j =>
      rw [run_succ_apply]
      exact hsil j (by omega)

end Machine

end DynApproxIdx.Main.StaticErrataOracleIndex.Native

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native

open DynApproxIdx.Main.ErrataDivergence (Word lcp)

namespace Layout

theorem table_disjoint_hdr (ly : Layout) :
    Disjoint (Set.Ico tableLo ly.tableHi) (Set.Ico ly.hdrLo ly.hdrHi) := by
  rw [Set.disjoint_left]; intro a ha hb
  simp only [Set.mem_Ico, hdrLo] at ha hb; omega

theorem hdr_disjoint_idx (ly : Layout) :
    Disjoint (Set.Ico ly.hdrLo ly.hdrHi) (Set.Ico ly.idxLo ly.idxHi) := by
  rw [Set.disjoint_left]; intro a ha hb
  simp only [Set.mem_Ico, idxLo] at ha hb; omega

theorem idx_disjoint_scr (ly : Layout) :
    Disjoint (Set.Ico ly.idxLo ly.idxHi) (Set.Ico ly.scrLo ly.scrHi) := by
  rw [Set.disjoint_left]; intro a ha hb
  simp only [Set.mem_Ico, scrLo] at ha hb; omega

theorem persistent_disjoint_scratch (ly : Layout) : Disjoint ly.persistent ly.scratch := by
  rw [Set.disjoint_left]; intro a ha hb
  simp only [persistent, scratch, Set.mem_Ico, scrLo] at ha hb; omega

theorem cell128_not_scratch (ly : Layout) : (128 : ℕ) ∉ ly.scratch := by
  intro h
  simp only [scratch, Set.mem_Ico, scrLo, idxHi, idxLo, hdrHi, hdrLo, tableHi] at h
  omega

theorem low_not_scratch (ly : Layout) {j : ℕ} (hj : j < 128) : j ∉ ly.scratch := by
  simp only [scratch, Set.mem_Ico, scrLo, idxHi, idxLo, hdrHi, hdrLo, tableHi]; omega

theorem Fits.lt {ly : Layout} {w : ℕ} (h : ly.Fits w) {a : ℕ} (ha : a < ly.scrHi) : a < 2^w :=
  lt_trans ha h

end Layout

theorem HdrField.off_lt (f : HdrField) : f.off < hdrSize := by
  cases f <;> simp [HdrField.off, hdrSize]

theorem HdrField.off_injective : Function.Injective HdrField.off := by
  intro a b h
  cases a <;> cases b <;> simp_all [HdrField.off]

theorem Layout.cell_mem_hdr (ly : Layout) (hh : ly.hdr = hdrSize) (f : HdrField) :
    ly.hdrLo ≤ ly.cell f ∧ ly.cell f < ly.hdrHi := by
  have := f.off_lt
  simp only [Layout.cell, Layout.hdrHi, hh]; omega

theorem Layout.cell_ge_129 (ly : Layout) (f : HdrField) : 129 ≤ ly.cell f := by
  simp only [Layout.cell, Layout.hdrLo, Layout.tableHi]; omega

theorem Layout.cell_ne_table (ly : Layout) (f : HdrField) {j : ℕ} (hj : j < ly.L) :
    ly.cell f ≠ 129 + j := by
  simp only [Layout.cell, Layout.hdrLo, Layout.tableHi]; omega

theorem Layout.cell_injective (ly : Layout) {f g : HdrField} (h : ly.cell f = ly.cell g) :
    f = g := by
  apply HdrField.off_injective
  simpa [Layout.cell] using h

theorem lcp_take : ∀ (s t : Word) (n : ℕ), lcp (s.take n) t = min n (lcp s t)
  | [], t, n => by simp [lcp]
  | x :: xs, [], n => by cases n <;> simp [lcp]
  | x :: xs, y :: ys, 0 => by simp [lcp]
  | x :: xs, y :: ys, n + 1 => by
    by_cases h : x = y
    · simp [lcp, h, lcp_take xs ys n] <;> omega
    · simp [lcp, h]

theorem lcp_refWord (corpus : Corpus) (hr len : ℕ) (p : Word) :
    lcp (refWord corpus hr len) p = min len (lcp (wordAt corpus hr) p) :=
  lcp_take _ _ _

theorem refWord_length_le (corpus : Corpus) (hr len : ℕ) :
    (refWord corpus hr len).length ≤ (wordAt corpus hr).length := by
  simp [refWord]

end DynApproxIdx.Main.StaticErrataOracleIndex.Native

namespace DynApproxIdx.Main.MajorityReference
open DynApproxIdx.Main.ErrataDivergence (Word lcp)

theorem choose_spec {keys : List Word} {c : ℕ} (h : choose keys = some c) :
    keys.length < 2 * (child c keys).length := by
  have := List.find?_some h
  simpa using this

theorem mem_child {c : ℕ} {keys : List Word} {v : Word} (h : v ∈ child c keys) :
    (c :: v) ∈ keys := by
  unfold child at h
  rw [List.mem_filterMap] at h
  obtain ⟨w, hw, hv⟩ := h
  cases w with
  | nil => simp at hv
  | cons x xs =>
    by_cases hc : c = x
    · simp [hc] at hv
      subst hv
      subst hc
      exact hw
    · simp [hc] at hv

theorem path_prefix (f : ℕ) : ∀ (keys : List Word), keys ≠ [] →
    ∃ v ∈ keys, path f keys <+: v := by
  induction f with
  | zero =>
    intro keys hk
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil keys hk
    exact ⟨v, hv, by simp [path]⟩
  | succ f ih =>
    intro keys hk
    cases hc : choose keys with
    | none =>
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil keys hk
      exact ⟨v, hv, by simp [path, hc]⟩
    | some c =>
      have hlen := choose_spec hc
      have hne : child c keys ≠ [] := by
        intro h0; rw [h0] at hlen; simp at hlen
      obtain ⟨v, hv, hpre⟩ := ih (child c keys) hne
      refine ⟨c :: v, mem_child hv, ?_⟩
      simpa [path, hc] using hpre

theorem heavy_prefix {keys : List Word} (hk : keys ≠ []) :
    ∃ v ∈ keys, heavy keys <+: v := path_prefix _ keys hk

end DynApproxIdx.Main.MajorityReference

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native

open DynBrooks (Config Instr feed)
open DynApproxIdx.Main.ErrataDivergence (Word lcp)

section Assembly

variable {w : ℕ}

theorem terminalTable_length (x : Config w) :
    (terminalTable x).length = (x.mem 128).toNat := by
  simp [terminalTable]

theorem terminalTable_eq_of_agree {x y : Config w} (h : ∀ j ≥ 128, x.mem j = y.mem j) :
    terminalTable x = terminalTable y := by
  simp only [terminalTable, h 128 le_rfl]
  exact List.map_congr_left (fun j _ => by simp only [h (129 + j) (by omega)])

theorem layerQuery_of_body (r : Word) (P : OracleProgram) (corpus : Corpus) (db : Dictionary)
    (k : ℕ) (edit : Bool) (ready : Config w) (R rg : ℕ) (S B : ℝ)
    (hR : P[R]? = some (.word (.read rg))) (hrg : rg < 128) (hpc : ready.pc = R)
    (hfit : corpus.size < 2^w)
    (n : ℕ) (hn : usedCells ready ≤ n) (hS : (n : ℝ) + 128 ≤ S)
    (hbody : BodySpec r P corpus db k edit ready R rg S B) :
    LayerQuery r P corpus db k edit ready S B := by
  unfold LayerQuery
  intro h hh x hx hin hmem
  intro start
  have hstart_pc : start.pc = R := hx.trans hpc
  have hin_start : start.input = [h] := rfl
  have hfit_h : h < 2^w := lt_trans hh hfit
  obtain ⟨hpc1, hin1, hout1, hh1, hmem1⟩ :=
    read_state P corpus start R rg h hR hstart_pc hin_start hfit_h
  have hmem_start : ∀ j ≥ 128, start.mem j = ready.mem j := fun j hj => hmem j hj
  obtain ⟨t, ranges, hsil, ht, hlen, hused, hpcT, hinT, houtT, hmemT, hlay⟩ :=
    hbody h hh (step P corpus start) hpc1 hin1 hh1
      (fun j hj => (hmem1 j (by omega)).trans (hmem_start j hj))
  refine ⟨t + 1, ranges,
    completesAt_loop P corpus start R rg h t hR hin_start hsil hpcT hinT, ht, hlen, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero =>
      have h0 := usedCells_low_slack (x := start) (z := ready) hmem_start
      refine leReal_of_le_nat (n := n + 128) ?_ ?_
      · push_cast
        exact le_trans h0 (add_le_add_left hn _)
      · push_cast; exact hS
    | succ j =>
      rw [run_succ_apply]
      exact hused j (by omega)
  · intro y
    have hy : y = run P corpus (step P corpus start) t := run_succ_apply P corpus start t
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hy, hpcT, hpc]
    · rw [hy, houtT, hout1] <;> rfl
    · intro j hj; rw [hy]; exact hmemT j hj
    · exact hlay

theorem layerProgram_of_build_body (P : OracleProgram) (c A : ℝ) (e d R rg : ℕ)
    (hc : 1 ≤ c) (hA : 0 < A) (hd : 1 ≤ d)
    (hR : P[R]? = some (.word (.read rg))) (hrg : rg < 128)
    (build : ∀ (N alphabet k : ℕ) (edit : Bool) (corpus : Corpus) (db : Dictionary),
      2 ≤ N → k ≤ Nat.log 2 N → Valid N alphabet corpus db →
      ∀ w : ℕ, d * Nat.clog 2 (N+alphabet+3) ≤ w →
      let L := Real.logb 2 N
      let B := A * PairedResources.F c L k * L^e
      let S := (db.length+1 : ℕ) * B
      let init := initConfig w (buildInput N k edit db)
      ∃ t, Silent P corpus init t ∧ (run P corpus init t).pc = R ∧
        (run P corpus init t).input = [] ∧ (t : ℝ) ≤ S ∧
        (∀ j ≤ t, LeReal (usedCells (run P corpus init j)) S) ∧
        (run P corpus init t).output = [] ∧
        (∀ id ∈ terminalTable (run P corpus init t), ∃ h, (id,h) ∈ db) ∧
        (∀ id, ((terminalRanks (terminalTable (run P corpus init t)) id).length : ℝ) ≤ B) ∧
        (∃ n : ℕ, usedCells (run P corpus init t) ≤ n ∧ (n : ℝ) + 128 ≤ S) ∧
        ∃ r : Word, BodySpec r P corpus db k edit (run P corpus init t) R rg S B) :
    LayerProgram P c A e d := by
  unfold LayerProgram
  refine ⟨hc, hA, hd, ?_⟩
  intro N alphabet k edit corpus db hN hk hv w hw
  intro L B S init
  obtain ⟨t, hsil, hpc, hin, ht, hused, hout, hids, hper, ⟨n, hn, hS⟩, r, hbody⟩ :=
    build N alphabet k edit corpus db hN hk hv w hw
  have hw' := width_fit (a := alphabet) (N := N) hd hw
  have hsz : corpus.size < 2^w := by
    have := hv.1
    omega
  refine ⟨t, ⟨⟨hin, rg, by rw [hpc]; exact hR⟩, hsil⟩, ht, hused, ?_⟩
  intro ready
  exact ⟨hout, hids, hper, r,
    layerQuery_of_body r P corpus db k edit ready R rg S B hR hrg hpc hsz n hn hS hbody⟩

end Assembly

end DynApproxIdx.Main.StaticErrataOracleIndex.Native

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native

open DynBrooks (Config Instr feed)
open PairedStaticRectangles (Interval selected select In)

section Emit

variable {w : ℕ}

theorem s4b_encode_nil : encode [] = [] := by simp [encode]

theorem s4b_encode_cons (q : Interval) (rs : List Interval) :
    encode (q :: rs) = q.1 :: q.2 :: encode rs := by simp [encode]

theorem s4b_encode_append (a b : List Interval) : encode (a ++ b) = encode a ++ encode b := by
  simp [encode]

theorem s4b_encode_length (rs : List Interval) : (encode rs).length = 2 * rs.length := by
  induction rs with
  | nil => simp [encode]
  | cons q rs ih => rw [s4b_encode_cons]; simp only [List.length_cons]; omega

theorem s4b_decode_encode (rs : List Interval) : s4b_decode (encode rs) = rs := by
  induction rs with
  | nil => simp [encode, s4b_decode]
  | cons q rs ih => rw [s4b_encode_cons, s4b_decode, ih]

theorem s4b_step_sub (P : OracleProgram) (corpus : Corpus) (x : Config w) (i j k : ℕ)
    (h : P[x.pc]? = some (.word (.sub i j k))) :
    step P corpus x = x.assign i (x.mem j - x.mem k) := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]

theorem s4b_step_add (P : OracleProgram) (corpus : Corpus) (x : Config w) (i j k : ℕ)
    (h : P[x.pc]? = some (.word (.add i j k))) :
    step P corpus x = x.assign i (x.mem j + x.mem k) := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]

theorem s4b_step_load (P : OracleProgram) (corpus : Corpus) (x : Config w) (i j : ℕ)
    (h : P[x.pc]? = some (.word (.load i j))) :
    step P corpus x = x.assign i (x.mem (x.mem j).toNat) := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]

theorem s4b_step_jmp (P : OracleProgram) (corpus : Corpus) (x : Config w) (l : ℕ)
    (h : P[x.pc]? = some (.word (.jmp l))) :
    step P corpus x = { x with pc := l } := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]

theorem s4b_step_bltz_taken (P : OracleProgram) (corpus : Corpus) (x : Config w) (i l : ℕ)
    (h : P[x.pc]? = some (.word (.bltz i l))) (hm : (x.mem i).msb = true) :
    step P corpus x = { x with pc := l } := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying, hm]

theorem s4b_step_bltz_fall (P : OracleProgram) (corpus : Corpus) (x : Config w) (i l : ℕ)
    (h : P[x.pc]? = some (.word (.bltz i l))) (hm : (x.mem i).msb = false) :
    step P corpus x = { x with pc := x.pc + 1 } := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying, hm]

theorem s4b_step_write (P : OracleProgram) (corpus : Corpus) (x : Config w) (i : ℕ)
    (h : P[x.pc]? = some (.word (.write i))) :
    step P corpus x = { x with pc := x.pc + 1, output := x.output ++ [(x.mem i).toNat] } := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]

theorem s4b_run_succ' (P : OracleProgram) (corpus : Corpus) (x : Config w) (t : ℕ) :
    run P corpus x (t + 1) = step P corpus (run P corpus x t) := by
  simp only [run]; exact Function.iterate_succ_apply' _ _ _

theorem s4b_not_completed_at (P : OracleProgram) (z : Config w) (i : Instr)
    (hz : P[z.pc]? = some (.word i)) (hi : ∀ r, i ≠ .read r) : ¬ Completed P z := by
  rintro ⟨_, r, hr⟩
  rw [hz] at hr
  simp only [Option.some.injEq, Instruction.word.injEq] at hr
  exact hi r hr

theorem s4b_assign_fields (x : Config w) (a : ℕ) (v : BitVec w) :
    (x.assign a v).pc = x.pc + 1 ∧ (x.assign a v).input = x.input ∧
    (x.assign a v).output = x.output ∧ (x.assign a v).mem a = v ∧
    ∀ j, j ≠ a → (x.assign a v).mem j = x.mem j :=
  ⟨rfl, rfl, rfl, assign_mem_self x a v, fun j hj => assign_mem_ne x a j v hj⟩

theorem s4b_emit_pair (P : OracleProgram) (corpus : Corpus) (x : Config w) (a b : ℕ)
    (ha : P[x.pc]? = some (.word (.write a))) (hb : P[x.pc + 1]? = some (.word (.write b))) :
    (run P corpus x 2).pc = x.pc + 2 ∧ (run P corpus x 2).mem = x.mem ∧
    (run P corpus x 2).input = x.input ∧
    (run P corpus x 2).output = x.output ++ [(x.mem a).toNat, (x.mem b).toNat] ∧
    Silent P corpus x 2 := by
  have e1 := s4b_step_write P corpus x a ha
  have hb' : P[(step P corpus x).pc]? = some (.word (.write b)) := by
    rw [e1]; exact hb
  have e2 := s4b_step_write P corpus (step P corpus x) b hb'
  have hrun : run P corpus x 2 = step P corpus (step P corpus x) := rfl
  rw [hrun, e2, e1]
  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
  intro j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact s4b_not_completed_at P x _ ha (fun r h => by cases h)
  · show ¬ Completed P (step P corpus x)
    exact s4b_not_completed_at P _ _ hb' (fun r h => by cases h)

theorem s4b_emit_pair_encode (x : Config w) (q : Interval) (a b : ℕ) (out : List ℕ)
    (hout : out = x.output ++ [(x.mem a).toNat, (x.mem b).toNat])
    (h1 : (x.mem a).toNat = q.1) (h2 : (x.mem b).toNat = q.2) :
    out = x.output ++ encode [q] := by
  rw [hout, h1, h2]; simp [encode]

theorem s4b_readArray_of_arrayAt (m : ℕ → BitVec w) (a : ℕ) (rs : List Interval)
    (h : s4b_ArrayAt m a rs) : s4b_readArray m a rs.length = rs := by
  apply List.ext_getElem
  · simp [s4b_readArray]
  · intro i hi1 hi2
    have := h i hi2
    simp [s4b_readArray, this.1, this.2]

theorem s4b_pow_half {w : ℕ} (hw : 1 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; ring

theorem s4b_msb_sub_lt (a b : BitVec w) (hw : 1 ≤ w) (hab : a.toNat < b.toNat)
    (hb : b.toNat < 2 ^ (w - 1)) : (a - b).msb = true := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have h2 : 2 ^ (v + 1) = 2 * 2 ^ v := by ring
  have ha := a.isLt
  simp only [Nat.add_sub_cancel] at hb
  have e : (a - b).toNat = 2 ^ (v + 1) - b.toNat + a.toNat := by
    rw [BitVec.toNat_sub]
    apply Nat.mod_eq_of_lt
    omega
  rw [BitVec.msb_eq_decide, e]
  simp only [Nat.add_sub_cancel, decide_eq_true_eq]
  omega

theorem s4b_msb_sub_ge (a b : BitVec w) (hba : b.toNat ≤ a.toNat)
    (ha : a.toNat < 2 ^ (w - 1)) : (a - b).msb = false := by
  apply MachineLemmas.msb_false_of_lt
  rw [MachineLemmas.toNat_sub_of_le a b hba]
  omega

theorem s4b_iter (P : OracleProgram) (corpus : Corpus) (x : Config w) (b exit : ℕ)
    (hP : s4b_At P b exit) (hpc : x.pc = b) (hw : 2 ≤ w)
    (p e : ℕ) (hp : (x.mem 1).toNat = p) (he : (x.mem 2).toNat = e)
    (hpe : p < e) (heh : e < 2 ^ (w - 1)) (hp8 : 8 < p)
    (hone : (x.mem 7).toNat = 1) (htwo : (x.mem 8).toNat = 2) :
    (run P corpus x 9).pc = b ∧ (run P corpus x 9).input = x.input ∧
    (run P corpus x 9).output = x.output ++ [(x.mem p).toNat, (x.mem (p + 1)).toNat] ∧
    ((run P corpus x 9).mem 1).toNat = p + 2 ∧
    (∀ j, j ≠ 1 → j ≠ 3 → j ≠ 4 → j ≠ 5 → j ≠ 6 → (run P corpus x 9).mem j = x.mem j) ∧
    (∀ j ≤ 9, ∀ a, 128 ≤ a → (run P corpus x j).mem a = x.mem a) ∧
    Silent P corpus x 9 := by
  have hhalf : 2 ^ w = 2 * 2 ^ (w - 1) := s4b_pow_half (by omega)
  have hw2 : 2 ≤ 2 ^ (w - 1) := by
    have : 1 ≤ w - 1 := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) this
  have hlt : p + 2 < 2 ^ w := by omega
  have i0 : P[b]? = some (.word (.sub 3 1 2)) := by
    simpa [s4b_loop] using hP 0 (by simp [s4b_loop])
  have i1 : P[b + 1]? = some (.word (.bltz 3 (b + 3))) := by
    simpa [s4b_loop] using hP 1 (by simp [s4b_loop])
  have i3 : P[b + 3]? = some (.word (.load 4 1)) := by
    simpa [s4b_loop] using hP 3 (by simp [s4b_loop])
  have i4 : P[b + 4]? = some (.word (.add 6 1 7)) := by
    simpa [s4b_loop] using hP 4 (by simp [s4b_loop])
  have i5 : P[b + 5]? = some (.word (.load 5 6)) := by
    simpa [s4b_loop] using hP 5 (by simp [s4b_loop])
  have i6 : P[b + 6]? = some (.word (.write 4)) := by
    simpa [s4b_loop] using hP 6 (by simp [s4b_loop])
  have i7 : P[b + 7]? = some (.word (.write 5)) := by
    simpa [s4b_loop] using hP 7 (by simp [s4b_loop])
  have i8 : P[b + 8]? = some (.word (.add 1 1 8)) := by
    simpa [s4b_loop] using hP 8 (by simp [s4b_loop])
  have i9 : P[b + 9]? = some (.word (.jmp b)) := by
    simpa [s4b_loop] using hP 9 (by simp [s4b_loop])

  have e0 := s4b_step_sub P corpus x 3 1 2 (by rw [hpc]; exact i0)
  obtain ⟨z1, hz1⟩ : ∃ z, step P corpus x = z := ⟨_, rfl⟩
  rw [hz1] at e0
  obtain ⟨c1p, c1i, c1o, c1m, c1n⟩ := s4b_assign_fields x 3 (x.mem 1 - x.mem 2)
  rw [← e0] at c1p c1i c1o c1m c1n
  have hmsb : (z1.mem 3).msb = true := by
    rw [c1m]; exact s4b_msb_sub_lt _ _ (by omega) (by omega) (by omega)

  have e1 := s4b_step_bltz_taken P corpus z1 3 (b + 3) (by rw [c1p, hpc]; exact i1) hmsb
  obtain ⟨z2, hz2⟩ : ∃ z, step P corpus z1 = z := ⟨_, rfl⟩
  rw [hz2] at e1
  have c2p : z2.pc = b + 3 := by rw [e1]
  have c2i : z2.input = z1.input := by rw [e1]
  have c2o : z2.output = z1.output := by rw [e1]
  have c2m : z2.mem = z1.mem := by rw [e1]

  have e2 := s4b_step_load P corpus z2 4 1 (by rw [c2p]; exact i3)
  obtain ⟨z3, hz3⟩ : ∃ z, step P corpus z2 = z := ⟨_, rfl⟩
  rw [hz3] at e2
  obtain ⟨c3p, c3i, c3o, c3m, c3n⟩ := s4b_assign_fields z2 4 (z2.mem (z2.mem 1).toNat)
  rw [← e2] at c3p c3i c3o c3m c3n
  have z2_1 : z2.mem 1 = x.mem 1 := by rw [c2m]; exact c1n 1 (by omega)
  have z2_p : z2.mem p = x.mem p := by rw [c2m]; exact c1n p (by omega)
  have z2_7 : z2.mem 7 = x.mem 7 := by rw [c2m]; exact c1n 7 (by omega)
  have z2_8 : z2.mem 8 = x.mem 8 := by rw [c2m]; exact c1n 8 (by omega)
  have v3 : z3.mem 4 = x.mem p := by rw [c3m, z2_1, hp, z2_p]

  have e3 := s4b_step_add P corpus z3 6 1 7 (by rw [c3p, c2p]; simpa using i4)
  obtain ⟨z4, hz4⟩ : ∃ z, step P corpus z3 = z := ⟨_, rfl⟩
  rw [hz4] at e3
  obtain ⟨c4p, c4i, c4o, c4m, c4n⟩ := s4b_assign_fields z3 6 (z3.mem 1 + z3.mem 7)
  rw [← e3] at c4p c4i c4o c4m c4n
  have z3_1 : z3.mem 1 = x.mem 1 := by rw [c3n 1 (by omega), z2_1]
  have z3_7 : z3.mem 7 = x.mem 7 := by rw [c3n 7 (by omega), z2_7]
  have z3_8 : z3.mem 8 = x.mem 8 := by rw [c3n 8 (by omega), z2_8]
  have v4 : z4.mem 6 = x.mem 1 + x.mem 7 := by rw [c4m, z3_1, z3_7]
  have v4n : (z4.mem 6).toNat = p + 1 := by
    rw [v4, MachineLemmas.toNat_add_of_lt (x.mem 1) (x.mem 7) (by omega), hp, hone]

  have e4 := s4b_step_load P corpus z4 5 6 (by rw [c4p, c3p, c2p]; simpa using i5)
  obtain ⟨z5, hz5⟩ : ∃ z, step P corpus z4 = z := ⟨_, rfl⟩
  rw [hz5] at e4
  obtain ⟨c5p, c5i, c5o, c5m, c5n⟩ := s4b_assign_fields z4 5 (z4.mem (z4.mem 6).toNat)
  rw [← e4] at c5p c5i c5o c5m c5n
  have z4_p1 : z4.mem (p + 1) = x.mem (p + 1) := by
    rw [c4n (p + 1) (by omega), c3n (p + 1) (by omega), c2m]; exact c1n (p + 1) (by omega)
  have v5 : z5.mem 5 = x.mem (p + 1) := by rw [c5m, v4n, z4_p1]

  have e5 := s4b_step_write P corpus z5 4 (by rw [c5p, c4p, c3p, c2p]; simpa using i6)
  obtain ⟨z6, hz6⟩ : ∃ z, step P corpus z5 = z := ⟨_, rfl⟩
  rw [hz6] at e5
  have c6p : z6.pc = b + 7 := by rw [e5]; simp [c5p, c4p, c3p, c2p]
  have c6i : z6.input = z5.input := by rw [e5]
  have c6o : z6.output = z5.output ++ [(z5.mem 4).toNat] := by rw [e5]
  have c6m : z6.mem = z5.mem := by rw [e5]
  have v5_4 : z5.mem 4 = x.mem p := by rw [c5n 4 (by omega), c4n 4 (by omega), v3]

  have e6 := s4b_step_write P corpus z6 5 (by rw [c6p]; simpa using i7)
  obtain ⟨z7, hz7⟩ : ∃ z, step P corpus z6 = z := ⟨_, rfl⟩
  rw [hz7] at e6
  have c7p : z7.pc = b + 8 := by rw [e6]; simp [c6p]
  have c7i : z7.input = z6.input := by rw [e6]
  have c7o : z7.output = z6.output ++ [(z6.mem 5).toNat] := by rw [e6]
  have c7m : z7.mem = z6.mem := by rw [e6]

  have e7 := s4b_step_add P corpus z7 1 1 8 (by rw [c7p]; simpa using i8)
  obtain ⟨z8, hz8⟩ : ∃ z, step P corpus z7 = z := ⟨_, rfl⟩
  rw [hz8] at e7
  obtain ⟨c8p, c8i, c8o, c8m, c8n⟩ := s4b_assign_fields z7 1 (z7.mem 1 + z7.mem 8)
  rw [← e7] at c8p c8i c8o c8m c8n
  have z7_chain : ∀ j, j ≠ 1 → j ≠ 3 → j ≠ 4 → j ≠ 5 → j ≠ 6 → z7.mem j = x.mem j := by
    intro j h1 h3 h4 h5 h6
    rw [c7m, c6m, c5n j h5, c4n j h6, c3n j h4, c2m]; exact c1n j h3
  have v8 : z8.mem 1 = x.mem 1 + x.mem 8 := by
    rw [c8m]
    have h1 : z7.mem 1 = x.mem 1 := by
      rw [c7m, c6m, c5n 1 (by omega), c4n 1 (by omega), c3n 1 (by omega), c2m]
      exact c1n 1 (by omega)
    have h8 : z7.mem 8 = x.mem 8 := z7_chain 8 (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h1, h8]

  have e8 := s4b_step_jmp P corpus z8 b (by rw [c8p, c7p]; simpa using i9)
  obtain ⟨z9, hz9⟩ : ∃ z, step P corpus z8 = z := ⟨_, rfl⟩
  rw [hz9] at e8
  have c9p : z9.pc = b := by rw [e8]
  have c9i : z9.input = z8.input := by rw [e8]
  have c9o : z9.output = z8.output := by rw [e8]
  have c9m : z9.mem = z8.mem := by rw [e8]

  have r1 : run P corpus x 1 = z1 := by rw [s4b_run_succ', run_zero, hz1]
  have r2 : run P corpus x 2 = z2 := by rw [s4b_run_succ', r1, hz2]
  have r3 : run P corpus x 3 = z3 := by rw [s4b_run_succ', r2, hz3]
  have r4 : run P corpus x 4 = z4 := by rw [s4b_run_succ', r3, hz4]
  have r5 : run P corpus x 5 = z5 := by rw [s4b_run_succ', r4, hz5]
  have r6 : run P corpus x 6 = z6 := by rw [s4b_run_succ', r5, hz6]
  have r7 : run P corpus x 7 = z7 := by rw [s4b_run_succ', r6, hz7]
  have r8 : run P corpus x 8 = z8 := by rw [s4b_run_succ', r7, hz8]
  have r9 : run P corpus x 9 = z9 := by rw [s4b_run_succ', r8, hz9]

  have fr1 : ∀ a, 128 ≤ a → z1.mem a = x.mem a := fun a ha => c1n a (by omega)
  have fr2 : ∀ a, 128 ≤ a → z2.mem a = x.mem a := fun a ha => by rw [c2m]; exact fr1 a ha
  have fr3 : ∀ a, 128 ≤ a → z3.mem a = x.mem a := fun a ha => by rw [c3n a (by omega)]; exact fr2 a ha
  have fr4 : ∀ a, 128 ≤ a → z4.mem a = x.mem a := fun a ha => by rw [c4n a (by omega)]; exact fr3 a ha
  have fr5 : ∀ a, 128 ≤ a → z5.mem a = x.mem a := fun a ha => by rw [c5n a (by omega)]; exact fr4 a ha
  have fr6 : ∀ a, 128 ≤ a → z6.mem a = x.mem a := fun a ha => by rw [c6m]; exact fr5 a ha
  have fr7 : ∀ a, 128 ≤ a → z7.mem a = x.mem a := fun a ha => by rw [c7m]; exact fr6 a ha
  have fr8 : ∀ a, 128 ≤ a → z8.mem a = x.mem a := fun a ha => by rw [c8n a (by omega)]; exact fr7 a ha
  have fr9 : ∀ a, 128 ≤ a → z9.mem a = x.mem a := fun a ha => by rw [c9m]; exact fr8 a ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r9, c9p]
  · rw [r9, c9i, c8i, c7i, c6i, c5i, c4i, c3i, c2i, c1i]
  · rw [r9, c9o, c8o, c7o, c6o, c5o, c4o, c3o, c2o, c1o, c6m, v5, v5_4] <;> simp
  · rw [r9, c9m, v8, MachineLemmas.toNat_add_of_lt (x.mem 1) (x.mem 8) (by omega), hp, htwo]
  · intro j h1 h3 h4 h5 h6
    rw [r9, c9m, c8n j h1]
    exact z7_chain j h1 h3 h4 h5 h6
  · intro j hj a ha
    interval_cases j
    · rfl
    · rw [r1]; exact fr1 a ha
    · rw [r2]; exact fr2 a ha
    · rw [r3]; exact fr3 a ha
    · rw [r4]; exact fr4 a ha
    · rw [r5]; exact fr5 a ha
    · rw [r6]; exact fr6 a ha
    · rw [r7]; exact fr7 a ha
    · rw [r8]; exact fr8 a ha
    · rw [r9]; exact fr9 a ha
  · intro j hj
    interval_cases j
    · exact s4b_not_completed_at P x _ (by rw [hpc]; exact i0) (fun r h => by cases h)
    · rw [r1]; exact s4b_not_completed_at P z1 _ (by rw [c1p, hpc]; exact i1) (fun r h => by cases h)
    · rw [r2]; exact s4b_not_completed_at P z2 _ (by rw [c2p]; exact i3) (fun r h => by cases h)
    · rw [r3]; exact s4b_not_completed_at P z3 _ (by rw [c3p, c2p]; simpa using i4) (fun r h => by cases h)
    · rw [r4]; exact s4b_not_completed_at P z4 _ (by rw [c4p, c3p, c2p]; simpa using i5) (fun r h => by cases h)
    · rw [r5]; exact s4b_not_completed_at P z5 _ (by rw [c5p, c4p, c3p, c2p]; simpa using i6) (fun r h => by cases h)
    · rw [r6]; exact s4b_not_completed_at P z6 _ (by rw [c6p]; simpa using i7) (fun r h => by cases h)
    · rw [r7]; exact s4b_not_completed_at P z7 _ (by rw [c7p]; simpa using i8) (fun r h => by cases h)
    · rw [r8]; exact s4b_not_completed_at P z8 _ (by rw [c8p, c7p]; simpa using i9) (fun r h => by cases h)

theorem s4b_exit (P : OracleProgram) (corpus : Corpus) (x : Config w) (b exit : ℕ)
    (hP : s4b_At P b exit) (hpc : x.pc = b)
    (e : ℕ) (hp : (x.mem 1).toNat = e) (he : (x.mem 2).toNat = e) (heh : e < 2 ^ (w - 1)) :
    (run P corpus x 3).pc = exit ∧ (run P corpus x 3).input = x.input ∧
    (run P corpus x 3).output = x.output ∧
    (∀ j, j ≠ 3 → (run P corpus x 3).mem j = x.mem j) ∧
    (∀ j ≤ 3, ∀ a, 128 ≤ a → (run P corpus x j).mem a = x.mem a) ∧
    Silent P corpus x 3 := by
  have i0 : P[b]? = some (.word (.sub 3 1 2)) := by
    simpa [s4b_loop] using hP 0 (by simp [s4b_loop])
  have i1 : P[b + 1]? = some (.word (.bltz 3 (b + 3))) := by
    simpa [s4b_loop] using hP 1 (by simp [s4b_loop])
  have i2 : P[b + 2]? = some (.word (.jmp exit)) := by
    simpa [s4b_loop] using hP 2 (by simp [s4b_loop])
  have e0 := s4b_step_sub P corpus x 3 1 2 (by rw [hpc]; exact i0)
  obtain ⟨z1, hz1⟩ : ∃ z, step P corpus x = z := ⟨_, rfl⟩
  rw [hz1] at e0
  obtain ⟨c1p, c1i, c1o, c1m, c1n⟩ := s4b_assign_fields x 3 (x.mem 1 - x.mem 2)
  rw [← e0] at c1p c1i c1o c1m c1n
  have hmsb : (z1.mem 3).msb = false := by
    rw [c1m]; exact s4b_msb_sub_ge _ _ (by omega) (by omega)
  have e1 := s4b_step_bltz_fall P corpus z1 3 (b + 3) (by rw [c1p, hpc]; exact i1) hmsb
  obtain ⟨z2, hz2⟩ : ∃ z, step P corpus z1 = z := ⟨_, rfl⟩
  rw [hz2] at e1
  have c2p : z2.pc = b + 2 := by rw [e1]; simp [c1p, hpc]
  have c2i : z2.input = z1.input := by rw [e1]
  have c2o : z2.output = z1.output := by rw [e1]
  have c2m : z2.mem = z1.mem := by rw [e1]
  have e2 := s4b_step_jmp P corpus z2 exit (by rw [c2p]; exact i2)
  obtain ⟨z3, hz3⟩ : ∃ z, step P corpus z2 = z := ⟨_, rfl⟩
  rw [hz3] at e2
  have c3p : z3.pc = exit := by rw [e2]
  have c3i : z3.input = z2.input := by rw [e2]
  have c3o : z3.output = z2.output := by rw [e2]
  have c3m : z3.mem = z2.mem := by rw [e2]
  have r1 : run P corpus x 1 = z1 := by rw [s4b_run_succ', run_zero, hz1]
  have r2 : run P corpus x 2 = z2 := by rw [s4b_run_succ', r1, hz2]
  have r3 : run P corpus x 3 = z3 := by rw [s4b_run_succ', r2, hz3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r3, c3p]
  · rw [r3, c3i, c2i, c1i]
  · rw [r3, c3o, c2o, c1o]
  · intro j hj; rw [r3, c3m, c2m]; exact c1n j hj
  · intro j hj a ha
    interval_cases j
    · rfl
    · rw [r1]; exact c1n a (by omega)
    · rw [r2, c2m]; exact c1n a (by omega)
    · rw [r3, c3m, c2m]; exact c1n a (by omega)
  · intro j hj
    interval_cases j
    · exact s4b_not_completed_at P x _ (by rw [hpc]; exact i0) (fun r h => by cases h)
    · rw [r1]; exact s4b_not_completed_at P z1 _ (by rw [c1p, hpc]; exact i1) (fun r h => by cases h)
    · rw [r2]; exact s4b_not_completed_at P z2 _ (by rw [c2p]; exact i2) (fun r h => by cases h)

theorem s4b_emit_loop (P : OracleProgram) (corpus : Corpus) (b exit : ℕ)
    (hP : s4b_At P b exit) (hw : 2 ≤ w) :
    ∀ (rs : List Interval) (x : Config w) (p : ℕ),
      x.pc = b → (x.mem 1).toNat = p → (x.mem 2).toNat = p + 2 * rs.length →
      p + 2 * rs.length < 2 ^ (w - 1) → 8 < p → s4b_ArrayAt x.mem p rs →
      (x.mem 7).toNat = 1 → (x.mem 8).toNat = 2 →
      (run P corpus x (9 * rs.length + 3)).pc = exit ∧
      (run P corpus x (9 * rs.length + 3)).input = x.input ∧
      (run P corpus x (9 * rs.length + 3)).output = x.output ++ encode rs ∧
      (∀ j, j ≠ 1 → j ≠ 3 → j ≠ 4 → j ≠ 5 → j ≠ 6 →
        (run P corpus x (9 * rs.length + 3)).mem j = x.mem j) ∧
      (∀ j ≤ 9 * rs.length + 3, ∀ a, 128 ≤ a → (run P corpus x j).mem a = x.mem a) ∧
      Silent P corpus x (9 * rs.length + 3) := by
  intro rs
  induction rs with
  | nil =>
    intro x p hpc h1 h2 hlt hp8 harr hone htwo
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at h2 hlt ⊢
    obtain ⟨a, b', c, d, e, f⟩ := s4b_exit P corpus x b exit hP hpc p h1 h2 hlt
    refine ⟨a, b', by simpa [s4b_encode_nil] using c, ?_, e, f⟩
    intro j _ hj3 _ _ _
    exact d j hj3
  | cons q rs ih =>
    intro x p hpc h1 h2 hlt hp8 harr hone htwo
    simp only [List.length_cons] at h2 hlt ⊢
    have hq := harr 0 (by simp)
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hq
    obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ :=
      s4b_iter P corpus x b exit hP hpc hw p (p + 2 * (rs.length + 1)) h1 h2
        (by omega) hlt hp8 hone htwo

    obtain ⟨y, hy⟩ : ∃ y, y = run P corpus x 9 := ⟨_, rfl⟩
    rw [← hy] at y1 y2 y3 y4 y5
    have harr' : s4b_ArrayAt y.mem (p + 2) rs := by
      intro i hi
      have hi' := harr (i + 1) (by simp; omega)
      have a1 : y.mem (p + 2 + 2 * i) = x.mem (p + 2 + 2 * i) :=
        y5 _ (by omega) (by omega) (by omega) (by omega) (by omega)
      have a2 : y.mem (p + 2 + 2 * i + 1) = x.mem (p + 2 + 2 * i + 1) :=
        y5 _ (by omega) (by omega) (by omega) (by omega) (by omega)
      have ea : p + 2 + 2 * i = p + 2 * (i + 1) := by omega
      rw [a1, a2, ea]
      simpa using hi'
    have y2m : (y.mem 2).toNat = p + 2 + 2 * rs.length := by
      rw [y5 2 (by omega) (by omega) (by omega) (by omega) (by omega), h2]; omega
    have y7m : (y.mem 7).toNat = 1 := by
      rw [y5 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hone
    have y8m : (y.mem 8).toNat = 2 := by
      rw [y5 8 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact htwo
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ :=
      ih y (p + 2) y1 y4 y2m (by omega) (by omega) harr' y7m y8m
    have hlen : 9 * (rs.length + 1) + 3 = (9 * rs.length + 3) + 9 := by ring
    rw [hlen]
    have hrun : run P corpus x ((9 * rs.length + 3) + 9) = run P corpus y (9 * rs.length + 3) := by
      rw [run_add, ← hy]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrun]; exact t1
    · rw [hrun, t2, y2]
    · rw [hrun, t3, y3, s4b_encode_cons, hq.1, hq.2]
      simp [List.append_assoc]
    · intro j h1' h3 h4 h5 h6
      rw [hrun, t4 j h1' h3 h4 h5 h6]
      exact y5 j h1' h3 h4 h5 h6
    · intro j hj a ha
      by_cases hj9 : j ≤ 9
      · exact y6 j hj9 a ha
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 9 := ⟨j - 9, by omega⟩
        have : run P corpus x (j' + 9) = run P corpus y j' := by rw [run_add, ← hy]
        rw [this, t5 j' (by omega) a ha]
        simpa only [hy] using y6 9 le_rfl a ha
    · rw [hy] at t6
      have hs := Silent.add (m := 9) (n := 9 * rs.length + 3) y7 t6
      have e9 : 9 + (9 * rs.length + 3) = 9 * (rs.length + 1) + 3 := by ring
      rw [e9] at hs
      simpa only [hlen] using hs

end Emit

end DynApproxIdx.Main.StaticErrataOracleIndex.Native

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native

open DynBrooks (Config Instr feed)

section Wire

variable {w : ℕ}

theorem s4b_atO_map {P : OracleProgram} {base : ℕ} {L : List Instr} (h : s4b_AtO P base L) :
    MachineLemmas.At (P.map underlying) base L := by
  intro i hi
  rw [List.getElem?_map, h i hi]
  rfl

theorem s4b_step_straight_fields (P : DynBrooks.Program) (ω : ℕ → BitVec w) (c : Config w)
    (ins : Instr) (h : P[c.pc]? = some ins) (hs : MachineLemmas.IsStraight ins) :
    (DynBrooks.step P ω c).input = c.input ∧ (DynBrooks.step P ω c).output = c.output := by
  cases ins <;> simp_all [MachineLemmas.IsStraight, DynBrooks.step, DynBrooks.Config.assign]

theorem s4b_straight_not_read {ins : Instr} (hs : MachineLemmas.IsStraight ins) :
    ∀ r, ins ≠ .read r := by
  intro r h
  subst h
  exact hs

theorem s4b_run_straight (P : OracleProgram) (corpus : Corpus) :
    ∀ (L : List Instr) (base : ℕ) (x : Config w), s4b_AtO P base L →
      (∀ ins ∈ L, MachineLemmas.IsStraight ins) → x.pc = base →
      (run P corpus x L.length).pc = base + L.length ∧
      (run P corpus x L.length).mem = MachineLemmas.memRun L x.mem ∧
      (run P corpus x L.length).input = x.input ∧
      (run P corpus x L.length).output = x.output ∧
      Silent P corpus x L.length := by
  intro L
  induction L with
  | nil =>
    intro base x _ _ hpc
    refine ⟨by simpa [run_zero] using hpc, rfl, rfl, rfl, ?_⟩
    intro j hj; simp at hj
  | cons ins L ih =>
    intro base x hA hS hpc
    have h0 : P[x.pc]? = some (.word ins) := by
      have := hA 0 (by simp)
      simpa [hpc] using this
    have hs : MachineLemmas.IsStraight ins := hS ins (by simp)
    have hstep := step_word P corpus x ins h0
    have hmap : (P.map underlying)[x.pc]? = some ins := underlying_get P _ _ h0
    obtain ⟨hp, hm⟩ := MachineLemmas.step_straight (P.map underlying) (fun _ => 0) x ins hmap hs
    obtain ⟨hi, ho⟩ := s4b_step_straight_fields (P.map underlying) (fun _ => 0) x ins hmap hs
    have hA' : s4b_AtO P (base + 1) L := by
      intro i hi'
      have := hA (i + 1) (by simpa using Nat.succ_lt_succ hi')
      rw [show base + 1 + i = base + (i + 1) by omega]
      simpa using this
    have hpc1 : (step P corpus x).pc = base + 1 := by rw [hstep, hp, hpc]
    obtain ⟨r1, r2, r3, r4, r5⟩ :=
      ih (base + 1) (step P corpus x) hA' (fun a ha => hS a (by simp [ha])) hpc1
    rw [List.length_cons, run_succ_apply]
    refine ⟨by have := r1; omega, ?_, ?_, ?_, ?_⟩
    · rw [r2, hstep, hm]; rfl
    · rw [r3, hstep, hi]
    · rw [r4, hstep, ho]
    · intro j hj
      cases j with
      | zero =>
        exact s4b_not_completed_at P x ins h0 (s4b_straight_not_read hs)
      | succ j =>
        rw [run_succ_apply]
        exact r5 j (by omega)

theorem s4b_const_prelude (P : OracleProgram) (corpus : Corpus) (x : Config w) (b : ℕ)
    (hA : s4b_AtO P b [Instr.one 7, Instr.add 8 7 7]) (hpc : x.pc = b) (hw : 2 < 2 ^ w) :
    (run P corpus x 2).pc = b + 2 ∧ ((run P corpus x 2).mem 7).toNat = 1 ∧
    ((run P corpus x 2).mem 8).toNat = 2 ∧
    (∀ j, j ≠ 7 → j ≠ 8 → (run P corpus x 2).mem j = x.mem j) ∧
    (run P corpus x 2).input = x.input ∧ (run P corpus x 2).output = x.output ∧
    Silent P corpus x 2 := by
  have h := s4b_run_straight P corpus [Instr.one 7, Instr.add 8 7 7] b x hA
    (by intro ins hins; simp at hins; rcases hins with rfl | rfl <;> trivial) hpc
  have hlen : [Instr.one 7, Instr.add 8 7 7].length = 2 := rfl
  rw [hlen] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hm : (run P corpus x 2).mem = Function.update (Function.update x.mem 7 1) 8 (1 + 1) := by
    rw [h2]
    simp [MachineLemmas.memRun, MachineLemmas.memStep]
  have one1 : (1 : BitVec w).toNat = 1 := MachineLemmas.toNat_one (by omega)
  refine ⟨h1, ?_, ?_, ?_, h3, h4, h5⟩
  · rw [hm]; simp only [Function.update_of_ne (show (7 : ℕ) ≠ 8 by decide), Function.update_self, one1]
  · rw [hm]
    simp only [Function.update_self]
    rw [MachineLemmas.toNat_add_of_lt (1 : BitVec w) (1 : BitVec w) (by rw [one1]; omega), one1]
  · intro j h7 h8
    rw [hm]
    simp [Function.update, h7, h8]

end Wire

end DynApproxIdx.Main.StaticErrataOracleIndex.Native

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native

open PairedStaticRectangles (Interval selected select In)
open DynApproxIdx.Main.ErrataDivergence (Word)

section Decode

variable {w : ℕ}

theorem s4b_select_ranks (labels : List ℕ) (id : ℕ) (q : Interval) :
    (select q (terminalRanks labels id)).length = s4b_hits labels id q := by
  unfold select terminalRanks s4b_hits
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro j _
  simp [Bool.and_comm]

theorem s4b_selected_length (rs : List Interval) (xs : List ℕ) :
    (selected rs xs).length = (rs.map fun q => (select q xs).length).sum := by
  simp [selected, List.length_flatMap, Function.comp_def]

theorem s4b_mult_eq_sum (rs : List Interval) (labels : List ℕ) (id : ℕ) :
    (selected rs (terminalRanks labels id)).length = (rs.map (s4b_hits labels id)).sum := by
  rw [s4b_selected_length]
  congr 1
  apply List.map_congr_left
  intro q _
  exact s4b_select_ranks labels id q

theorem s4b_mult_append (a b : List Interval) (labels : List ℕ) (id : ℕ) :
    (selected (a ++ b) (terminalRanks labels id)).length =
      (selected a (terminalRanks labels id)).length +
      (selected b (terminalRanks labels id)).length := by
  simp [selected]

theorem s4b_layerOutput_readArray (edit : Bool) (k : ℕ) (r p : Word) (corpus : Corpus)
    (db : Dictionary) (labels : List ℕ) (m : ℕ → BitVec w) (a : ℕ) (rs : List Interval)
    (harr : s4b_ArrayAt m a rs) :
    LayerOutput edit k r p corpus db labels (s4b_readArray m a rs.length) ↔
      LayerOutput edit k r p corpus db labels rs := by
  rw [s4b_readArray_of_arrayAt m a rs harr]

theorem s4b_layerOutput_decode (edit : Bool) (k : ℕ) (r p : Word) (corpus : Corpus)
    (db : Dictionary) (labels : List ℕ) (rs : List Interval) :
    LayerOutput edit k r p corpus db labels (s4b_decode (encode rs)) ↔
      LayerOutput edit k r p corpus db labels rs := by
  rw [s4b_decode_encode]

theorem s4b_emit_cost (rs : List Interval) :
    (9 * rs.length + 3) = 9 * rs.length + 3 ∧ (encode rs).length = 2 * rs.length :=
  ⟨rfl, s4b_encode_length rs⟩

theorem s4b_body_budget (T n B0 : ℕ) (B : ℝ) (hn : n ≤ B0)
    (hB : ((T + 9 * B0 + 4 : ℕ) : ℝ) ≤ B) :
    (((T + (9 * n + 3) + 1 : ℕ)) : ℝ) ≤ B := by
  refine le_trans ?_ hB
  exact_mod_cast (by omega : T + (9 * n + 3) + 1 ≤ T + 9 * B0 + 4)

end Decode

end DynApproxIdx.Main.StaticErrataOracleIndex.Native

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynBrooks (Config)
open ErrataDivergence (Word)
open S2 S2b

theorem body_of_staged_search {w : ℕ} (r : Word) (P : OracleProgram) (corpus : Corpus)
    (db : Dictionary) (k : ℕ) (edit : Bool) (ready : Config w) (R rg b n : ℕ) (S B : ℝ)
    (hw : 2 ≤ w) (code : s4b_At P b R)
    (hn : usedCells ready ≤ n) (space : (n : ℝ) + 128 ≤ S)
    (table : terminalTable ready = labelsK edit (concreteHooks edit) k (entries corpus db))
    (search : ∀ h < corpus.size, ∀ x : Config w, x.pc = R + 1 → x.input = [] →
      (x.mem rg).toNat = h → (∀ j ≥ 128, x.mem j = ready.mem j) →
      let rs := emitK edit (concreteHooks edit) k (wordAt corpus h) (entries corpus db)
      ∃ t p : ℕ, let y := run P corpus x t
        Silent P corpus x t ∧ (((t + 9 * rs.length + 4 : ℕ) : ℝ) ≤ B) ∧
        (∀ j ≤ t, LeReal (usedCells (run P corpus x j)) S) ∧
        y.pc = b ∧ y.input = [] ∧ y.output = x.output ∧
        (∀ j ≥ 128, y.mem j = ready.mem j) ∧
        (y.mem 1).toNat = p ∧ (y.mem 2).toNat = p + 2 * rs.length ∧
        p + 2 * rs.length < 2 ^ (w - 1) ∧ 8 < p ∧ s4b_ArrayAt y.mem p rs ∧
        (y.mem 7).toNat = 1 ∧ (y.mem 8).toNat = 2) :
    BodySpec r P corpus db k edit ready R rg S B := by
  intro h hh x hpc hin hr hm
  let rs := emitK edit (concreteHooks edit) k (wordAt corpus h) (entries corpus db)
  obtain ⟨t,p,hs,ht,hc,hb,hi,ho,hf,h1,h2,hp,hp8,ha,h7,h8⟩ :=
    search h hh x hpc hin hr hm
  let y := run P corpus x t
  let ticks := 9 * rs.length + 3
  obtain ⟨ep,ei,eo,_,ef,es⟩ :=
    s4b_emit_loop P corpus b R code hw rs y p hb h1 h2 hp hp8 ha h7 h8
  have splitRun (u : ℕ) : run P corpus x (t+u) = run P corpus y u := by
    rw [Nat.add_comm,run_add]
  have ht' : (((t + ticks + 1 : ℕ) : ℝ) ≤ B) := by
    rw [show t + ticks + 1 = t + 9 * rs.length + 4 by unfold ticks; omega]
    exact ht
  refine ⟨t + ticks,rs,hs.add es,ht',?_,?_,?_,?_,?_,?_,?_⟩
  · exact le_trans (Nat.cast_le.mpr (by unfold ticks; omega)) ht'
  · intro j hj
    by_cases hjt : j ≤ t
    · exact hc j hjt
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hjt)
    rw [splitRun]
    have fr := usedCells_low_slack (x := run P corpus y u) (z := ready)
      (fun a h128 => (ef u (Nat.le_of_add_le_add_left hj) a h128).trans (hf a h128))
    refine leReal_of_le_nat (n := n + 128) ?_ ?_
    · push_cast; exact le_trans fr (add_le_add_left hn _)
    · push_cast; exact space
  · rw [splitRun]; exact ep
  · rw [splitRun]; exact ei.trans hi
  · rw [splitRun,eo,ho]
  · intro a h128
    rw [splitRun]
    exact (ef ticks le_rfl a h128).trans (hf a h128)
  · rw [table]
    exact DynApproxIdx.Main.static_errata_interval_decomposition.1 edit k r (wordAt corpus h) corpus db
end DynApproxIdx.Main.StaticErrataOracleIndex.Native

open DynApproxIdx.Main
open DynApproxIdx.Main.StaticErrataOracleIndex DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynApproxIdx.Main.StaticErrataOracleIndex.S2 DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open DynApproxIdx.Main.ErrataDivergence (Word)
open DynBrooks (Config)

theorem solution :
  ∀ {w : ℕ} (r : Word) (P : OracleProgram) (corpus : Corpus)
    (db : Dictionary) (k : ℕ) (edit : Bool) (ready : Config w) (R rg b n : ℕ) (S B : ℝ)
    (hw : 2 ≤ w) (code : s4b_At P b R)
    (hn : usedCells ready ≤ n) (space : (n : ℝ) + 128 ≤ S)
    (table : terminalTable ready = labelsK edit (concreteHooks edit) k (entries corpus db))
    (search : ∀ h < corpus.size, ∀ x : Config w, x.pc = R + 1 → x.input = [] →
      (x.mem rg).toNat = h → (∀ j ≥ 128, x.mem j = ready.mem j) →
      let rs := emitK edit (concreteHooks edit) k (wordAt corpus h) (entries corpus db)
      ∃ t p : ℕ, let y := run P corpus x t
        Silent P corpus x t ∧ (((t + 9 * rs.length + 4 : ℕ) : ℝ) ≤ B) ∧
        (∀ j ≤ t, LeReal (usedCells (run P corpus x j)) S) ∧
        y.pc = b ∧ y.input = [] ∧ y.output = x.output ∧
        (∀ j ≥ 128, y.mem j = ready.mem j) ∧
        (y.mem 1).toNat = p ∧ (y.mem 2).toNat = p + 2 * rs.length ∧
        p + 2 * rs.length < 2 ^ (w - 1) ∧ 8 < p ∧ s4b_ArrayAt y.mem p rs ∧
        (y.mem 7).toNat = 1 ∧ (y.mem 8).toNat = 2),
    BodySpec r P corpus db k edit ready R rg S B := by
  exact @body_of_staged_search
