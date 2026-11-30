-- Prove2me | solution 1 for Auto.aux_leftBumpOne_compress_mono_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:48:54.406448+00:00
-- url     : https://prove2.me/submissions/8310e97c-c682-4eb7-a4c3-7e007baaa793

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (d : ℤ → ℤ → ℝ≥0∞) (hdiag : ∀ z, d z z = 0) :
    ∀ (J : ℕ) (t : Fin (J + 1) → ℤ), Monotone t →
      ∃ M : ℕ, M ≤ J ∧ ∃ q : Fin (M + 1) → ℤ,
        StrictMono q ∧ q 0 = t 0 ∧ q (Fin.last M) = t (Fin.last J) ∧
          aux_leftBumpOne_intEnergy d t = aux_leftBumpOne_intEnergy d q := by
  intro J
  induction J with
  | zero =>
      intro t ht
      refine ⟨0, le_rfl, t, ?_, rfl, rfl, ?_⟩
      · intro i j hij
        omega
      · simp [aux_leftBumpOne_intEnergy]
  | succ J ih =>
      intro t ht
      let u : Fin (J + 1) → ℤ := fun i => t i.succ
      have hu : Monotone u := by
        intro i j hij
        dsimp [u]
        apply ht
        exact Fin.succ_le_succ_iff.mpr hij
      obtain ⟨M, hMJ, q, hq, hq0, hqlast, henergy⟩ := ih u hu
      have hsplit : aux_leftBumpOne_intEnergy d t =
          d (t 1) (t 0) + aux_leftBumpOne_intEnergy d u := by
        unfold aux_leftBumpOne_intEnergy
        rw [Fin.sum_univ_succ]
        rfl
      by_cases h01 : t 0 = t 1
      · refine ⟨M, le_trans hMJ (Nat.le_succ _), q, hq, ?_, ?_, ?_⟩
        · simpa [u, h01] using hq0
        · simpa [u, Fin.succ_last] using hqlast
        · rw [hsplit, h01, hdiag, zero_add, henergy]
      · have h01lt : t 0 < t 1 := lt_of_le_of_ne (ht (Fin.zero_le _)) h01
        let q' : Fin (M + 2) → ℤ := fun i => Fin.cases (t 0) q i
        have hq'strict : StrictMono q' := by
          intro i j hij
          by_cases hi : i = 0
          · subst i
            have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij)
            obtain ⟨j', hj'⟩ := Fin.exists_succ_eq_of_ne_zero hj0
            subst j
            have hqle : q 0 ≤ q j' := hq.monotone (Fin.zero_le _)
            have hfirst : t 0 < q 0 := by
              calc
                t 0 < t 1 := h01lt
                _ = u 0 := rfl
                _ = q 0 := hq0.symm
            exact hfirst.trans_le hqle
          · obtain ⟨i', hi'⟩ := Fin.exists_succ_eq_of_ne_zero hi
            subst i
            have hj0 : j ≠ 0 := by
              intro hj
              subst j
              exact (Fin.not_lt_zero i'.succ hij).elim
            obtain ⟨j', hj'⟩ := Fin.exists_succ_eq_of_ne_zero hj0
            subst j
            exact hq (Fin.succ_lt_succ_iff.mp hij)
        refine ⟨M + 1, Nat.succ_le_succ hMJ, q', hq'strict, ?_, ?_, ?_⟩
        · rfl
        · simp only [q']
          exact hqlast
        · have hqsplit : aux_leftBumpOne_intEnergy d q' =
              d (t 1) (t 0) + aux_leftBumpOne_intEnergy d q := by
            unfold aux_leftBumpOne_intEnergy
            rw [Fin.sum_univ_succ]
            have hqone : q' (Fin.succ 0) = t 1 := by
              change q 0 = t 1
              simpa [u] using hq0
            rw [hqone]
            rfl
          rw [hsplit, henergy, hqsplit]
end Auto
