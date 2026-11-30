-- Prove2me | solution 1 for Auto.aux_reductionDecay_sum_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:57:05.525835+00:00
-- url     : https://prove2.me/submissions/931b2146-87dd-4809-ba1b-f0a2454df7f7

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_38.hex_60.Thm_Auto_aux_reductionDecay_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (h : ℕ) {q : ℝ} (hq : q ≤ 2) :
    Real.rpow 2 (-((h : ℝ) / 3)) *
      (∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
        Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q) ≤
      (2 : ℝ) ^ (18 : ℕ) * Real.rpow 2 (-((h : ℝ) / 4)) := by
  let G : (Fin 2 → ℕ) → ℝ := fun m => gaussianExpansionWeight m *
    ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ)
  have hG := (aux_reductionDecay_sum h).1
  have hG' : Summable G := by
    simpa [G] using hG
  have hbaseone (m : Fin 2 → ℕ) :
      1 ≤ (h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ) := by
    have hh : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
    have hm0 : 0 ≤ (m 0 : ℝ) := Nat.cast_nonneg _
    have hm1 : 0 ≤ (m 1 : ℝ) := Nat.cast_nonneg _
    linarith
  have hbasenonneg (m : Fin 2 → ℕ) :
      0 ≤ (h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ) := by
    linarith [hbaseone m]
  have hpoint (m : Fin 2 → ℕ) : gaussianExpansionWeight m *
      Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q ≤ G m := by
    dsimp [G]
    apply mul_le_mul_of_nonneg_left
      (show Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q ≤
        ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ) by
        calc
          Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q ≤
              Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (hbaseone m) hq
          _ = ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ) :=
            Real.rpow_natCast _ _)
      (Real.rpow_nonneg (by norm_num) _)
  have hsource : Summable (fun m : Fin 2 → ℕ => gaussianExpansionWeight m *
      Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q) :=
    Summable.of_nonneg_of_le (fun m =>
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (hbasenonneg m) _))
      hpoint hG'
  have hsum : (∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
      Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q) ≤ ∑' m : Fin 2 → ℕ, G m :=
    Summable.tsum_le_tsum hpoint hsource hG'
  have hsplit : Real.rpow 2 (-((h : ℝ) / 3)) =
      Real.rpow 2 (-((h : ℝ) / 4)) * Real.rpow 2 (-((h : ℝ) / 12)) := by
    change (2 : ℝ) ^ (-((h : ℝ) / 3)) =
      (2 : ℝ) ^ (-((h : ℝ) / 4)) * (2 : ℝ) ^ (-((h : ℝ) / 12))
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hcore := (aux_reductionDecay_sum h).2
  calc
    Real.rpow 2 (-((h : ℝ) / 3)) *
        (∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
          Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q) =
        Real.rpow 2 (-((h : ℝ) / 4)) *
          (Real.rpow 2 (-((h : ℝ) / 12)) *
            (∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
              Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q)) := by
          rw [hsplit]
          ring
    _ ≤ Real.rpow 2 (-((h : ℝ) / 4)) *
          (Real.rpow 2 (-((h : ℝ) / 12)) * (∑' m : Fin 2 → ℕ, G m)) := by
      apply mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (by norm_num) _)
    _ = Real.rpow 2 (-((h : ℝ) / 4)) *
          (Real.rpow 2 (-((h : ℝ) / 12)) *
            (∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
              ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ))) := by
      simp [G]
    _ ≤ Real.rpow 2 (-((h : ℝ) / 4)) * (2 : ℝ) ^ (18 : ℕ) := by
      exact mul_le_mul_of_nonneg_left hcore (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (18 : ℕ) * Real.rpow 2 (-((h : ℝ) / 4)) := by ring
end Auto
