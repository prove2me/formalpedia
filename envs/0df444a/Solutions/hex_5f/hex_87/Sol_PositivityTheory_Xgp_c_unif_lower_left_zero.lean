-- Prove2me | solution 1 for PositivityTheory.Xgp.c_unif.lower_left_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:49:17.62118+00:00
-- url     : https://prove2.me/submissions/adc89baa-fa78-4482-a6a6-d737a28d4a20

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Definitions.hex_59.hex_94.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsHoloOnOfGerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_unif
variable {N j : ℕ}
namespace PositivityTheory.Xgp.c_unif
theorem _root_.solution {H X D : Matrix (Fin N) (Fin N) ℂ} (hH : IsBlockDiag j H) (hd : H.det ≠ 0)
    (hD : IsBlockDiag j D) (ht : (H⁻¹ * (X * H + D)).BlockTriangular id) (a b : Fin N) (ha : N - j ≤ (a : ℕ))
    (hb : (b : ℕ) < N - j) : X a b = 0 := by
  classical
  have hunit : IsUnit H.det := isUnit_iff_ne_zero.mpr hd
  letI : Invertible H := Matrix.invertibleOfIsUnitDet _ hunit
  have h1 : H.BlockTriangular (fun i : Fin N => if (i : ℕ) < N - j then 0 else 1) := by
    intro r s hrs
    apply hH
    by_cases hr : (r : ℕ) < N - j <;> by_cases hs : (s : ℕ) < N - j <;> simp [hr, hs] at hrs ⊢
  have h2 : H.BlockTriangular (fun i : Fin N => if (i : ℕ) < N - j then 1 else 0) := by
    intro r s hrs
    apply hH
    by_cases hr : (r : ℕ) < N - j <;> by_cases hs : (s : ℕ) < N - j <;> simp [hr, hs] at hrs ⊢
  have g1 := Matrix.blockTriangular_inv_of_blockTriangular h1
  have g2 := Matrix.blockTriangular_inv_of_blockTriangular h2
  have hI : ∀ r s : Fin N, ¬((r : ℕ) < N - j ↔ (s : ℕ) < N - j) → H⁻¹ r s = 0 := by
    intro r s hrs
    by_cases hr : (r : ℕ) < N - j <;> by_cases hs : (s : ℕ) < N - j
    · exact absurd (iff_of_true hr hs) hrs
    · exact g2 (by simp [hr, hs])
    · exact g1 (by simp [hr, hs])
    · exact absurd (iff_of_false hr hs) hrs
  have hY : ∀ c d : Fin N, N - j ≤ (c : ℕ) → (d : ℕ) < N - j → (H⁻¹ * X * H) c d = 0 := by
    intro c d hc hdd
    have hT := ht (show d < c from Fin.lt_def.mpr (by omega))
    rw [Matrix.mul_add, Matrix.add_apply, ← Matrix.mul_assoc] at hT
    have hHD : (H⁻¹ * D) c d = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero (fun m _ => ?_)
      by_cases hm : (m : ℕ) < N - j
      · rw [hI c m (fun hiff => by have := hiff.mpr hm; omega), zero_mul]
      · rw [hD m d (fun hiff => hm (hiff.mpr hdd)), mul_zero]
    rw [hHD, add_zero] at hT
    exact hT
  have hX : X = H * (H⁻¹ * X * H) * H⁻¹ := by
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
  rw [hX, Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun m _ => ?_)
  by_cases hm : (m : ℕ) < N - j
  · rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
    intro c _
    by_cases hc : (c : ℕ) < N - j
    · rw [hH a c (fun hiff => by have := hiff.mpr hc; omega), zero_mul]
    · rw [hY c m (by omega) hm, mul_zero]
  · rw [hI m b (fun hiff => hm (hiff.mpr hb)), mul_zero]
end PositivityTheory.Xgp.c_unif
