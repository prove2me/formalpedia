-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.isDegreeZero_weightedCombination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:12:48.753792+00:00
-- url     : https://prove2.me/submissions/60f1fe6a-4eb9-42ee-8292-bbd57e6b2c66

import Definitions.hex_53.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AInterpSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_01.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AParamSt
import Definitions.hex_fc.hex_44.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_MorseGenSt
import Definitions.hex_43.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_PenMet
import Definitions.hex_f4.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsBoundIteratedFDerivCompact
import Theorems.hex_f8.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_sectionFunction_homogeneous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.GeometryOfNumbersTheory MvPolynomial MeasureTheory
open scoped ContDiff
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution {J : Type} [Fintype J] (m : ConeMetric ℂ J) {n r : ℕ}
    {b : Fin r → MvPolynomial J ℚ}
    (hb : ∀ k, ∃ f : MvPolynomial J ℤ, f.IsHomogeneous n ∧ b k = map (Int.castRingHom ℚ) f)
    (c : Fin r → ℂ) :
    IsDegZero (fun z => ‖∑ k, c k * secFun (b k) z‖ ^ 2 * wgt m n z) := by
  intro c' z hc
  have hs : ∀ k, secFun (b k) (c' • z) = c' ^ n * secFun (b k) z := fun k => sectionFunction_homogeneous (hb k) c' z
  simp only [hs]
  have hsum : ∑ k, c k * (c' ^ n * secFun (b k) z) = c' ^ n * ∑ k, c k * secFun (b k) z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, norm_mul, norm_pow]
  simp only [wgt]
  rw [m.smul, mul_pow ‖c'‖ (m.ρ z), mul_inv]
  have hc' : ‖c'‖ ^ (2 * n) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hc)
  calc (‖c'‖ ^ n * ‖∑ k, c k * secFun (b k) z‖) ^ 2 * ((‖c'‖ ^ (2 * n))⁻¹ * (m.ρ z ^ (2 * n))⁻¹)
      = (‖c'‖ ^ (2 * n) * (‖c'‖ ^ (2 * n))⁻¹) *
          (‖∑ k, c k * secFun (b k) z‖ ^ 2 * (m.ρ z ^ (2 * n))⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hc', one_mul]
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
