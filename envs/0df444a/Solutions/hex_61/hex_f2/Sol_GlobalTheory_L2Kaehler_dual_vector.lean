-- Prove2me | solution 1 for GlobalTheory.L2Kaehler.dual_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:10:58.486323+00:00
-- url     : https://prove2.me/submissions/2b641f5e-7ced-4ab7-971a-ccc130651924

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
import Theorems.hex_c5.hex_b9.Thm_GlobalTheory_L2Kaehler_herm_eq
import Theorems.hex_bc.hex_0c.Thm_GlobalTheory_L2Kaehler_coNormSq_eq_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.L2Kaehler
open MeasureTheory Filter Topology ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open scoped ContDiff ENNReal Matrix ComplexOrder
noncomputable section
variable {n : ℕ}
namespace GlobalTheory.L2Kaehler
theorem _root_.solution {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef) (v : Fin n → ℂ) :
    (∀ ξ, pairBar v ξ = star (H⁻¹ *ᵥ star v) ⬝ᵥ H *ᵥ star ξ) ∧
      coNormSq H v = herm H (star (H⁻¹ *ᵥ star v)) ∧
      pairBar v (star (H⁻¹ *ᵥ star v)) = (coNormSq H v : ℂ) := by
  have hu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).1 hH.isUnit
  have h1 : ∀ x, star (H⁻¹ *ᵥ star v) ⬝ᵥ H *ᵥ x = v ⬝ᵥ x := fun x => by
    rw [Matrix.star_mulVec, star_star, hH.inv.isHermitian.eq, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  have h2 : ∀ ξ, pairBar v ξ = v ⬝ᵥ star ξ := fun ξ => rfl
  refine ⟨fun ξ => by rw [h1, h2], ?_, ?_⟩
  · rw [herm_eq, star_star, star_star, h1, coNormSq_eq_herm, herm_eq, star_star]
  · rw [h2, star_star, coNormSq_eq_herm, herm_eq]
    have := (hH.inv.posSemidef.dotProduct_mulVec_nonneg (star v))
    rw [star_star] at this ⊢
    exact Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.1 this).2.symm)
end GlobalTheory.L2Kaehler
