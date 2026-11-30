-- Prove2me | solution 1 for GlobalTheory.L2Kaehler.norm_pairBar_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:09:24.186798+00:00
-- url     : https://prove2.me/submissions/9f9beb72-1bfe-494c-af41-6d5952694ae0

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
import Theorems.hex_c5.hex_b9.Thm_GlobalTheory_L2Kaehler_herm_eq
import Theorems.hex_61.hex_f2.Thm_GlobalTheory_L2Kaehler_dual_vector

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
theorem _root_.solution {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef) (v ξ : Fin n → ℂ) :
    ‖pairBar v ξ‖ ^ 2 ≤ coNormSq H v * herm H ξ := by
  obtain ⟨h1, h2, -⟩ := dual_vector hH v
  let c : PreInnerProductSpace.Core ℂ (Fin n → ℂ) :=
    { inner x y := star x ⬝ᵥ H *ᵥ y
      conj_inner_symm x y := by
        rw [starRingEnd_apply, Matrix.star_dotProduct, star_star, Matrix.star_mulVec,
          hH.isHermitian.eq, ← Matrix.dotProduct_mulVec]
      re_inner_nonneg x := hH.posSemidef.re_dotProduct_nonneg x
      add_left := by simp only [star_add, add_dotProduct, forall_const]
      smul_left x y r := by simp [star_smul] }
  have := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ _ _ _ _ c (H⁻¹ *ᵥ star v) (star ξ)
  have h3 := @InnerProductSpace.Core.norm_inner_symm ℂ _ _ _ _ c (H⁻¹ *ᵥ star v) (star ξ)
  rw [← h3] at this
  rw [h1, h2, herm_eq, herm_eq, star_star (H⁻¹ *ᵥ star v), sq]
  exact this
end GlobalTheory.L2Kaehler
