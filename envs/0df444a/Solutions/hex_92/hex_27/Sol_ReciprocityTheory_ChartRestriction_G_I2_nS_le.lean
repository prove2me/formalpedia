-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.nS_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:11:16.653847+00:00
-- url     : https://prove2.me/submissions/fca99257-cdf9-47c0-a403-b70a00b57b82

import Definitions.hex_d5.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitSt
import Definitions.hex_79.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitVM
import Definitions.hex_bc.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitVA
import Definitions.hex_5c.hex_bc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitVB
import Theorems.hex_59.hex_b3.Thm_ReciprocityTheory_ChartRestriction_G_I2_pN_nonneg
import Theorems.hex_a1.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_I2_norm_sq_sum_pN
import Theorems.hex_ea.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_I2_conjugate_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex Module
noncomputable section
variable {E : Type} [Field E] [NumberField E]
variable {dim : (E →+* ℂ) → ℕ}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution [IsTotallyComplex E] (ξ : Vsp dim) (σ : E →+* ℂ) : nS ξ σ ≤ ‖ξ‖ ^ 2 := by
  classical
  rw [norm_sq_sum_pN, nS]
  have hne : ComplexEmbedding.conjugate σ ≠ σ := conjugate_ne σ
  rw [← Finset.sum_pair hne.symm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun τ _ _ => pN_nonneg ξ τ)
end ReciprocityTheory.ChartRestriction.G.I2
