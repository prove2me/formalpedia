-- Prove2me | solution 1 for GlobalTheory.SchurOrthOnSubgroup.inner_rep_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:39:12.140847+00:00
-- url     : https://prove2.me/submissions/4fcaf390-6b01-4a17-be5f-e2c8513c0a4f

import Mathlib
import Definitions.hex_c5.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurOrthogonalitySubgroupMeasureOne
import Theorems.hex_d0.hex_37.Thm_GlobalTheory_SchurOrthOnSubgroup_rep_apply_inv_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SchurOrthOnSubgroup
variable {G : Type} [Group G] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
namespace GlobalTheory.SchurOrthOnSubgroup
theorem _root_.solution (ρ : G →* Module.End ℂ W) (hU : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (g : G) (x y : W) : ⟪ρ g⁻¹ x, y⟫_ℂ = ⟪x, ρ g y⟫_ℂ := by
  rw [← hU g (ρ g⁻¹ x) y, rep_apply_inv_apply]
end GlobalTheory.SchurOrthOnSubgroup
