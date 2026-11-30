-- Prove2me | solution 1 for GlobalTheory.SchurOrthOnSubgroup.norm_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:39:14.620711+00:00
-- url     : https://prove2.me/submissions/bc0c6e0e-6bc6-4a55-9aea-f46206ad596e

import Mathlib
import Definitions.hex_c5.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurOrthogonalitySubgroupMeasureOne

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
    (g : G) (v : W) : ‖ρ g v‖ = ‖v‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hU]
end GlobalTheory.SchurOrthOnSubgroup
