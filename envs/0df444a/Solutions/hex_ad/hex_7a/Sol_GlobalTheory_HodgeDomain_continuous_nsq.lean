-- Prove2me | solution 1 for GlobalTheory.HodgeDomain.continuous_nsq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:43:42.528268+00:00
-- url     : https://prove2.me/submissions/4d9f6cca-8003-4348-af7d-0eff453a1c94

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HPInvEqForm
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CurvNormNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeDomain
variable {ι n : Type} [Fintype ι] [Fintype n]
namespace GlobalTheory.HodgeDomain
theorem _root_.solution (M : ι → Matrix n n ℂ) : Continuous (nsq M) := by
  unfold nsq
  refine continuous_finset_sum _ fun τ _ => Complex.continuous_re.comp ?_
  exact ((continuous_apply τ).star).dotProduct (continuous_const.matrix_mulVec (continuous_apply τ))
end GlobalTheory.HodgeDomain
