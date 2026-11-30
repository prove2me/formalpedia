-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.ev_pf_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:39:20.703553+00:00
-- url     : https://prove2.me/submissions/e54cd8e8-34b2-4ca3-b85e-d2ae31ad6ed1

import Definitions.hex_2a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestTruncOfNil
import Definitions.hex_96.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_PfTrunc
import Definitions.hex_2e.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_YbatStep
import Theorems.hex_c1.hex_f6.Thm_Formalism_MainNotions_G_ExtremalProjector_pf_intertw
import Theorems.hex_84.hex_01.Thm_Formalism_MainNotions_G_ExtremalProjector_tensOps_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.ExtremalProjector
theorem _root_.solution (E : GLOps n K V) (a x y : Fin n) (hx : x ≠ a) (hy : y ≠ a) (c T : ℕ) (w : Fin n → V) :
    (pf (tensOps E) x y c T w) a = pf E x y c T (w a) := by
  refine pf_intertw (tensOps E) E (LinearMap.proj a : (Fin n → V) →ₗ[K] V) ⊤ x y (fun _ _ => trivial)
    (fun w _ => ?_) (fun w => ?_) c T w trivial
  · rw [LinearMap.proj_apply, LinearMap.proj_apply, tensOps_apply, if_neg hx.symm, add_zero]
  · rw [LinearMap.proj_apply, LinearMap.proj_apply, tensOps_apply, if_neg hy.symm, add_zero]
end Formalism.MainNotions.G.ExtremalProjector
