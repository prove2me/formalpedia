-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.Inhab.isBun_twistLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:52:42.040333+00:00
-- url     : https://prove2.me/submissions/040ee552-1a65-4e39-b020-b5770b556c96

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Theorems.hex_30.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_isLatOf_latOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped WithZero
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K)
open GlobalTheory.CompanionTheory.Ar.Crv.Inhab
variable (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module (RatFunc k) V]
  [FiniteDimensional (RatFunc k) V]
namespace GlobalTheory.CompanionTheory.Ar.Crv.Inhab
theorem _root_.solution : IsBun (projLine k) (twistLat k V) := by
  refine ⟨fun i => ⟨_, isLatOf_latOf _ i _⟩, Module.finBasis (RatFunc k) V,
    (Set.finite_singleton (show (projLine k).I from none)).subset ?_⟩
  rintro (_ | q) hq
  · rfl
  · exact absurd (isLatOf_latOf _ _ _) hq
end GlobalTheory.CompanionTheory.Ar.Crv.Inhab
