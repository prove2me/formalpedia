-- Prove2me | solution 1 for UpperTheory.V.WeylC.position_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:04:29.936289+00:00
-- url     : https://prove2.me/submissions/b0c58301-dedb-4460-b1a5-179809819b59

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_b7.hex_ab.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProjectionCompact
import Definitions.hex_b9.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_AlgInfCharIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open UpperTheory UpperTheory.V UpperTheory.V.WeylC
variable {T κ : Type} [Fintype T] [DecidableEq T] [Fintype κ] [DecidableEq κ]
namespace UpperTheory.V.WeylC
theorem _root_.solution (t : T) (A : Matrix κ κ ℂ) (f g : T → κ) :
    intersection_update_fsHerm_neg_one t A f g = A (f t) (g t) * ∏ s ∈ Finset.univ.erase t, (1 : Matrix κ κ ℂ) (f s) (g s) :=
  piK_mulSingle t A f g
end UpperTheory.V.WeylC
