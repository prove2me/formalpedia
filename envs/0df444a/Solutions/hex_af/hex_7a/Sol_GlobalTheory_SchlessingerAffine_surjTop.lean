-- Prove2me | solution 1 for GlobalTheory.SchlessingerAffine.surjTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:01:52.346899+00:00
-- url     : https://prove2.me/submissions/c2368930-2029-48a6-9f3a-7c7d41a8a595

import Mathlib
import Definitions.hex_11.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPushoutAppLEOfIsPullbackOfIsAffine
import Definitions.hex_29.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchlessingerFlatFibreProductStatement
import Definitions.hex_d9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FerrandPushoutAffineFlatAndPushouts
import Theorems.hex_b0.hex_71.Thm_GlobalTheory_SchlessingerAffine_appTop_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTheory GlobalTheory.SchlessingerAffine
namespace GlobalTheory.SchlessingerAffine
theorem _root_.solution {R S : CommRingCat.{0}} (f : R ⟶ S) (h : Function.Surjective f) :
    Function.Surjective (Spec.map f).appTop := by
  rw [appTop_eq]
  have h1 := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.surjective
  have h2 := (Scheme.ΓSpecIso S).symm.commRingCatIsoToRingEquiv.surjective
  exact (h2.comp h).comp h1
end GlobalTheory.SchlessingerAffine
