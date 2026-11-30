-- Prove2me | solution 1 for GlobalTheory.DescentLocal.cmpY_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:05:58.385416+00:00
-- url     : https://prove2.me/submissions/2c05fc58-7523-42d7-96ce-38e1e7ac3659

import Mathlib
import Definitions.hex_7b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BcDatumNatural

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
open GlobalTheory GlobalTheory.DescentLocal
variable {X U Y X₁ X₂ X₃ : Scheme.{0}} (u : U ⟶ X) (p : Y ⟶ U) {j₁ : X₁ ⟶ X} {j₂ : X₂ ⟶ X}
  {j₃ : X₃ ⟶ X}
namespace GlobalTheory.DescentLocal
theorem _root_.solution (k : X₁ ⟶ X₂) (hk : k ≫ j₂ = j₁) :
    cmpY u p k hk ≫ pullback.fst p (pullback.fst u j₂) = pullback.fst p (pullback.fst u j₁) :=
  pullback.lift_fst _ _ _
end GlobalTheory.DescentLocal
