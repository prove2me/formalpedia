-- Prove2me | solution 1 for LateralTheory.E.DomCoverPf.aicFrac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:41:30.034587+00:00
-- url     : https://prove2.me/submissions/64d3cab2-f520-4a0c-9812-81ea1038e36e

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_02.hex_15.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonDenom
import Definitions.hex_79.hex_e8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailTer
import Definitions.hex_50.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_DomCoverPf
import Theorems.hex_25.hex_93.Thm_UpperTheory_Reformulated_B_Qn19_aicFrac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.DomCoverPf
namespace LateralTheory.E.DomCoverPf
theorem _root_.solution (R L : Type) [CommRing R] [CommRing L] (φ : R →+* L) (hR : AIC R)
    (h : ∀ z : L, ∃ a b : R, IsUnit (φ b) ∧ z * φ b = φ a) : AIC L :=
  _root_.UpperTheory.Reformulated.B.Qn19.aicFrac R L φ hR h
end LateralTheory.E.DomCoverPf
