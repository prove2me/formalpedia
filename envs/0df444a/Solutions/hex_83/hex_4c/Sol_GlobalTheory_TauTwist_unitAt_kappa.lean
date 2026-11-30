-- Prove2me | solution 1 for GlobalTheory.TauTwist.unitAt_kappa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:47:30.849596+00:00
-- url     : https://prove2.me/submissions/f0478a4a-bc35-401a-8c67-5838aca286ca

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
variable {n : ℕ} (hc : ∀ y, D.c y ^ n = 1)
include hc
namespace GlobalTheory.TauTwist
theorem _root_.solution (a b : D.X) {y : (TK R).left} {J} (hJ : Good D.P.L y J) :
    unitAt (𝟙 (TK R).left) y (kappa hc a b) = val (D.tau (n • a) (n • b)) (𝟙 (TK R).left) y J :=
  ((exists_tau_const hc a b).choose_spec y J hJ).symm
end GlobalTheory.TauTwist
