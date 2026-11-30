-- Prove2me | solution 1 for GlobalTheory.TauTwist.val_canGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:22:39.065378+00:00
-- url     : https://prove2.me/submissions/380018c1-a6b1-4e06-ae07-f311b0a6f95e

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
theorem _root_.solution (y y' : D.X) (T : Over (Sp R)) {z : T.left} {J} (hJ : Good D.P.L z J) :
    val (canGen hc y y') (toUnit T).left z J = cubN (th D z J) n 1 (cP D T y) (cP D T y') ^ n :=
  (exists_canGen hc y y').choose_spec.2 T z J hJ
end GlobalTheory.TauTwist
