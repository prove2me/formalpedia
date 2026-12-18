-- Prove2me | solution 1 for GlobalTheory.PD.XCover.Overlap.ratioSec_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:21:20.377857+00:00
-- url     : https://prove2.me/submissions/ed1ad6d6-3d0c-4a41-9cef-d3233ac9da21

import Mathlib
import Definitions.hex_f3.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XMemOne
import Definitions.hex_93.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PulledBackProjCoordinateRatioOverlapDiv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory GlobalTheory.PD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PD.XCover
open MvPolynomial HomogeneousLocalization
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.XCover
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory.PD.XCover.Overlap
variable {d : ℕ}
namespace GlobalTheory.PD.XCover.Overlap
theorem _root_.solution (i j : Fin (d + 1)) :
    ratioSec d i j = Proj.awayToSection (homogeneousSubmodule (Fin (d + 1)) ℂ) (X i) (awayRatio i j) := rfl
end GlobalTheory.PD.XCover.Overlap
