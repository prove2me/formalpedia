-- Prove2me | solution 1 for GlobalTheory.CompHS.finrank_eq_two_mul_nPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:00:35.876437+00:00
-- url     : https://prove2.me/submissions/55b44ff6-6655-4f85-a0aa-2ba96d0f4a68

import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_a6.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeDegreeEqNegLogFrameHeightStatement
import Definitions.hex_d0.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegreeLieLatticeHermitianInvariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_b9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeSupLatticeComponentEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHS
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
namespace GlobalTheory.CompHS
theorem _root_.solution : Module.finrank ℚ K = 2 * Formalism.HN.nPl K := by
  rw [IsTotallyComplex.finrank, Formalism.HN.nPl, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
end GlobalTheory.CompHS
