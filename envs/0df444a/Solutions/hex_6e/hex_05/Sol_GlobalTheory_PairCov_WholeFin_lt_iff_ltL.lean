-- Prove2me | solution 1 for GlobalTheory.PairCov.WholeFin.lt_iff_ltL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:16:32.450551+00:00
-- url     : https://prove2.me/submissions/0b3ddded-104c-44d4-9012-3099dedc3b01

import Mathlib
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBaseIff
import Definitions.hex_c5.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrNormOfTri
import Definitions.hex_14.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUnique
import Definitions.hex_b7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairCoverHodgeHeight
import Theorems.hex_a7.hex_5c.Thm_GlobalTheory_PairCov_WholeFin_LtL_asymm
import Theorems.hex_5c.hex_5f.Thm_GlobalTheory_PairCov_WholeFin_pairwise_ltL
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TwoLat GlobalTheory.FlagCov
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairCov GlobalTheory.PairCov.WholeFin
open GlobalTheory.ShFam.Pad.Guard GlobalTheory.BcRead.FinPl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} {Oz : Type} [CommRing Oz]
  {β : Oz →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β}
namespace GlobalTheory.PairCov.WholeFin
theorem _root_.solution (a b : Fin (letters Dw).length) : a < b ↔ LtL ((letters Dw).get a) ((letters Dw).get b) := by
  have h := List.pairwise_iff_get.1 (pairwise_ltL (Dw := Dw))
  refine ⟨h a b, fun g => ?_⟩
  rcases lt_trichotomy a b with e | rfl | e
  · exact e
  · exact absurd g g.asymm
  · exact absurd g (h b a e).asymm
end GlobalTheory.PairCov.WholeFin
