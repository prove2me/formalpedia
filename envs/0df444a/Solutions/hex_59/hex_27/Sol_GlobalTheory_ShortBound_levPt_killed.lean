-- Prove2me | solution 1 for GlobalTheory.ShortBound.levPt_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:16:04.921317+00:00
-- url     : https://prove2.me/submissions/4a381fb7-7d54-4ffa-aad0-8eedf931c643

import Mathlib
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_dc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AdmissibleColumnsLeAndHarmonicMapCover
import Definitions.hex_d3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ModuliUnivEtaKilled
import Definitions.hex_3a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HalfPrincipalAndSplit
import Definitions.hex_44.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EqZeroOfComplex
import Definitions.hex_e7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValuationLowerBoundHostFieldAllPlaces
import Definitions.hex_07.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TotalDegreeLeOfRowDeg
import Definitions.hex_f2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CardFunLevQ
import Definitions.hex_58.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortValueBoundOfCoprime
import Definitions.hex_99.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortBoundOfTrivAt
import Definitions.hex_42.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvROfFrMapFromTest
import Definitions.hex_f9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfCastDvd
import Definitions.hex_9a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsIntegralZpowOfPowEqOne
import Definitions.hex_ab.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EmbEqOfInPsi
import Definitions.hex_3a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightOnDatum
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_af.hex_56.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortGeneratorPlaceValuationBoundProof
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_48.hex_ee.Thm_GlobalTheory_moduli_univ_eta_killed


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.ShortBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
namespace GlobalTheory.ShortBound
theorem _root_.solution (Xo : Moduli Dw l) {S : Type} [CommRing S] (x : Sp S ⟶ Xo.X) (a : Dw.La) :
    KilledBy Xo l.Mb (levPt Xo x a) := by
  intro b hb
  have := (GlobalTheory.moduli_univ_eta_killed GlobalTheory.firstFiveLaws.1 E H Dw l Xo a).1 b hb
  rw [levPt, Category.assoc, this, MonObj.comp_one]
end GlobalTheory.ShortBound
