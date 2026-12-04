-- Prove2me | solution 1 for GlobalTheory.Proof.ModelAtPrimeToLevel.unifOfModel_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:04:09.937672+00:00
-- url     : https://prove2.me/submissions/8b653fe4-d3c8-45aa-87e8-e989ccb15b99

import Mathlib
import Definitions.hex_92.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_UnifAt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_28.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_UniformizationClosedSplit
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ModelAtBare
import Theorems.hex_4d.hex_dd.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_unifOfModel_iff
import Theorems.hex_bd.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_unifAtInt_of_model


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
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ModelAtPrimeToLevel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.UniformizationClosedSplit
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
namespace GlobalTheory.Proof.ModelAtPrimeToLevel
theorem _root_.solution (hE : ExtVStatement) (hC : Out.CubePullSt) (Xo : Moduli Dw l) (c : Coeff l) :
    UnifOfModel Xo c :=
  (unifOfModel_iff Xo c).2 fun _ _ _ Y h3 T io b hb y I hS =>
    PullbackSections.unifAtInt_of_model hE hC Y h3 T io b hb y.1 I hS
end GlobalTheory.Proof.ModelAtPrimeToLevel
