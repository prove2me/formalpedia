-- Prove2me | solution 1 for GlobalTheory.Proof.ModelAtPrimeToLevel.unifAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:43:42.441533+00:00
-- url     : https://prove2.me/submissions/ff0a360d-0d31-494d-a366-c2bf1ad467ac

import Mathlib
import Definitions.hex_92.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_UnifAt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_28.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_UniformizationClosedSplit
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ModelAtBare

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
variable (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.Proof.ModelAtPrimeToLevel
theorem _root_.solution : UnifAt Xo c ↔ UnifAtFin Xo c ∧ UnifAtInf Xo c := by
  constructor
  · intro h
    exact ⟨fun la hla T io e ho _ => h la hla T io e ho, fun la hla T io e ho _ => h la hla T io e ho⟩
  · rintro ⟨h₁, h₂⟩ la hla T io e ho
    by_cases hT : T.FinRes
    · exact h₁ la hla T io e ho hT
    · exact h₂ la hla T io e ho hT
end GlobalTheory.Proof.ModelAtPrimeToLevel
