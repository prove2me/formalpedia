-- Prove2me | solution 1 for GlobalTheory.Proof.ModelAtPrimeToLevel.of_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:20.524351+00:00
-- url     : https://prove2.me/submissions/3df32deb-7bcf-44a8-90a1-ba22c740f5c0

import Mathlib
import Definitions.hex_92.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_UnifAt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_28.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_UniformizationClosedSplit
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ModelAtBare
import Theorems.hex_6d.hex_a1.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_unifAt_iff
import Theorems.hex_4b.hex_b1.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_one_le_rank
import Theorems.hex_aa.hex_29.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_modelAtCore_iff
import Theorems.hex_4f.hex_46.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_unifAtIntLaSt_iff
import Theorems.hex_6a.hex_c0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationClosedSplit_unifAt_of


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
namespace GlobalTheory.Proof.ModelAtPrimeToLevel
theorem _root_.solution (h : Statement) : ModelAtCore ∧ PullbackSections.UnifAtIntLaSt := by
  have key : ∀ (D : D7) (T : Top D), LawsP T → ∀ j : ℕ, InR D j →
      ModelAt (T.Q.Xo j) T.Q.c ∧ UnifOfModel (T.Q.Xo j) T.Q.c :=
    fun D T hT j hj => h _ T.Q.H (T.Q.Dw j) (one_le_rank hT hj) T.Q.l (T.Q.Xo j) T.Q.c
  exact ⟨modelAtCore_iff.2 fun D T hT j hj => (key D T hT j hj).1,
    unifAtIntLaSt_iff.2 fun D T hT j hj =>
      ((unifAt_iff _ _).1 (unifAt_of (key D T hT j hj).1 (key D T hT j hj).2)).1⟩
end GlobalTheory.Proof.ModelAtPrimeToLevel
