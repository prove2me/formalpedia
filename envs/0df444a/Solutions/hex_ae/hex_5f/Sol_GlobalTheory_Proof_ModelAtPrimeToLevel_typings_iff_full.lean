-- Prove2me | solution 1 for GlobalTheory.Proof.ModelAtPrimeToLevel.typings_iff_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:54:00.495045+00:00
-- url     : https://prove2.me/submissions/f7f7aa02-808b-419a-a2ea-8d1d805e5db3

import Mathlib
import Definitions.hex_92.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_UnifAt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_28.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_UniformizationClosedSplit
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ModelAtBare
import Theorems.hex_6d.hex_a1.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_unifAt_iff
import Theorems.hex_a1.hex_04.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_typings_iff_core
import Theorems.hex_5c.hex_a3.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_unifOfModel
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
theorem _root_.solution : (ModelAtCore ∧ PullbackSections.UnifAtIntLaSt) ↔
    ∀ (D : D7) (T : Top D), LawsP T → ∀ j : ℕ, InR D j →
      ModelAt (T.Q.Xo j) T.Q.c ∧ UnifOfModel (T.Q.Xo j) T.Q.c := by
  rw [typings_iff_core]
  exact ⟨fun H D T h j hj => ⟨(H D T h j hj).1, unifOfModel _ _⟩,
    fun H D T h j hj => ⟨(H D T h j hj).1,
      ((unifAt_iff _ _).1 (unifAt_of (H D T h j hj).1 (H D T h j hj).2)).1⟩⟩
end GlobalTheory.Proof.ModelAtPrimeToLevel
