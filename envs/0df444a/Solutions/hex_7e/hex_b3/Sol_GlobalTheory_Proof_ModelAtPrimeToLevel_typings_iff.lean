-- Prove2me | solution 1 for GlobalTheory.Proof.ModelAtPrimeToLevel.typings_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:03:49.194234+00:00
-- url     : https://prove2.me/submissions/3bbc0684-48ae-4637-97d4-3677d75b3cc5

import Mathlib
import Definitions.hex_92.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_UnifAt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_28.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_UniformizationClosedSplit
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ModelAtBare
import Theorems.hex_7c.hex_b6.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_modelAtSt_iff
import Theorems.hex_4f.hex_46.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_unifAtIntLaSt_iff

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
theorem _root_.solution : (ModelAtAll ∧ PullbackSections.UnifAtIntLaSt) ↔
    ∀ (D : D7) (T : Top D), LawsP T → ∀ j : ℕ, InR D j →
      (ModelAtPush (T.Q.Xo j) T.Q.c ∧ ModelOverLevelPush (T.Q.Xo j) T.Q.c) ∧ UnifAtFin (T.Q.Xo j) T.Q.c := by
  rw [modelAtSt_iff, unifAtIntLaSt_iff]
  exact ⟨fun H D T h j hj => ⟨H.1 D T h j hj, H.2 D T h j hj⟩,
    fun H => ⟨fun D T h j hj => (H D T h j hj).1, fun D T h j hj => (H D T h j hj).2⟩⟩
end GlobalTheory.Proof.ModelAtPrimeToLevel
