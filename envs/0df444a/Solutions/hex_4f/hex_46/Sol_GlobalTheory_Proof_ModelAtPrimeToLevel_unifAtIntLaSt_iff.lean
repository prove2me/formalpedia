-- Prove2me | solution 1 for GlobalTheory.Proof.ModelAtPrimeToLevel.unifAtIntLaSt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:52:42.464054+00:00
-- url     : https://prove2.me/submissions/e4b9e647-51b1-4b73-8a46-3f849855f99f

import Mathlib
import Definitions.hex_92.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_UnifAt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_28.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_UniformizationClosedSplit
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ModelAtBare
import Theorems.hex_0d.hex_9d.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_primeToLevel_iff
import Theorems.hex_4a.hex_5c.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_levelA_eq_one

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
theorem _root_.solution : PullbackSections.UnifAtIntLaSt ↔
    ∀ (D : D7) (T : Top D), LawsP T → ∀ j : ℕ, InR D j → UnifAtFin (T.Q.Xo j) T.Q.c := by
  refine forall_congr' fun D => forall_congr' fun T => forall_congr' fun h => forall_congr' fun j =>
    forall_congr' fun _ => ?_
  constructor
  · intro H la hla Tc io e ho hT y I hS
    exact H Tc io y e la ho hT ((primeToLevel_iff _ (levelA_eq_one h) la).1 hla) I hS
  · intro H Tc io y e la ho hT hla I hS
    exact H la ((primeToLevel_iff _ (levelA_eq_one h) la).2 hla) Tc io e ho hT y I hS
end GlobalTheory.Proof.ModelAtPrimeToLevel
