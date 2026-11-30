-- Prove2me | solution 1 for GlobalTheory.JR.EtFacts.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T23:29:52.803897+00:00
-- url     : https://prove2.me/submissions/f9b0ef48-6b34-46f1-9ca5-e96675ec5f43

import Mathlib
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_e8.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuadraticStarStructure
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteNormedAlgebraEqModuleTopology
import Definitions.hex_5c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyMeasAndReps
import Definitions.hex_a4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteUnitsQuotSqFiniteEtaleHermitianPairStatement
import Definitions.hex_39.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AddHaarProperSubmoduleEqZeroModuleTopologyStatement
import Definitions.hex_f9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubringEqOKStatement
import Definitions.hex_71.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactFiniteEtaleHermitianPairOKStatement
import Definitions.hex_84.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenFiniteEtaleHermitianPairOKStatement
import Definitions.hex_47.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleHermitianPairStructureFacts
import Theorems.hex_82.hex_a6.Thm_GlobalTheory_JR_EtFacts_eta_NL
import Theorems.hex_55.hex_3f.Thm_GlobalTheory_JR_EtFacts_eta_neg_one
import Theorems.hex_e1.hex_70.Thm_GlobalTheory_JR_EtFacts_finite_quot
import Theorems.hex_db.hex_a3.Thm_GlobalTheory_JR_EtFacts_finite_reps_exists
import Theorems.hex_97.hex_d7.Thm_GlobalTheory_JR_EtFacts_finite_of_reps
import Theorems.hex_4b.hex_e3.Thm_GlobalTheory_JR_EtFacts_nonunits_null
import Theorems.hex_84.hex_2a.Thm_GlobalTheory_JR_EtMeas_eq_zero_of_trace
import Theorems.hex_50.hex_4f.Thm_GlobalTheory_JR_Et_quadratic_structure
import Theorems.hex_b1.hex_67.Thm_GlobalTheory_T_exists_subring_eq_OK
import Theorems.hex_8e.hex_a4.Thm_GlobalTheory_T_finite_units_quot_sq_finiteEtaleHermitianPair
import Theorems.hex_d6.hex_01.Thm_GlobalTheory_T_isCompact_finiteEtaleHermitianPair_OK
import Theorems.hex_84.hex_2e.Thm_GlobalTheory_T_isOpen_finiteEtaleHermitianPair_OK
import Theorems.hex_eb.hex_07.Thm_GlobalTheory_isOpenUnits_and_eventually_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E]
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.EtFacts
namespace GlobalTheory.JR.EtFacts
theorem _root_.solution : ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E] [Unram F E] (A : Et F E), (∀ y : A.L, algebraMap A.K A.L (A.NL y) = y * star y) ∧ (∀ y : A.L, algebraMap A.K A.L (Algebra.trace A.K A.L y) = y + star y) ∧ (Algebra.traceForm F A.K).Nondegenerate ∧ (∀ y : A.L, IsUnit y → A.etaK (A.NL y) = 1) ∧ A.etaK (-1) = 1 ∧ (∀ᶠ v in 𝓝 (1 : A.K), ∃ s : A.K, s ^ 2 = v) ∧ (∃ S : Set A.Kˣ, S.Finite ∧ A.IsReps S) ∧ (∀ S : Set A.Kˣ, A.IsReps S → S.Finite) ∧ (∀ μ : Measure A.K, μ.IsAddHaarMeasure → μ {t | ¬ IsUnit t} = 0) ∧ IsOpen A.OK ∧ IsCompact A.OK ∧ ∃ R : Subring A.K, (R : Set A.K) = A.OK := by
  intro F E _ _ _ _ U A
  have := U.charZero; have := U.lcF
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨-, -, hN, htr, -⟩ := GlobalTheory.JR.Et.quadratic_structure F E A
  have hq := finite_quot A (GlobalTheory.T.finite_units_quot_sq_finiteEtaleHermitianPair F E A)
  refine ⟨hN, htr, ⟨fun x hx => ?_, fun x hx => ?_⟩, fun y _ => eta_NL A y, eta_neg_one A,
    (GlobalTheory.isOpenUnits_and_eventually_sq F A.K).2, finite_reps_exists A hq, finite_of_reps A hq,
    nonunits_null A, GlobalTheory.T.isOpen_finiteEtaleHermitianPair_OK F E A, GlobalTheory.T.isCompact_finiteEtaleHermitianPair_OK F E A, GlobalTheory.T.exists_subring_eq_OK F E A⟩
  · exact EtMeas.eq_zero_of_trace F A.K x fun y => by simpa using hx y
  · exact EtMeas.eq_zero_of_trace F A.K x fun y => by simpa [mul_comm] using hx y
end GlobalTheory.JR.EtFacts
