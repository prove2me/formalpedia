-- Prove2me | solution 1 for Gp91.GlobalTheory.BesselProjectorValue.ev_flat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:56:28.059526+00:00
-- url     : https://prove2.me/submissions/803c2cca-2143-41a0-97a9-fdc60ca14d89

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_43.hex_3e.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_CasimirScalarOfCapelliDeterminantEigenvalueImpor
import Definitions.hex_1b.hex_7a.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_FrameWConjMatrixUnitsImports
import Definitions.hex_08.hex_92.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProjectorEntryValueUnderLinearFunctionalStatement
import Definitions.hex_e9.hex_f9.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselLieTriangularVanishingStatement
import Definitions.hex_3e.hex_1e.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselFrameEntryRelationStatement
import Definitions.hex_8c.hex_01.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_QuantumDeterminantEigenvalueStatement
import Definitions.hex_bd.hex_4f.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DualTensorCayleyCompatibleStatement
import Definitions.hex_16.hex_e6.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_SmoothVectorsDiscreteSeriesGlModuleStatement
import Definitions.hex_a1.hex_27.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitCasimirEigenvalueOnDualTensorSummandStatement
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_6f.hex_93.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DualTensorBesselMoment
import Theorems.hex_5c.hex_99.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_sq
import Theorems.hex_86.hex_6d.Thm_Gp91_GlobalTheory_BesselProjectorValue_star_Hpk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory
open Gp91.GlobalTheory.BesselProjectorValue
theorem solution {k r : ℕ} (R : Rep k r) (f : Fin (2 * r + k + 1) → ℂ) (x : Fin (2 * r + k + 1) → R.H) :
    ev (Formalism.QuantumDeterminants.Hpk k r) R (flat k r f) x = ∑ j, f j • x j := by
  unfold ev
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have h1 : ∀ i, star (flat k r f i) = ∑ p, f p * Formalism.QuantumDeterminants.Hpk k r p i := by
    intro i
    simp [flat, Formalism.QuantumDeterminants.herm, dotProduct, Matrix.mulVec_single_one, Matrix.col, star_Hpk]
  simp only [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h2 : ∀ p, ∑ i, f p * Formalism.QuantumDeterminants.Hpk k r p i * Formalism.QuantumDeterminants.Hpk k r i j = f p * (1 : Mx k r) p j := by
    intro p
    rw [← Formalism.QuantumDeterminants.GBasic.Hpk_sq k r, Matrix.mul_apply, Finset.mul_sum]
    simp only [mul_assoc]
  simp only [h2, Matrix.one_apply]
  simp
