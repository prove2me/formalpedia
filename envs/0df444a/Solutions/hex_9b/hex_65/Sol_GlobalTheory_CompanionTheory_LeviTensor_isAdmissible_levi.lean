-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviTensor.isAdmissible_levi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:38:00.091868+00:00
-- url     : https://prove2.me/submissions/41ecfaec-1c6c-4331-a874-f4fdfde502c8

import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquiv
import Definitions.hex_53.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsTensorProductChain
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivProdChosenIrrGLPairDegreeZero
import Definitions.hex_29.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLength
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_e7.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleOfFiniteLengthSubquotients
import Definitions.hex_be.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalOfSmIndFixed
import Definitions.hex_67.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIrreducibleOfFixed
import Definitions.hex_bd.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfSumApplyEqZero
import Definitions.hex_4a.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecomposition
import Theorems.hex_a9.hex_ba.Thm_GlobalTheory_CompanionTheory_AdmFL_isAdmissible_of_hasFiniteLength
import Theorems.hex_83.hex_3d.Thm_GlobalTheory_CompanionTheory_BZInd_inductionFiniteLength
import Theorems.hex_8c.hex_d9.Thm_GlobalTheory_CompanionTheory_LeviAdm_isAdmissible_of_parInd
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_5b.hex_2c.Thm_GroundTheory_Automorphic_hasFiniteLength_of_isIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviTensor
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) {s : ℕ} (d : Fin s → ℕ)
    (τ : IrrRep (Levi k fun a => Fin (d a))) : IsAdmissible τ.ρ := by
  have finiteLengthOfIrredLocal {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V} (h : ρ.IsIrreducible) : GlobalTheory.SmGL.HasFiniteLength ρ := by
    letI : ρ.IsIrreducible := h
    exact GroundTheory.Automorphic.hasFiniteLength_of_isIrreducible (ρ := ρ)
  have h1 := GlobalTheory.CompanionTheory.BZInd.inductionFiniteLength k (Fin s) (Fin (∑ a, d a)) (fun a => Fin (d a))
    (GlobalTheory.CompanionTheory.BZInd.stdE d) τ.V τ.ρ τ.smooth (finiteLengthOfIrredLocal τ.irr)
  have hs := isSmooth_parInd (GlobalTheory.CompanionTheory.BZInd.stdE d) τ.ρ
  exact GlobalTheory.CompanionTheory.LeviAdm.isAdmissible_of_parInd d τ.ρ τ.smooth (GlobalTheory.CompanionTheory.AdmFL.isAdmissible_of_hasFiniteLength _ hs h1 fun W _ _ σ hq hi =>
    hA k _ W σ (GlobalTheory.SmGL.IsSubquotient.isSmooth hq hs) hi)
