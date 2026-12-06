-- Prove2me | solution 1 for GlobalTheory.CompactHowe.LastStep.exists_it
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:39:43.811372+00:00
-- url     : https://prove2.me/submissions/68681f37-78a4-428f-ac85-4c8f2a720ac4

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_06.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumCharacterPositiveDefiniteSourceStatement
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalHoweContractionCompactUnitaryStatement
import Definitions.hex_f9.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivariantPiTensorPolynomialBilinearStatement
import Definitions.hex_01.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AllPositiveModelFiniteDimensionalCompactTypeStatement
import Definitions.hex_24.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZerosStatement
import Definitions.hex_d8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorBasisChangeEqSubstitutionStatement
import Definitions.hex_45.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsOfThetaDatumInjectiveStatement
import Definitions.hex_b1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealIntertwinerOfCompactGroupIntertwinerStatement
import Definitions.hex_c0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastThetaChainStepExponentsAndNonzeroVacuumStatement
import Definitions.hex_fc.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLastStepRealIntertwiner
import Theorems.hex_63.hex_e6.Thm_GlobalTheory_CompactHowe_LastStep_inFr_mem
import Theorems.hex_1f.hex_60.Thm_GlobalTheory_CompactHowe_LastStep_totalDegree_polAct
import Theorems.hex_f8.hex_8c.Thm_GlobalTheory_CompactHowe_LastStep_om_ptOf
import Theorems.hex_72.hex_4e.Thm_GlobalTheory_CompactHowe_LastStep_compAt_atTau
import Theorems.hex_ae.hex_d3.Thm_GlobalTheory_CompactHowe_LastStep_compAt_one
import Theorems.hex_d9.hex_f1.Thm_GlobalTheory_CompactHowe_LastStep_map_update
import Theorems.hex_1d.hex_8b.Thm_P2M_GlobalTheory_CompactHowe_LastStep_map_one__f1c0abeede7c
import Theorems.hex_e1.hex_65.Thm_GlobalTheory_CompactHowe_LastStep_update_mem
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_59.hex_97.Thm_GlobalTheory_CompactIntertwiner_one_mem_UH
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_14.hex_5b.Thm_GlobalTheory_PointAtPlaceHom_atTau_mem
import Theorems.hex_c7.hex_03.Thm_GlobalTheory_PointAtPlaceHom_one_mem_UH
import Theorems.hex_0c.hex_3e.Thm_GlobalTheory_T_allPositive_model_finiteDimensional_compactType
import Theorems.hex_d5.hex_b6.Thm_GlobalTheory_T_exists_equivariant_piTensor_polynomialBilinear
import Theorems.hex_cd.hex_e6.Thm_GlobalTheory_T_exists_local_howe_contraction_compact_unitary
import Theorems.hex_51.hex_0a.Thm_GlobalTheory_T_exists_realIntertwiner_of_compactGroup_intertwiner
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_T_fockVectorsOfThetaDatum_injective
import Theorems.hex_69.hex_2f.Thm_GlobalTheory_T_lastStep_parameters_partition_extended_by_zeros
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_17.hex_6e.Thm_GlobalTheory_WeilVacMove_compAt_one
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompactHowe GlobalTheory.CompactHowe.LastStep
variable {D : D7} {V W : HSp D} {S S' : D.what₂.Tau → SPar}
open Classical
namespace GlobalTheory.CompactHowe.LastStep
theorem _root_.solution (k : Fin D.R.m) (hk : (k : ℕ) + 1 = D.R.m) (a : ℕ) (ha : a = k) (hV : V.SigOK) (hW : W.SigOK)
    (rV : V.rank = D.R.r + k * D.R.t) (rW : W.rank = V.rank + D.R.t)
    (M : DSModel V (parB (Ptw D) a)) (M' : DSModel W (parB (Ptw D) D.R.m)) (θ : InfFam D) (hθ : IsInfFam θ)
    (ψ : AddChar (AF D.host.F) ℂ) :
    ∃ It : PolF D W.rank V.rank →ₗ[ℂ] SmT M' →ₗ[ℂ] SmT M,
      ∀ ω f, IsStepWeil k ψ V W ω → IsVacVec ψ θ M M' f → IsItW θ M M' ω (ptOf ψ θ M M' f) It := by
  subst ha
  have hp := fun τ => GlobalTheory.T.lastStep_parameters_partition_extended_by_zeros D k τ V.rank W.rank (M.lam τ) (M.ε τ) (M'.lam τ) (M'.ε τ) hk rV rW (M.enum τ) (M'.enum τ)
  have hε := fun τ => (hp τ).1
  have hε' := fun τ => (hp τ).2.1
  choose x₁ x₃ h1 h3 hn ν n1 n2 n3 n4 using fun τ => (hp τ).2.2
  have m := fun τ => GlobalTheory.T.allPositive_model_finiteDimensional_compactType D V _ M τ (hε τ)
  have m' := fun τ => GlobalTheory.T.allPositive_model_finiteDimensional_compactType D W _ M' τ (hε' τ)
  have hl := fun τ =>
    haveI := (m τ).1
    haveI := (m' τ).1
    GlobalTheory.T.exists_local_howe_contraction_compact_unitary W.rank V.rank (hn τ) (ν τ) (x₁ τ) (x₃ τ) _ _ (M.H τ) (M.σ τ) (M'.H τ) (M'.σ τ) (n1 τ) (n2 τ) (n3 τ) (n4 τ)
      (m τ).2.2.1 (m τ).2.2.2 (m' τ).2.2.1 (m' τ).2.2.2
  choose I I0 hI using hl
  obtain ⟨J, J0, hJ⟩ := GlobalTheory.T.exists_equivariant_piTensor_polynomialBilinear D.what₂.Tau W.rank V.rank M'.H M.H I I0
  have key : ∀ (g : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (h : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ),
      (∀ τ, g τ ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) → (∀ τ, h τ ∈ Formalism.QuantumDeterminants.UH (gramAt D W τ)) → ∀ φ x,
      J (polAct M M' x₁ x₃ g h φ) (PiTensorProduct.map (fun τ => (M'.σ τ (inFr M' τ (h τ)) : M'.H τ →ₗ[ℂ] M'.H τ)) x) =
        PiTensorProduct.map (fun τ => (M.σ τ (inFr M τ (g τ)) : M.H τ →ₗ[ℂ] M.H τ)) (J φ x) := fun g h hg hh =>
    hJ _ _ _ _ _ fun τ P v => hI τ _ (hε' τ ▸ inFr_mem M' τ (hh τ)) _ (hε τ ▸ inFr_mem M τ (hg τ)) P v
  obtain ⟨It, hIt⟩ := GlobalTheory.T.exists_realIntertwiner_of_compactGroup_intertwiner D V W _ _ θ M M' J
    (fun τ g => polAct M M' x₁ x₃ (Function.update (fun _ => 1) τ g) fun _ => 1)
    (fun τ h => polAct M M' x₁ x₃ (fun _ => 1) (Function.update (fun _ => 1) τ h)) hθ
    (fun τ => ⟨(m τ).1, (m τ).2.1⟩) (fun τ => ⟨(m' τ).1, (m' τ).2.1⟩) J0
    (fun _ _ _ => totalDegree_polAct _ _ _ _ _ _ _) (fun _ _ _ => totalDegree_polAct _ _ _ _ _ _ _)
    (fun τ g hg φ x => by
      have := key _ (fun _ => 1) (update_mem τ hg) (fun _ => GlobalTheory.PointAtPlaceHom.one_mem_UH _) φ x
      rwa [map_update, map_one'] at this)
    (fun τ h hh φ x => by
      have := key (fun _ => 1) _ (fun _ => GlobalTheory.PointAtPlaceHom.one_mem_UH _) (update_mem τ hh) φ x
      rwa [map_update, map_one'] at this)
  refine ⟨It, fun ω f hω hf => hIt ω (pureTensorO ψ θ V W (cart M) (cart M') (onb M) (onb M') f)
    (GlobalTheory.T.fockVectorsOfThetaDatum_injective D V W _ _ ψ θ M M' f hω.choose_spec.choose_spec.1.std hθ hf) (fun τ g hg φ => ?_) fun τ h hh φ => ?_⟩
  · have := om_ptOf hθ hV hW M M' hε hε' x₁ x₃ h1 h3 hω hf (GlobalTheory.PointAtPlaceHom.atTau_mem (θ := θ) V τ g) (one_mem _) φ
    rwa [compAt_atTau hθ τ hg, compAt_one] at this
  · have := om_ptOf hθ hV hW M M' hε hε' x₁ x₃ h1 h3 hω hf (one_mem _) (GlobalTheory.PointAtPlaceHom.atTau_mem (θ := θ) W τ h) φ
    rwa [compAt_atTau hθ τ hh, compAt_one] at this
end GlobalTheory.CompactHowe.LastStep
