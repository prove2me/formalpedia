-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.stab_structure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:40:16.889615+00:00
-- url     : https://prove2.me/submissions/f72af542-f08c-463e-b421-47203fd39380

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetFinTwoEqCases
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactRepresentatives
import Definitions.hex_b2.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabiliserSplittingAdelic
import Theorems.hex_de.hex_0e.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_exists_cover
import Theorems.hex_68.hex_a2.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_exists_left_inv
import Theorems.hex_10.hex_b7.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_exists_ker_top
import Theorems.hex_9b.hex_5d.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_topRow_rat
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1e.hex_a5.Thm_GlobalTheory_AdeleCocompactExt_exists_compact_adele_ext
import Theorems.hex_10.hex_95.Thm_GlobalTheory_AdeleCocompact_exists_compact_adele
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_4d.hex_24.Thm_GlobalTheory_CompanionTheory_AdeleTop_adele_top
import Theorems.hex_de.hex_7f.Thm_GlobalTheory_CompanionTheory_SW_HaarCoord_conj_facts
import Theorems.hex_85.hex_9f.Thm_GlobalTheory_CompanionTheory_SW_WittE_IsIsom_comp
import Theorems.hex_13.hex_af.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_actW_iotaR
import Theorems.hex_d0.hex_00.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_actW_ker
import Theorems.hex_cd.hex_ec.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_continuous_iotaR
import Theorems.hex_3b.hex_b4.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_continuous_matStab
import Theorems.hex_75.hex_78.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_continuous_piR
import Theorems.hex_ca.hex_07.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_iotaR_rat
import Theorems.hex_49.hex_5c.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_piR_iotaR
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_piR_rat
import Theorems.hex_29.hex_27.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_topRow_ker_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_db.hex_91.Thm_GlobalTheory_T_tensor_locally_compact_ring
import Theorems.hex_3e.hex_57.Thm_GlobalTheory_WeilM_IsQuad_algebraMap_injective
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e3.hex_2c.Thm_GroundTheory_Automorphic_SqNorm_mul
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∃ (ι : HA (AF F) σ J →* stabilizer₂ (AF F) σ J) (π : stabilizer₂ (AF F) σ J →* HA (AF F) σ J), Continuous ι ∧ Continuous π ∧ (∀ u, π (ι u) = u) ∧ (∀ u ∈ HFinIn (AF F) σ J, ι u ∈ ratP (AF F) σ J) ∧ (∀ p ∈ ratP (AF F) σ J, π p ∈ HFinIn (AF F) σ J) ∧ (∃ K : Set (stabilizer₂ (AF F) σ J), IsCompact K ∧ ∀ m ∈ π.ker, ∃ γ ∈ ratP (AF F) σ J, π γ = 1 ∧ γ * m ∈ K) ∧ (∀ (k : ℕ) (u : HA (AF F) σ J) (a : Fin 1 → Fin k → AF F ⊗[F] E) (Y : Fin k → Fin M → AF F ⊗[F] E), actW (AF F) σ (hypOne J) (ι u : HA (AF F) σ (hypOne J)) (consA a Y) = consA a (actW (AF F) σ J u Y)) ∧ ∀ (k : ℕ) (Y : Fin k → Fin M → E), LinearIndependent E Y → ∃ l : π.ker → Fin 1 → Fin k → AF F ⊗[F] E, Continuous l ∧ (∀ x y, l (x * y) = l x + l y) ∧ Function.Surjective l ∧ (∀ m : π.ker, (m : stabilizer₂ (AF F) σ J) ∈ ratP (AF F) σ J → l m ∈ ratA (F := F) (E := E) k) ∧ ∀ (m : π.ker) (a : Fin 1 → Fin k → AF F ⊗[F] E), actW (AF F) σ (hypOne J) ((m : stabilizer₂ (AF F) σ J) : HA (AF F) σ (hypOne J)) (consA a (ratTup (AF F) Y)) = consA (a + l m) (ratTup (AF F) Y) := by
  intro F E _ _ _ _ _ σ hσ M J hJ
  obtain ⟨⟨i1, i2, i3⟩, -⟩ := GlobalTheory.CompanionTheory.AdeleTop.adele_top F
  haveI := i1
  haveI := i2
  haveI := i3
  obtain ⟨t1, -, -, -, t5, -⟩ := GlobalTheory.T.tensor_locally_compact_ring F E σ hσ (AF F)
  haveI := t1
  haveI : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
  haveI : ContinuousSMul (AF F) (AF F ⊗[F] E) := IsModuleTopology.toContinuousSMul (AF F) _
  obtain ⟨hinv, δ, hδ, hσδ⟩ := HaarCoord.conj_facts hσ
  have hinj : Function.Injective (inclR (F := F) (E := E) (AF F)) :=
    Algebra.TensorProduct.includeRight_injective (AdeleRing.algebraMap_injective _ _)
  obtain ⟨C, hC, hCc⟩ := GlobalTheory.AdeleCocompactExt.exists_compact_adele_ext F E
  obtain ⟨C₀, hC₀, hC₀c⟩ := GlobalTheory.AdeleCocompact.exists_compact_adele F
  refine ⟨iotaR (AF F) σ J, piR (AF F) σ J, continuous_iotaR _ σ J, continuous_piR _ σ J,
    piR_iotaR _ σ J, fun u hu => iotaR_rat _ σ J hu, fun p hp => piR_rat _ σ J hinj hp,
    exists_cover hinv hJ.1 hσ.2.2.1 hδ hσδ t5 hC hCc hC₀ hC₀c, actW_iotaR _ σ J, ?_⟩
  intro k Y hY
  obtain ⟨D, hD⟩ := exists_left_inv hJ.2 Y hY
  refine ⟨fun m _ j => topRow (matP (AF F) σ J m.1) (ratTup (AF F) Y j), ?_, ?_, ?_, ?_, ?_⟩
  · have hm : Continuous fun m : (piR (AF F) σ J).ker => matP (AF F) σ J m.1 :=
      (continuous_matStab (AF F) σ J).1.comp continuous_subtype_val
    refine continuous_pi fun _ => continuous_pi fun j => ?_
    exact continuous_finset_sum _ fun i _ => (hm.matrix_elem _ _).mul continuous_const
  · intro x y
    funext _ j
    exact topRow_ker_mul (AF F) σ J x y _
  · intro t
    obtain ⟨m, hm⟩ := exists_ker_top (R := AF F) hinv hJ.1 hD (t 0)
    refine ⟨m, ?_⟩
    funext a j
    have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    exact hm j
  · intro m hm
    choose c hc using fun j => topRow_rat hm (Y j)
    exact ⟨fun _ => c, by funext _ j; exact (hc j).symm⟩
  · intro m a
    exact actW_ker (AF F) σ J m a _
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
