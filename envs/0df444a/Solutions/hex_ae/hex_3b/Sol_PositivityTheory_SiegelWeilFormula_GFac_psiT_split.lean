-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.GFac.psiT_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:32:39.485539+00:00
-- url     : https://prove2.me/submissions/b09e0ea9-4777-40ed-86ac-9a8b05e2f18f

import Definitions.hex_36.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_TupSplit
import Definitions.hex_f6.hex_fc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_AlgebraMapMemIntE
import Definitions.hex_65.hex_aa.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_EvalVSingleVSame
import Definitions.hex_cd.hex_26.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_TrPairGramFE
import Definitions.hex_fe.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicCharacterLocalComponent
import Definitions.hex_3d.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_SelfDualMeasureLatticeOne
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_a8.hex_92.Thm_GlobalTheory_DoublingEv_IsTame_comp
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_99.hex_e9.Thm_P2M_PositivityTheory_SiegelWeilFormula_GFac_hermV_val__584d77899ebc
import Theorems.hex_02.hex_e5.Thm_PositivityTheory_SiegelWeilFormula_GFac_eventually_good
import Theorems.hex_03.hex_51.Thm_PositivityTheory_SiegelWeilFormula_GFac_hermInf_val
import Theorems.hex_68.hex_76.Thm_PositivityTheory_SiegelWeilFormula_GFac_herm_entries
import Theorems.hex_1e.hex_cb.Thm_PositivityTheory_SiegelWeilFormula_GFac_psi_split
import Theorems.hex_89.hex_64.Thm_PositivityTheory_SiegelWeilFormula_GFac_trPair_T_fE
import Theorems.hex_ec.hex_41.Thm_PositivityTheory_SiegelWeilFormula_GFac_trPair_int
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GFac
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter
open PositivityTheory.SiegelWeilFormula.Gen
open GlobalTheory.CompanionTheory.SiegelND.Coef (hermInf hermFin hermV latH intH)
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.SiegelWeilFormula.GFac
theorem _root_.solution (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) {d M n : ℕ} (bs : Module.Basis (Fin d) F E)
    (J : Matrix (Fin M) (Fin M) E) (T : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ) (hψ : IsCharAF F ψ) :
    ∃ S₀ : Finset (HeightOneSpectrum (𝓞 F)), ∀ S, S₀ ⊆ S → ∀ b ∈ UH σ bs n S,
      ψ (-trPair (AF F) (T.map (inclR (AF F))) (b : Matrix (Fin n) (Fin n) (AF F ⊗[F] E))) =
        psiInf F ψ (-trPair (Ainf F) (T.map (inclR (Ainf F)))
          (hermInf σ b : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E))) *
        ∏ v ∈ S, psiV F ψ v (-trPair (Fv F v) (T.map (inclR (Fv F v)))
          (hermV σ v (hermFin σ b) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) := by
  classical
  obtain ⟨Sψ, hSψ⟩ := psi_split ψ hψ
  have hfin := Filter.eventually_cofinite.1 (eventually_good σ hCM bs J T)
  refine ⟨Sψ ∪ hfin.toFinset, fun S hS b hb => ?_⟩
  have hgood : ∀ v, v ∉ S → Good σ bs J T v := fun v hv => by
    by_contra h
    exact hv (hS (Finset.mem_union_right _ (hfin.mem_toFinset.2 h)))
  have hcomp : ∀ v, evalV F v (sndA F (-trPair (AF F) (T.map (inclR (AF F))) (b : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)))) =
      -trPair (Fv F v) (T.map (inclR (Fv F v))) (hermV σ v (hermFin σ b) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) := by
    intro v
    have h3 := trPair_T_fE bs ((evalV F v).comp (sndA F)) T (b : Matrix (Fin n) (Fin n) (AF F ⊗[F] E))
    rw [AlgHom.comp_apply] at h3
    rw [map_neg, map_neg, h3, hermV_val']
  have hinf : fstA F (-trPair (AF F) (T.map (inclR (AF F))) (b : Matrix (Fin n) (Fin n) (AF F ⊗[F] E))) =
      -trPair (Ainf F) (T.map (inclR (Ainf F))) (hermInf σ b : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) := by
    rw [map_neg, trPair_T_fE bs (fstA F) T, hermInf_val]
    rfl
  have hint : ∀ v, v ∉ S → evalV F v (sndA F (-trPair (AF F) (T.map (inclR (AF F)))
      (b : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)))) ∈ v.adicCompletionIntegers F := by
    intro v hv
    rw [hcomp v]
    have hbv : hermV σ v (hermFin σ b) ∈ latH σ bs v n := hb v hv
    exact neg_mem (trPair_int σ bs J T v (hgood v hv) _ _ (fun i j => (hgood v hv).hT i j)
      (herm_entries σ hCM bs J T v (hgood v hv) _ hbv))
  rw [hSψ S (fun v hv => hS (Finset.mem_union_left _ hv)) _ hint, hinf]
  congr 1
  exact Finset.prod_congr rfl fun v _ => by rw [hcomp v]
end PositivityTheory.SiegelWeilFormula.GFac
