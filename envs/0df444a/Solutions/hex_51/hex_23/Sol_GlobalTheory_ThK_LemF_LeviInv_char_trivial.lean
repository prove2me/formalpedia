-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.LeviInv.char_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:29:02.87149+00:00
-- url     : https://prove2.me/submissions/59104475-46d0-4124-b451-5e4e4974222f

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_f8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLocallyCompact
import Definitions.hex_f7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalMeasurable
import Definitions.hex_1a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFixesIsotropicVector
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_02.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerHaarQuotientSecond
import Theorems.hex_cb.hex_2b.Thm_GlobalTheory_ThK_LemF_LeviInv_eq_zero_of_at
import Theorems.hex_1a.hex_66.Thm_GlobalTheory_ThK_LemF_LeviInv_smul_map_cA
import Theorems.hex_cb.hex_5f.Thm_GlobalTheory_ThK_LemF_LeviInv_compFin_cA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_7c.hex_f8.Thm_Formalism_L2_DIV_sigR_sigR
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_b1.hex_c9.Thm_GlobalTheory_AdelicPointsUnimod_sigR_sigR
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_58.hex_ad.Thm_GlobalTheory_AdelicUnimod_char_eq_one
import Theorems.hex_18.hex_00.Thm_GlobalTheory_AdelicUnimod_generic_of_semilocal
import Theorems.hex_f0.hex_32.Thm_GlobalTheory_AdelicUnimod_sigR_sigR
import Theorems.hex_3b.hex_24.Thm_GlobalTheory_AutFunCompare_mat_mapH
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_cd.hex_d7.Thm_GlobalTheory_GaugeEx_HermMod_sigR_sigR
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_88.hex_83.Thm_GlobalTheory_HermLineZeros_conj_invol
import Theorems.hex_79.hex_8c.Thm_GlobalTheory_HermLineZeros_exists_conj_ne
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_41.hex_aa.Thm_GlobalTheory_SelfDualLatticeCompare_sigR_sigR
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_8b.hex_f0.Thm_GlobalTheory_UnitaryCharacter_char_eq_one
import Theorems.hex_c1.hex_27.Thm_GlobalTheory_UnitaryInjAtPlace_compFin_cA
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.LeviInv
open Matrix GlobalTheory.LeviElem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.LemF.LeviInv
theorem _root_.solution (hcm : IsCMExt F E σ) {n : ℕ} (X : Spc F E n) {M : Matrix (Fin n) (Fin n) E}
    (hM : GlobalTheory.AdelicUnimod.Framed (σ : E →+* E) X.Jᵀ M) (v : Pl F) (χ : UAtSub σ X (evFin F v) →* ℝ≥0)
    (hχ : ∀ g g' : UAtSub σ X (evFin F v), mat g'.1 * incM F M = incM F M * (mat g.1).map (cA σ) → χ g' = χ g)
    (g : UAtSub σ X (evFin F v)) : χ g = 1 := by
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have hss := GlobalTheory.HermLineZeros.conj_invol hcm
  obtain ⟨d, hd⟩ := GlobalTheory.HermLineZeros.exists_conj_ne hcm
  have hF : GlobalTheory.AdelicUnimod.Framed (sigR (Fv F v) σ) (JR (Fv F v) X.Jᵀ) (M.map (inclR (Fv F v))) :=
    hM.map fun _ => rfl
  haveI : IsArtinianRing (Fv F v ⊗[F] E) := IsArtinianRing.of_finite (Fv F v) _
  letI : Algebra ℚ (Fv F v ⊗[F] E) := ((inclR (F := F) (Fv F v)).comp (algebraMap ℚ E)).toAlgebra
  have hgen : GlobalTheory.AdelicUnimod.Generic (sigR (Fv F v) σ) :=
    GlobalTheory.AdelicUnimod.generic_of_semilocal (δ := inclR (Fv F v) (σ d - d)) ((sub_ne_zero.2 hd).isUnit.map _)
      (by
        have : σ (σ d - d) = -(σ d - d) := by rw [map_sub, hss, neg_sub]
        rw [← map_neg, ← this]
        rfl)
  let e := GlobalTheory.LocUnitaryUnimod.locEquiv σ v X
  let χ' : HA (Fv F v) σ X.Jᵀ →* ℝ≥0 := χ.comp e.symm.toMulEquiv.toMonoidHom
  have hmat : ∀ k : UAtSub σ X (evFin F v),
      (HA.mat (Fv F v) σ X.Jᵀ (e k) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) = (mat k.1).map (compFin F E v) :=
    fun k => Matrix.ext fun r s => GlobalTheory.AutFunCompare.mat_mapH σ X.Jᵀ (evFin F v) _ r s
  have h1 := GlobalTheory.AdelicUnimod.char_eq_one (GlobalTheory.AdelicPointsUnimod.sigR_sigR hss) hF hgen χ' (fun x x' h => by
    obtain ⟨k, rfl⟩ := e.surjective x
    obtain ⟨k', rfl⟩ := e.surjective x'
    show χ (e.symm (e k')) = χ (e.symm (e k))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    refine hχ k k' ?_
    have h' : (mat k'.1).map (compFin F E v) * M.map (inclR (Fv F v)) =
        M.map (inclR (Fv F v)) * ((mat k.1).map (compFin F E v)).map (sigR (Fv F v) σ) := by
      rw [← hmat, ← hmat]
      exact h
    have hMv : (incM F M).map (compFin F E v) = M.map (inclR (Fv F v)) := by
      ext i j
      show (evFin F v 1) ⊗ₜ[F] M i j = 1 ⊗ₜ[F] M i j
      rw [map_one]
    have hz : (mat k'.1 * incM F M - incM F M * (mat k.1).map (cA σ)).map (compFin F E v) = 0 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, hMv, h', sub_eq_zero]
      congr 1
      ext i j
      exact (compFin_cA v _).symm
    have hat : At (evFin F v) (mat k'.1 * incM F M - incM F M * (mat k.1).map (cA σ)) := fun u hu => by
      have : mat k'.1 * incM F M - incM F M * (mat k.1).map (cA σ) =
          (mat k'.1 - 1) * incM F M - incM F M * (mat k.1 - 1).map (cA σ) := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.sub_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one]
        abel
      rw [this, smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, smul_map_cA, k'.2 u hu, k.2 u hu,
        Matrix.map_zero _ (map_zero _), Matrix.zero_mul, Matrix.mul_zero, sub_zero]
    rw [← sub_eq_zero]
    ext i j
    exact eq_zero_of_at (fun u hu => congrFun (congrFun (hat u hu) i) j) (congrFun (congrFun hz i) j)) (e g)
  have h2 : χ' (e g) = χ g := congrArg χ (e.symm_apply_apply g)
  exact h2.symm.trans h1
end GlobalTheory.ThK.LemF.LeviInv
