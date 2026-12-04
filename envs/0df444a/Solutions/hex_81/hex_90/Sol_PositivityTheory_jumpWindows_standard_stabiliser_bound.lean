-- Prove2me | solution 1 for PositivityTheory.jumpWindows.standard_stabiliser_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:43:16.292792+00:00
-- url     : https://prove2.me/submissions/da2bbc48-b1b4-425e-af0d-5088ddd22457

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_87.hex_0b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_CornerGLContinuity
import Theorems.hex_db.hex_53.Thm_PositivityTheory_jumpWindows_CornerGLContinuity_cornerGL_blkU
import Theorems.hex_aa.hex_f9.Thm_PositivityTheory_jumpWindows_CornerGLContinuity_cLoc_eq
import Theorems.hex_ad.hex_63.Thm_PositivityTheory_jumpWindows_CornerGLContinuity_gf_ext
import Theorems.hex_35.hex_84.Thm_PositivityTheory_jumpWindows_CornerGLContinuity_locGL_mul_comm
import Theorems.hex_7c.hex_cf.Thm_PositivityTheory_jumpWindows_CornerGLContinuity_map_pLoc_prod
import Theorems.hex_08.hex_0f.Thm_PositivityTheory_jumpWindows_CornerGLContinuity_continuous_glmap
import Theorems.hex_81.hex_56.Thm_P2M_PositivityTheory_jumpWindows_CornerGLContinuity_continuous_cornerGL__2aa479c81cb2
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a3.hex_d7.Thm_GlobalTheory_CuspRep_continuous_infEq
import Theorems.hex_bc.hex_d4.Thm_GlobalTheory_CuspRep_pLoc_locGL
import Theorems.hex_97.hex_cb.Thm_GlobalTheory_CuspRep_pLoc_locGL_of_ne
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_08.hex_6a.Thm_GlobalTheory_QNorm_NormOpen_continuous_eval
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_UnitarySplit_ga_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows
open CornerGLContinuity
namespace PositivityTheory.jumpWindows
theorem _root_.solution : G0 := by
  intro E _ _ _ a
  have hpInf : Continuous (pInf E) :=
    (continuous_pi fun w =>
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).continuous.comp
        (continuous_apply w)).comp continuous_fst
  have hpLoc : ∀ w : Pl E, Continuous (pLoc E w) := fun w =>
    RestrictedProduct.continuous_eval (R := fun v : HeightOneSpectrum (𝓞 E) => v.adicCompletion E)
      (A := fun v => (v.adicCompletionIntegers E : Set (v.adicCompletion E))) w
  have hfin : Continuous (finGL E a) :=
    continuous_cornerGL' _ (continuous_const.prodMk continuous_id :
      Continuous fun x : Af E => ((0, x) : InfiniteAdeleRing E × Af E))
  have hinf : Continuous (infGL E a) :=
    continuous_cornerGL' _ ((continuous_infEq E).prodMk continuous_const :
      Continuous fun x : Cinf E => ((infEq E x, 0) : InfiniteAdeleRing E × Af E))
  refine ⟨fun y => pInf_infGL y, fun w y => ?_, fun w u => pInf_finGL _, fun w u => ?_,
    fun w v u hvw => ?_, fun g h h1 h2 => ?_, fun g hg y => ?_, fun w g hg u => ?_,
    fun k y => cornerGL_blkU _ k y, fun w k y => ?_, fun S g => ?_, ?_, fun w => ?_, fun w => ?_, hinf⟩
  · rw [cLoc_eq, pFin_infGL, map_one]
  · rw [cLoc_eq, fl, MonoidHom.comp_apply, pFin_finGL, pLoc_locGL]
  · rw [cLoc_eq, fl, MonoidHom.comp_apply, pFin_finGL, pLoc_locGL_of_ne hvw]
  · exact ga_ext h1 (gf_ext fun w => by rw [← cLoc_eq, ← cLoc_eq]; exact h2 w)
  · have hg' : GeneralLinearGroup.map (pInf E) g = 1 := hg
    exact ga_ext (by rw [map_mul, map_mul, hg', pInf_infGL, one_mul, mul_one])
      (by rw [map_mul, map_mul, pFin_infGL, one_mul, mul_one])
  · have hg' : GeneralLinearGroup.map (pLoc E w) (GeneralLinearGroup.map (pFin E) g) = 1 := by
      rw [← cLoc_eq]; exact hg
    exact ga_ext (by rw [map_mul, map_mul, fl, MonoidHom.comp_apply, pInf_finGL, one_mul, mul_one])
      (by rw [map_mul, map_mul, fl, MonoidHom.comp_apply, pFin_finGL]; exact (locGL_mul_comm u hg').symm)
  · rw [fl, MonoidHom.comp_apply, locGL, cornerGL_blkU, finGL, cornerGL_blkU]
  · refine ⟨infGL E a (cInf g) * finGL E a (S.toList.map fun w => locGL E a w (cLoc w g)).prod, ?_, ?_, ?_⟩
    · change GeneralLinearGroup.map (pInf E) _ = _
      rw [map_mul, pInf_infGL, pInf_finGL, mul_one]
    · intro w hw
      rw [cLoc_eq, map_mul, map_mul, pFin_infGL, pFin_finGL, map_one, one_mul,
        map_pLoc_prod g w _ S.nodup_toList, if_pos (Finset.mem_toList.2 hw)]
    · intro w hw
      rw [cLoc_eq, map_mul, map_mul, pFin_infGL, pFin_finGL, map_one, one_mul,
        map_pLoc_prod g w _ S.nodup_toList, if_neg (fun h => hw (Finset.mem_toList.1 h))]
  · exact continuous_glmap _ hpInf
  · exact continuous_glmap _ ((hpLoc w).comp continuous_snd)
  · exact hfin.comp (continuous_cornerGL' _ (CuspSub.continuous_sLoc w))
end PositivityTheory.jumpWindows
