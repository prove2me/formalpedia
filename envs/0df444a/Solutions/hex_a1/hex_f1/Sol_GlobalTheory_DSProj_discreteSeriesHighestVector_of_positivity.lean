-- Prove2me | solution 1 for GlobalTheory.DSProj.discreteSeriesHighestVector_of_positivity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:00:25.947439+00:00
-- url     : https://prove2.me/submissions/24eef8a4-12bb-490b-8bb3-f57673c49f95

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_46.hex_40.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelow
import Definitions.hex_6c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorOfIntegrableDiscreteSeriesCoefficientStatement
import Definitions.hex_93.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarJacLeExpStatement
import Definitions.hex_66.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesIntegrableCoefficientProjector
import Theorems.hex_d5.hex_99.Thm_GlobalTheory_DSProj_secondCountable_grp
import Theorems.hex_33.hex_d8.Thm_GlobalTheory_DSProj_continuous_eFun
import Theorems.hex_3d.hex_40.Thm_GlobalTheory_DSProj_integrable_eFun
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5b.hex_29.Thm_GlobalTheory_CoefProjector_continuous_eFun
import Theorems.hex_3f.hex_b1.Thm_GlobalTheory_T_projector_of_integrable_discreteSeries_coefficient
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Matrix MeasureTheory
open GlobalTheory GlobalTheory.DSProj
variable {p q : ℕ}
variable {T : GrpData p q}
namespace GlobalTheory.DSProj
theorem _root_.solution : ∀ X : ProvA, DiscreteSeriesPositivity X → CoverHaarIntegration X → DiscreteSeriesHighestVector X := by
  intro X h2 h6 p q lam hl h hg hh v hv
  have hi := integrable_eFun X h2 h6 lam hl h hg hh v hv
  haveI := secondCountable_grp (X.grp p q)
  refine ⟨hi, fun πU => ?_⟩
  obtain ⟨hD1, hπ⟩ := GlobalTheory.T.projector_of_integrable_discreteSeries_coefficient p q (X.grp p q) (X.ds p q lam) v hv.2 hi
  obtain ⟨hsa, hPP, hio⟩ := hπ πU
  have hvv : inner ℂ ((X.ds p q lam).ι v) ((X.ds p q lam).ι v) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv.2]; simp
  refine ⟨fun x => ⟨?_, fun y hy => ?_⟩, hPP⟩
  · have h1 := hPP 1 x
    simp only [map_one, ContinuousLinearMap.one_apply, mcoef, hvv, one_smul] at h1
    obtain ⟨io, hio1, hio2, -⟩ := hio _ h1
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨io, hio1, hio2.symm⟩)
  · refine Submodule.inner_left_of_mem_orthogonal (K := ℂ ∙ (x - opE _ πU.π (eFun (X.ds p q lam) v) x))
      (Submodule.mem_span_singleton_self _) ?_
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (Submodule.isClosed_orthogonal _) hy
    rintro _ ⟨io, hio1, rfl⟩
    have hfix : opE (X.grp p q) πU.π (eFun (X.ds p q lam) v) (io ((X.ds p q lam).ι v)) = io ((X.ds p q lam).ι v) := by
      have hint : Integrable (fun g => eFun (X.ds p q lam) v g • (X.ds p q lam).U.π g ((X.ds p q lam).ι v)) (X.grp p q).haar := by
        refine hi.norm.mono' ((continuous_eFun (X.ds p q lam) v).smul ((X.ds p q lam).U.cont _)).aestronglyMeasurable
          (ae_of_all _ fun g => ?_)
        rw [norm_smul, (X.ds p q lam).U.isom, hv.2, mul_one]
      have h1 := hD1 ((X.ds p q lam).ι v)
      rw [hvv, one_smul] at h1
      conv_rhs => rw [← h1]
      unfold opE
      rw [← io.integral_comp_comm hint]
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      have := congrArg (fun A => A ((X.ds p q lam).ι v)) (hio1 g)
      simp only [ContinuousLinearMap.comp_apply] at this
      simp only [map_smul, this]
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, ← hsa, hfix, sub_self]
end GlobalTheory.DSProj
