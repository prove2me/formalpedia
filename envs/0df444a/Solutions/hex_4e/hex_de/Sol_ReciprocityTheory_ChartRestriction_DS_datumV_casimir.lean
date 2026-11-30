-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.datumV_casimir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:51:39.288157+00:00
-- url     : https://prove2.me/submissions/4d452456-128f-476c-aed4-e57295f06ebc

import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_c6.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_SingleMulJmComm
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_5b.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumA
import Definitions.hex_3f.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EqZeroOfDatumEmbeddingEqZero
import Theorems.hex_a9.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_mem_datumV_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9e.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_rightDerivative_toL2
import Theorems.hex_66.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_toL2_congr_of_forall_inUJ_eq
import Theorems.hex_6b.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_toL2_finset_sum_of_memLp
import Theorems.hex_8c.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_toL2_smul_smooth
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
variable {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hP : IsPsiFor ε lam T Ψ) (v₀ : T.V) :
    ∀ v ∈ datumV ε Ψ v₀, casimir (smE ε (rreg ε)) v = ((casVal lam : ℝ) : ℂ) • v := by
  intro x hx
  obtain ⟨v, hv⟩ := (mem_datumV_iff hP v₀ x).1 hx
  have hF := datumFunction_isSmoothL2 hP v₀ v
  have hx' : x = ⟨toL2 ε (jfun Ψ v₀ v), toL2_mem_smD_of_isSmoothL2 hF⟩ := Subtype.ext hv
  have key : ∀ a b, ((smE ε (rreg ε) a b (smE ε (rreg ε) b a x) : smD ε (rreg ε)) : L2 ε) =
      toL2 ε (Formalism.REAL.Eab ε a b (Formalism.REAL.Eab ε b a (jfun Ψ v₀ v))) := by
    intro a b
    have h1 : smE ε (rreg ε) b a x =
        ⟨toL2 ε (Formalism.REAL.Eab ε b a (jfun Ψ v₀ v)), toL2_mem_smD_of_isSmoothL2 (hF.Eab b a)⟩ :=
      Subtype.ext (by rw [hx']; exact rightDerivative_toL2 hF b a)
    rw [h1]
    exact rightDerivative_toL2 (hF.Eab b a) a b
  have hG : ∀ a b, MemLp (fun g : Formalism.REAL.UJ ε =>
      Formalism.REAL.Eab ε a b (Formalism.REAL.Eab ε b a (jfun Ψ v₀ v)) (Formalism.MainNotions.S.umat g)) 2 (Formalism.REAL.muG ε) :=
    fun a b => ((hF.Eab b a).Eab a b).2 []
  apply Subtype.ext
  rw [Submodule.coe_smul, hv]
  unfold casimir
  simp only [LinearMap.sum_apply, Module.End.mul_apply, Submodule.coe_sum, key]
  calc ∑ a, ∑ b, toL2 ε (Formalism.REAL.Eab ε a b (Formalism.REAL.Eab ε b a (jfun Ψ v₀ v)))
      = ∑ a, toL2 ε (fun x => ∑ b, Formalism.REAL.Eab ε a b (Formalism.REAL.Eab ε b a (jfun Ψ v₀ v)) x) :=
        Finset.sum_congr rfl fun a _ => (toL2_finset_sum_of_memLp _ _ fun b => hG a b).symm
    _ = toL2 ε (fun x => ∑ a, ∑ b, Formalism.REAL.Eab ε a b (Formalism.REAL.Eab ε b a (jfun Ψ v₀ v)) x) :=
        (toL2_finset_sum_of_memLp _ (fun a x => ∑ b, Formalism.REAL.Eab ε a b (Formalism.REAL.Eab ε b a (jfun Ψ v₀ v)) x)
          fun a => memLp_finsetSum _ fun b _ => hG a b).symm
    _ = toL2 ε (((casVal lam : ℝ) : ℂ) • jfun Ψ v₀ v) := toL2_congr_of_forall_inUJ_eq fun g hg => by
        rw [Pi.smul_apply, smul_eq_mul, ← jfun_CasF hP v₀ v g hg]
        rfl
    _ = ((casVal lam : ℝ) : ℂ) • uniformisationL2 ε Ψ v₀ v := toL2_smul_smooth ε _ _
end ReciprocityTheory.ChartRestriction.DS
