-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PackEmb.emb_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:44:33.44806+00:00
-- url     : https://prove2.me/submissions/71a29938-dfc6-4c40-b78d-495c31248436

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_87.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentRightRule
import Definitions.hex_1c.hex_0e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ToL2CongrOnUnitaryBis
import Theorems.hex_b4.hex_87.Thm_GlobalTheory_CompanionTheory_PackEmb_eab_of_rightOK
import Theorems.hex_a9.hex_22.Thm_GlobalTheory_CompanionTheory_PackEmb_memLp_of_level
import Theorems.hex_03.hex_97.Thm_GlobalTheory_CompanionTheory_PackEmb_smooth_l2_of_right_continuous_level
import Theorems.hex_43.hex_00.Thm_GlobalTheory_CompanionTheory_PackEmb_toL2_congr_on_unitary_bis
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9e.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_rightDerivative_toL2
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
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
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PackEmb
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.RightRule
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.CompanionTheory.PackEmb
theorem _root_.solution {X : GMod n} {c : X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)} (hR : RightOK ε X c)
    (hC : ContOK ε X c) (hL : ∀ u, LevelF ε (c u) 0) (u : X.V) (h1 : c u 1 ≠ 0) :
    ∃ c' : X.V →ₗ[ℂ] smD ε (rreg ε),
      (∀ a b x, c' (X.E a b x) = smE ε (rreg ε) a b (c' x)) ∧ c' u ≠ 0 := by
  have hS := smooth_l2_of_right_continuous_level hR hC hL
  have hM : ∀ v, MemLp (fun g : Formalism.REAL.UJ ε => c v (Formalism.MainNotions.S.umat g)) 2 (Formalism.REAL.muG ε) :=
    fun v => memLp_of_level (hC v) (hL v)
  let c' : X.V →ₗ[ℂ] smD ε (rreg ε) :=
    { toFun := fun v => ⟨toL2 ε (c v), toL2_mem_smD_of_isSmoothL2 (hS v)⟩
      map_add' := fun v w => by
        apply Subtype.ext
        show toL2 ε (c (v + w)) = toL2 ε (c v) + toL2 ε (c w)
        rw [toL2_eq_toLp_of_memLp (hM (v + w)), toL2_eq_toLp_of_memLp (hM v), toL2_eq_toLp_of_memLp (hM w), ← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun g => by simp)
      map_smul' := fun r v => by
        apply Subtype.ext
        show toL2 ε (c (r • v)) = r • toL2 ε (c v)
        rw [toL2_eq_toLp_of_memLp (hM (r • v)), toL2_eq_toLp_of_memLp (hM v), ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun g => by simp) }
  refine ⟨c', fun a b x => ?_, fun h0 => h1 ?_⟩
  · apply Subtype.ext
    show toL2 ε (c (X.E a b x)) = ((smE ε (rreg ε) a b ⟨toL2 ε (c x), toL2_mem_smD_of_isSmoothL2 (hS x)⟩ : smD ε (rreg ε)) : L2 ε)
    rw [rightDerivative_toL2 (hS x) a b]
    exact toL2_congr_on_unitary_bis fun g hg => (eab_of_rightOK hR a b x hg).symm
  · have h2 : toL2 ε (c u) = 0 := congrArg Subtype.val h0
    rw [toL2_eq_toLp_of_memLp (hM u)] at h2
    have h3 : (fun g : Formalism.REAL.UJ ε => c u (Formalism.MainNotions.S.umat g)) =ᵐ[Formalism.REAL.muG ε] 0 := by
      have := MemLp.coeFn_toLp (hM u)
      rw [h2] at this
      exact this.symm.trans (Lp.coeFn_zero _ _ _)
    have hcont : Continuous (fun g : Formalism.REAL.UJ ε => c u (Formalism.MainNotions.S.umat g)) :=
      (hC u).comp_continuous (Units.continuous_val.comp continuous_subtype_val) (fun g => g.2)
    have h4 := (Continuous.ae_eq_iff_eq (Formalism.REAL.muG ε) hcont continuous_zero).mp h3
    exact congrFun h4 1
end GlobalTheory.CompanionTheory.PackEmb
