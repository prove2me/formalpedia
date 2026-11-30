-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.tensor_coef_Eab_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T17:00:16.339524+00:00
-- url     : https://prove2.me/submissions/570161be-1c39-482a-adca-ab1d39fd5373

import Definitions.hex_2f.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_CoefOfEmb
import Definitions.hex_5e.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_IsSmoothL2OfCasimirEigen
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_0d.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_HasDerivAtInvExpCurveEntry
import Theorems.hex_a9.hex_d9.Thm_ReciprocityTheory_ChartRestriction_DS_G2_tensor_coef_expand
import Theorems.hex_a0.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_G2_hasDerivAt_tensor_coef
import Theorems.hex_bd.hex_6b.Thm_ReciprocityTheory_ChartRestriction_DS_G2_tensor_dphi_complex_comb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0c.hex_4f.Thm_Formalism_REAL_complex_parts_mem_lie_algebra_holds
import Theorems.hex_86.hex_d1.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_actM_add__8c46905f3067
import Theorems.hex_3b.hex_30.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_actM_single__1981af085db5
import Theorems.hex_b8.hex_a4.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_actM_smul__ee45d6d95b18
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
import Theorems.hex_d5.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_tensV_coord
import Theorems.hex_57.hex_f5.Thm_ReciprocityTheory_ChartRestriction_DS_tensVd_coord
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution (dual : Bool) (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) (η : Fin n → H)
    (f : Fin n → D) (a b : Fin n) {g : Matrix (Fin n) (Fin n) ℂ} (hg : Formalism.REAL.inUJ ε g) :
    Formalism.REAL.Eab ε a b (fun x => ∑ c, inner ℂ (η c) (tensGrp dual σ x (fun d => (f d : H)) c)) g =
      ∑ c, inner ℂ (η c) (tensGrp dual σ g (fun d => (tensF dual E a b f d : H)) c) := by
  have hg' : inUJ ε g := hg
  rw [Formalism.REAL.lie_derivative_def]
  unfold Formalism.REAL.Rd
  rw [(hasDerivAt_tensor_coef hσ hD hg' (Formalism.REAL.real_part_single_mem ε a b) dual η f).deriv,
    (hasDerivAt_tensor_coef hσ hD hg' (Formalism.REAL.imaginary_part_single_mem ε a b) dual η f).deriv]
  have hZ := (Formalism.REAL.complex_parts_mem_lie_algebra_holds _ ε (Matrix.single a b (1 : ℂ))).2.2.1
  have key : E a b = actM E (Formalism.REAL.cpart1 ε (Matrix.single a b 1)) +
      Complex.I • actM E (Formalism.REAL.cpart2 ε (Matrix.single a b 1)) := by
    rw [← actM_single' E a b, ← actM_smul', ← actM_add', ← hZ]
  have hterm : ∀ c d,
      (oa1DPhi dual g (Formalism.REAL.cpart1 ε (Matrix.single a b 1)) c d * inner ℂ (η c) (σ g (f d : H)) +
        oa1Phi dual g c d * inner ℂ (η c) (σ g ((actM E (Formalism.REAL.cpart1 ε (Matrix.single a b 1)) (f d) : D) : H))) +
      Complex.I * (oa1DPhi dual g (Formalism.REAL.cpart2 ε (Matrix.single a b 1)) c d * inner ℂ (η c) (σ g (f d : H)) +
        oa1Phi dual g c d * inner ℂ (η c) (σ g ((actM E (Formalism.REAL.cpart2 ε (Matrix.single a b 1)) (f d) : D) : H))) =
      cond dual (-(if d = a then (g⁻¹) b c else 0)) (if d = b then g c a else 0) * inner ℂ (η c) (σ g (f d : H)) +
        oa1Phi dual g c d * inner ℂ (η c) (σ g ((E a b (f d) : D) : H)) := by
    intro c d
    rw [← tensor_dphi_complex_comb dual g a b c d, key]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul, map_add,
      map_smul, inner_add_right, inner_smul_right]
    ring
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, hterm]
  rw [tensor_coef_expand]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases dual
  · simp only [cond_false, tensF, tensV_coord, oa1Phi, Submodule.coe_add, map_add, inner_add_right, mul_add,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single a (fun d _ hd => by simp [hd]) (by simp)]
    simp
  · have hR : ∀ d, oa1Phi true g c d * inner ℂ (η c) (σ g ((tensF true E a b f d : D) : H)) =
        oa1Phi true g c d * inner ℂ (η c) (σ g ((E a b (f d) : D) : H)) -
          (if d = b then oa1Phi true g c b * inner ℂ (η c) (σ g (f a : H)) else 0) := by
      intro d
      simp only [tensF, cond_true, tensVd_coord]
      by_cases h : d = b
      · subst h; simp [mul_sub, inner_sub_right]
      · simp [h]
    have hL : ∀ d, cond true (-(if d = a then (g⁻¹) b c else 0)) (if d = b then g c a else 0) *
        inner ℂ (η c) (σ g (f d : H)) = -(if d = a then (g⁻¹) b c * inner ℂ (η c) (σ g (f a : H)) else 0) := by
      intro d
      by_cases h : d = a
      · subst h; simp
      · simp [h]
    simp only [hL, hR]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, oa1Phi, cond_true]
    ring
end ReciprocityTheory.ChartRestriction.DS.G2
