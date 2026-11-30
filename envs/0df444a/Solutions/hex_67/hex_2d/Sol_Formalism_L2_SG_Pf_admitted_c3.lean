-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.c3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:14:29.282811+00:00
-- url     : https://prove2.me/submissions/94f96b01-aec8-4614-bd64-1c65489c90f1

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_bd.hex_79.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_ImInnerSelf
import Theorems.hex_7c.hex_b1.Thm_Formalism_L2_SG_Pf_admitted_BoundedOperators_aop_apply
import Theorems.hex_26.hex_28.Thm_Formalism_L2_SG_Pf_admitted_BoundedOperators_norm_le_aop
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_7b.hex_c1.Thm_Formalism_MainNotions_BridgeCPX_rep_inner_left
import Theorems.hex_ff.hex_05.Thm_Formalism_MainNotions_BridgeCSchur_irr_of
import Theorems.hex_d2.hex_f7.Thm_Formalism_MainNotions_BridgeCSchur_schur_bounded
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ComplexConjugate
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX Formalism.L2.SG.Pf.admitted.BoundedOperators
namespace Formalism.L2.SG.Pf.admitted
theorem _root_.solution : SchurSymmetricDense := by
  intro n ε H _ _ _ σ hU hI D _hD hst T hadd hsm hsym hcomm
  by_cases h0 : ∀ v ∈ D, v = 0
  · refine ⟨0, fun v hv => ?_⟩
    rw [h0 v hv]
    have := hsm 0 0 D.zero_mem
    simpa using this
  push Not at h0
  obtain ⟨u0, hu0D, hu0⟩ := h0
  let A := aop D T hadd hsm
  have hbd : ∀ u : D, ‖D.subtype u‖ ≤ 1 * ‖A u‖ := by
    intro u
    rw [one_mul]
    exact norm_le_aop T u (hsym u u.2 u u.2)

  have hAg : ∀ (g : UJ ε) (u : D), σ (umat g) (A u) = A ⟨σ (umat g) u, hst g u u.2⟩ := by
    intro g u
    rw [aop_apply, aop_apply, map_add, map_smul, hcomm g u u.2]

  set S := (LinearMap.range A)ᗮ with hS
  have hSst : ∀ (g : UJ ε), ∀ x ∈ S, σ (umat g) x ∈ S := by
    intro g x hx
    rw [Submodule.mem_orthogonal]
    rintro y ⟨u, rfl⟩
    rw [← inv_inv g, ← rep_inner_left hU g⁻¹, hAg]
    exact (Submodule.mem_orthogonal _ _).1 hx _ ⟨_, rfl⟩
  have hdense : DenseRange A := by
    rcases Formalism.MainNotions.BridgeCSchur.irr_of hI S (Submodule.isClosed_orthogonal _) hSst with h | h
    · have h2 : (LinearMap.range A).topologicalClosure = ⊤ := Submodule.topologicalClosure_eq_top_iff.2 h
      have h3 := (Submodule.dense_iff_topologicalClosure_eq_top).2 h2
      exact h3
    · exfalso
      have hm : A ⟨u0, hu0D⟩ ∈ S := by rw [h]; trivial
      have hz : ⟪A ⟨u0, hu0D⟩, A ⟨u0, hu0D⟩⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 hm _ ⟨_, rfl⟩
      rw [inner_self_eq_zero] at hz
      have := hbd ⟨u0, hu0D⟩
      rw [hz, norm_zero, mul_zero] at this
      exact hu0 (norm_le_zero_iff.1 this)
  let R : H →L[ℂ] H := LinearMap.extendOfNorm D.subtype A
  have hR : ∀ u : D, R (A u) = u := fun u => LinearMap.extendOfNorm_eq hdense ⟨1, hbd⟩ u
  have hRg : ∀ (g : UJ ε), R.comp (σ (umat g)) = (σ (umat g)).comp R := by
    intro g
    ext x
    refine hdense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro u
    simp only [ContinuousLinearMap.comp_apply]
    rw [hAg, hR, hR]
  let U : Set (H →L[ℂ] H) := Set.range (fun g : UJ ε => σ (umat g))
  have hstar : ∀ V ∈ U, star V ∈ U := by
    rintro V ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [rep_inner_left hU, inv_inv]
  have hirr : ∀ S' : Submodule ℂ H, IsClosed (S' : Set H) → (∀ V ∈ U, ∀ v ∈ S', V v ∈ S') → S' = ⊥ ∨ S' = ⊤ :=
    fun S' hS' h => Formalism.MainNotions.BridgeCSchur.irr_of hI S' hS' (fun g v hv => h _ ⟨g, rfl⟩ v hv)
  have hcommR : ∀ V ∈ U, Commute R V := by
    rintro V ⟨g, rfl⟩
    exact hRg g
  obtain ⟨lam, hlam⟩ := Formalism.MainNotions.BridgeCSchur.schur_bounded U hstar hirr R hcommR
  have hkey : ∀ u : D, (u : H) = lam • (T u + Complex.I • (u : H)) := by
    intro u
    have h1 := hR u
    rw [hlam, _root_.smul_apply, one_apply_eq_self] at h1
    exact h1.symm
  have hlam0 : lam ≠ 0 := by
    intro hl
    have := hkey ⟨u0, hu0D⟩
    rw [hl, zero_smul] at this
    exact hu0 this
  set mu : ℂ := lam⁻¹ - Complex.I with hmu
  have hT : ∀ v ∈ D, T v = mu • v := by
    intro v hv
    have h1 : v = lam • (T v + Complex.I • v) := hkey ⟨v, hv⟩
    have h2 : lam⁻¹ • v = T v + Complex.I • v := by
      calc lam⁻¹ • v = lam⁻¹ • (lam • (T v + Complex.I • v)) := congrArg _ h1
        _ = T v + Complex.I • v := by rw [smul_smul, inv_mul_cancel₀ hlam0, one_smul]
    rw [hmu, sub_smul, h2]
    abel
  have hreal : mu.im = 0 := by
    have h1 := hsym u0 hu0D u0 hu0D
    rw [hT u0 hu0D, inner_smul_left, inner_smul_right] at h1
    have hne : ⟪u0, u0⟫_ℂ ≠ 0 := by rwa [ne_eq, inner_self_eq_zero]
    have h2 := mul_right_cancel₀ hne h1
    exact Complex.conj_eq_iff_im.1 h2
  refine ⟨mu.re, fun v hv => ?_⟩
  rw [hT v hv]
  congr 1
  exact Complex.ext (by simp) (by simp [hreal])
end Formalism.L2.SG.Pf.admitted
