-- Prove2me | solution 1 for GlobalTheory.IsotOrth.exists_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:13:13.918304+00:00
-- url     : https://prove2.me/submissions/8b89abf1-c923-4064-b0d3-81ff25d68fa4

import Mathlib
import Definitions.hex_97.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjSubConjSub
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.BasicNotions Formalism.L2 Formalism.L2.NG Formalism.AUTREP Formalism.IndefR.principalLevelFrame
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IsotOrth
variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.IsotOrth
theorem _root_.solution (ρ : G →* Module.End ℂ V) (hunit : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)
    (K : Subgroup G) (U Wf : Submodule ℂ V) [FiniteDimensional ℂ Wf]
    (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (hWU : Wf ≤ U) (hWfix : ∀ w ∈ Wf, ∀ k ∈ K, ρ k w = w)
    (hmemW : ∀ w ∈ U, (∀ k ∈ K, ρ k w = w) → w ∈ Wf)
    (horb : ∀ y ∈ U, ((fun k : G => ρ k y) '' (K : Set G)).Finite) (x : V) (hx : ∀ k ∈ K, ρ k x = x) :
    ∃ u ∈ U, ∀ y ∈ U, inner ℂ (x - u) y = 0 := by
  haveI : CompleteSpace Wf := FiniteDimensional.complete ℂ Wf
  have hu : Wf.starProjection x ∈ Wf := Wf.starProjection_apply_mem x
  refine ⟨Wf.starProjection x, hWU hu, ?_⟩
  set z := x - Wf.starProjection x with hz
  have hzW : z ∈ Wfᗮ := Wf.sub_starProjection_mem_orthogonal x
  have hzfix : ∀ k ∈ K, ρ k z = z := by
    intro k hk
    rw [hz, map_sub, hx k hk, hWfix _ hu k hk]
  intro y hy
  set O : Set V := (fun k : G => ρ k y) '' (K : Set G) with hOdef
  have hO : O.Finite := horb y hy
  set Y : Submodule ℂ V := Submodule.span ℂ O with hY
  haveI : FiniteDimensional ℂ Y := FiniteDimensional.span_of_finite ℂ hO
  haveI : CompleteSpace Y := FiniteDimensional.complete ℂ Y
  have hYU : Y ≤ U := Submodule.span_le.2 (by rintro _ ⟨k, _, rfl⟩; exact hU k y hy)
  have hYst : ∀ k ∈ K, ∀ v ∈ Y, ρ k v ∈ Y := by
    intro k hk v hv
    have : Y ≤ Y.comap (ρ k) := Submodule.span_le.2 (by
      rintro _ ⟨k', hk', rfl⟩
      refine Submodule.subset_span ⟨k * k', K.mul_mem hk hk', ?_⟩
      simp only [map_mul, Module.End.mul_apply])
    exact this hv
  have hyY : y ∈ Y := Submodule.subset_span ⟨1, K.one_mem, by simp⟩
  set w := Y.starProjection z with hw
  have hwY : w ∈ Y := Y.starProjection_apply_mem z
  have hwfix : ∀ k ∈ K, ρ k w = w := by
    intro k hk
    symm
    refine Y.eq_starProjection_of_mem_of_inner_eq_zero (hYst k hk w hwY) fun v hv => ?_
    have e1 : z - ρ k w = ρ k (z - w) := by rw [map_sub, hzfix k hk]
    have e2 : v = ρ k (ρ k⁻¹ v) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [e1, e2, hunit]
    exact Y.starProjection_inner_eq_zero z _ (hYst _ (K.inv_mem hk) v hv)
  have hwW : w ∈ Wf := hmemW w (hYU hwY) hwfix
  have h1 : inner ℂ w z = 0 := (Submodule.mem_orthogonal _ _).1 hzW w hwW
  have h2 : inner ℂ (z - w) w = 0 := Y.starProjection_inner_eq_zero z w hwY
  have h3 : inner ℂ z w = 0 := inner_eq_zero_symm.1 h1
  have hw0 : w = 0 := by
    rw [inner_sub_left, h3, zero_sub, neg_eq_zero, inner_self_eq_zero] at h2
    exact h2
  have h4 : inner ℂ (z - w) y = 0 := Y.starProjection_inner_eq_zero z y hyY
  rw [hw0, sub_zero] at h4
  exact h4
end GlobalTheory.IsotOrth
