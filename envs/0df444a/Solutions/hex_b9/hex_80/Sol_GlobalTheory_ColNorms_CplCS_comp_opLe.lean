-- Prove2me | solution 1 for GlobalTheory.ColNorms.CplCS.comp_opLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:17:51.224437+00:00
-- url     : https://prove2.me/submissions/f5cd27d7-42c7-48e3-8fcd-4a19c9e0539c

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_a5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoupledClassSumCauchySchwarz
import Theorems.hex_b7.hex_50.Thm_P2M_GlobalTheory_ColNorms_CplCS_sq_nonneg__f1c542de687c
import Theorems.hex_04.hex_03.Thm_GlobalTheory_ColNorms_CplCS_sq_sum_le
import Theorems.hex_3c.hex_6e.Thm_GlobalTheory_ColNorms_CplCS_inv_nat_le_one
import Theorems.hex_2a.hex_b7.Thm_GlobalTheory_ColNorms_CplCS_sq_smul_le
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.CplCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder Matrix
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace GlobalTheory.ColNorms.CplCS
theorem _root_.solution {S₀ S S₁ : GSD K} {Y : Cpl S} (A : CplKer S₀ S S₁ Y) (hS : S.Ok) (v : InfinitePlace K)
    {t₁ t₂ h ny : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hh : 0 ≤ h) (hny : 0 ≤ ny) (p₀ : PosAt S₀ v) (p₁ : PosAt S₁ v)
    (hc : (Nat.card S.Cl : ℝ) ≤ h) (hy : ∀ d, ((Y.ys d).ncard : ℝ) ≤ ny)
    (h1 : ∀ d₀ d, ∀ y ∈ Y.ys d, OpLe S₀ S v (A.k1 d₀ d y) t₁) (h2 : ∀ d d₁, ∀ y ∈ Y.ys d, OpLe S S₁ v (A.k2 d y d₁) t₂)
    (d₀ : S₀.D) (d₁ : S₁.D) : OpLe S₀ S₁ v ((A.comp hS S.outSec).k d₀ d₁) (h ^ 2 * ny ^ 2 * t₁ * t₂) := by
  intro x
  letI := hS.fintypeCl
  have hc' : ((Finset.univ : Finset S.Cl).card : ℝ) ≤ h := by
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hx := sq_nonneg' p₀ x
  have e : (A.comp hS S.outSec).k d₀ d₁ x = ∑ c : S.Cl, (((S.toCSDOf hS S.outSec).wt c : K))⁻¹ •
      ∑ y ∈ (Y.fin (S.outSec.rep c)).toFinset, A.k2 (S.outSec.rep c) y d₁ (A.k1 d₀ (S.outSec.rep c) y x) := by
    simp only [CplKer.comp, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [e]
  refine (sq_sum_le p₁ _ _ hc').trans ?_
  have key : ∀ c : S.Cl, (S₁.pairAt v ((((S.toCSDOf hS S.outSec).wt c : K))⁻¹ •
      ∑ y ∈ (Y.fin (S.outSec.rep c)).toFinset, A.k2 (S.outSec.rep c) y d₁ (A.k1 d₀ (S.outSec.rep c) y x))
      ((((S.toCSDOf hS S.outSec).wt c : K))⁻¹ •
      ∑ y ∈ (Y.fin (S.outSec.rep c)).toFinset, A.k2 (S.outSec.rep c) y d₁ (A.k1 d₀ (S.outSec.rep c) y x))).re ≤
      ny * (ny * (t₂ * (t₁ * (S₀.pairAt v x x).re))) := by
    intro c
    have hy' : (((Y.fin (S.outSec.rep c)).toFinset.card : ℕ) : ℝ) ≤ ny := by
      rw [← Set.ncard_eq_toFinset_card _ (Y.fin _)]
      exact hy _
    refine (sq_smul_le p₁ _ _).trans ((mul_le_of_le_one_left (sq_nonneg' p₁ _) (inv_nat_le_one _)).trans ?_)
    refine (sq_sum_le p₁ _ _ hy').trans (mul_le_mul_of_nonneg_left ?_ hny)
    refine (Finset.sum_le_card_nsmul _ _ (t₂ * (t₁ * (S₀.pairAt v x x).re)) fun y hy => ?_).trans ?_
    · have hy0 : y ∈ Y.ys (S.outSec.rep c) := (Set.Finite.mem_toFinset _).1 hy
      exact (h2 _ _ y hy0 _).trans (mul_le_mul_of_nonneg_left (h1 _ _ y hy0 _) ht₂)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hy' (by positivity)
  have h3 := Finset.sum_le_card_nsmul Finset.univ _ _ fun c _ => key c
  rw [nsmul_eq_mul] at h3
  calc _ ≤ h * (h * (ny * (ny * (t₂ * (t₁ * (S₀.pairAt v x x).re))))) :=
        mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right hc' (by positivity))) hh
    _ = _ := by ring
end GlobalTheory.ColNorms.CplCS
