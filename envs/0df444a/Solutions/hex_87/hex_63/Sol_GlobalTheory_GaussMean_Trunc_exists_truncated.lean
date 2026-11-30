-- Prove2me | solution 1 for GlobalTheory.GaussMean.Trunc.exists_truncated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:29:37.906124+00:00
-- url     : https://prove2.me/submissions/c6cabcf4-8faa-4a35-b16f-027ab907787a

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensities
import Theorems.hex_01.hex_00.Thm_GlobalTheory_GaussMean_Trunc_prodFun_exp
import Theorems.hex_12.hex_18.Thm_GlobalTheory_GaussMean_Trunc_prodFun_nonneg
import Theorems.hex_9b.hex_22.Thm_GlobalTheory_GaussMean_Trunc_isDens_prodFun
import Theorems.hex_4d.hex_4e.Thm_GlobalTheory_GaussMean_Trunc_gaussDens_eq
import Theorems.hex_1d.hex_32.Thm_GlobalTheory_GaussMean_Trunc_contDiff_cutExp
import Theorems.hex_2d.hex_c4.Thm_GlobalTheory_GaussMean_Trunc_cutExp_nonneg
import Theorems.hex_10.hex_ba.Thm_GlobalTheory_GaussMean_Trunc_cutExp_le
import Theorems.hex_e5.hex_01.Thm_GlobalTheory_GaussMean_Trunc_cutExp_mono
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_GaussMean_Trunc_tendsto_prodFun
import Theorems.hex_c0.hex_7a.Thm_GlobalTheory_GaussMean_Trunc_hasCompactSupport_prodFun
import Theorems.hex_4a.hex_79.Thm_GlobalTheory_GaussMean_Trunc_contDiff_prodFun
import Theorems.hex_58.hex_4c.Thm_GlobalTheory_GaussMean_Trunc_tendsto_dens
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2d.hex_7e.Thm_GlobalTheory_GaussMean_Density_cdf_zero_eventually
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Trunc
open GlobalTheory.GaussMean.Density
namespace GlobalTheory.GaussMean.Trunc
theorem _root_.solution (n : ℕ) (ε : Fin n → Bool) :
    ∃ (φ : ℕ → (Fin n → ℂ) → ℝ) (D : ℕ → ℝ → ℝ),
      (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ k) ∧ HasCompactSupport (φ k) ∧ (∀ y, 0 ≤ φ k y) ∧
        IsDens ε (φ k) (D k)) ∧
      (∀ y, Monotone (fun k => φ k y) ∧ Filter.Tendsto (fun k => φ k y) Filter.atTop (nhds (gauss y))) ∧
      ∀ β : ℝ, β ≠ 0 → Filter.Tendsto (fun k => D k β) Filter.atTop (nhds (gaussDens ε β)) := by
  have key : ∀ y : Fin n → ℂ, Monotone (fun k => prodFun (cutExp k) y) ∧
      Filter.Tendsto (fun k => prodFun (cutExp k) y) Filter.atTop (nhds (gauss y)) := fun y =>
    ⟨fun _ _ h => Finset.prod_le_prod (fun _ _ => cutExp_nonneg _ _) fun _ _ => cutExp_mono _ h,
      prodFun_exp y ▸ tendsto_prodFun y⟩
  obtain _ | n := n
  · refine ⟨fun k => prodFun (cutExp k), fun _ _ => 0, fun k => ⟨contDiff_prodFun k 0,
      hasCompactSupport_prodFun k 0, prodFun_nonneg (cutExp_nonneg k), continuousOn_const, fun S _ hS => ?_⟩,
      key, fun β hβ => ?_⟩
    · have : {y : Fin 0 → ℂ | qEps ε y ∈ S} = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy => hS hy (by simp [qEps])
      simp [this]
    · have : gaussDens ε β = 0 := by
        show deriv (cdf ε) β = 0
        rw [(cdf_zero_eventually ε hβ).deriv_eq]; simp
      rw [this]; exact tendsto_const_nhds
  · refine ⟨fun k => prodFun (cutExp k), fun k => dens (cutExp k) ε, fun k => ⟨contDiff_prodFun k _,
      hasCompactSupport_prodFun k _, prodFun_nonneg (cutExp_nonneg k),
      isDens_prodFun (contDiff_cutExp k).continuous (cutExp_nonneg k) (cutExp_le k) ε⟩, key, fun β hβ => ?_⟩
    rw [gaussDens_eq ε hβ]
    exact tendsto_dens ε β
end GlobalTheory.GaussMean.Trunc
