-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SuperHomot.setIntegral_fderiv_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:08:02.849475+00:00
-- url     : https://prove2.me/submissions/9d69a096-3411-49e6-ab52-33d7c3cb6f9d

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_fc.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeHomotopy
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
noncomputable section
open MeasureTheory Set
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuperHomot
variable {I : Type} [Fintype I] [DecidableEq I]
namespace GlobalTheory.CompanionTheory.SuperHomot
theorem _root_.solution {U C : Set (I → ℝ)} (hU : IsOpen U) (hCU : C ⊆ U) (hC : IsCompact C)
    (b : (I → ℝ) → ℂ) (hb : ContDiffOn ℝ 1 b U)
    (hz : ∀ v ∈ U, v ∉ C → ∀ᶠ w in nhds v, b w = 0) (w : I → ℝ) :
    ∫ v in C, fderiv ℝ b v w = 0 := by
  classical
  set f : (I → ℝ) → ℂ := U.indicator b with hf
  have hfU : ∀ v ∈ U, f =ᶠ[nhds v] b := fun v hv => by
    filter_upwards [hU.mem_nhds hv] with x hx using indicator_of_mem hx _
  have hfC : ∀ x, x ∉ C → f x = 0 := fun x hx => by
    by_cases hxU : x ∈ U
    · rw [hf, indicator_of_mem hxU]; exact (hz x hxU hx).self_of_nhds
    · rw [hf, indicator_of_notMem hxU]
  have hf0 : ∀ v, v ∉ C → f =ᶠ[nhds v] 0 := fun v hv => by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hv] with x hx using hfC x hx
  have hfd : ContDiff ℝ 1 f := by
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : v ∈ U
    · exact (hb.contDiffAt (hU.mem_nhds hv)).congr_of_eventuallyEq (hfU v hv)
    · exact contDiffAt_const.congr_of_eventuallyEq (hf0 v fun h => hv (hCU h))
  have hcs : HasCompactSupport f := HasCompactSupport.intro hC hfC
  have hi : Integrable (fun v => fderiv ℝ f v w) := by
    have h1 : Continuous fun v => fderiv ℝ f v w := (hfd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine h1.integrable_of_hasCompactSupport ((hcs.fderiv (𝕜 := ℝ)).mono ?_)
    intro z hz'
    rw [Function.mem_support] at hz' ⊢
    intro h; apply hz'; rw [h]; rfl
  have h0 : ∫ v, fderiv ℝ f v w = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ => (1 : ℂ)) (g := f) (v := w) (by simp) (by simpa using hi)
      (by simpa using hfd.continuous.integrable_of_hasCompactSupport hcs)
      (fun _ _ => differentiableAt_const _) (fun x _ => (hfd.differentiable one_ne_zero) x)
    simpa using h
  have h2 : ∫ v in C, fderiv ℝ f v w = ∫ v, fderiv ℝ f v w :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [(hf0 x hx).fderiv_eq]; simp
  rw [← h0, ← h2]
  refine setIntegral_congr_fun hC.measurableSet fun v hv => ?_
  rw [(hfU v (hCU hv)).fderiv_eq]
end GlobalTheory.CompanionTheory.SuperHomot
