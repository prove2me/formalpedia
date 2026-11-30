-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveAvg.isWave_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:03:20.142655+00:00
-- url     : https://prove2.me/submissions/df87b320-bd18-414b-855a-e714a3253281

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_d3.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenInvertibleMatrices
import Definitions.hex_b9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommute
import Definitions.hex_fe.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeReversal
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Definitions.hex_7e.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveUniqOfWaveSpeed
import Definitions.hex_6f.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeAverageIsWave
import Theorems.hex_3d.hex_02.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveAvg_av_integrable
import Theorems.hex_8c.hex_3e.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveAvg_av_smooth
import Theorems.hex_6b.hex_3f.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveAvg_deriv_av
import Theorems.hex_5f.hex_66.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveAvg_good_Om
import Theorems.hex_d7.hex_3a.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveAvg_iteratedDeriv_two_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_47.hex_10.Thm_GlobalTheory_CompanionTheory_RCalc_isOpen_GLs
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_CompanionTheory_RCalc_mulL_apply
import Theorems.hex_5f.hex_2a.Thm_GlobalTheory_CompanionTheory_RCalc_mulR_apply
import Theorems.hex_28.hex_22.Thm_GlobalTheory_CompanionTheory_WaveAll_isOpen_GLs
import Theorems.hex_58.hex_02.Thm_GlobalTheory_CompanionTheory_WaveK_Uniq_waveUniq_of_waveSpeed
import Theorems.hex_18.hex_1b.Thm_GlobalTheory_CompanionTheory_WaveSpd_SmCalc_smooth_deriv
import Theorems.hex_2e.hex_fb.Thm_GlobalTheory_CompanionTheory_WaveSpd_SmCalc_smooth_slice
import Theorems.hex_86.hex_af.Thm_GlobalTheory_CompanionTheory_WaveSpd_isOpen_GLs
import Theorems.hex_4a.hex_f8.Thm_GlobalTheory_CompanionTheory_WaveSpd_isWave_time_refl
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
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulL_apply
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulR_apply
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
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.WaveAvg
namespace GlobalTheory.CompanionTheory.WaveMult.WaveAvg
theorem _root_.solution : WaveSpeed → ∀ (n : ℕ) (E : KMod n) (u : ℝ → Mat n → E.V) (g : ℝ → ℝ) (T : ℝ),
    IsWave E u → IsBump g T → IsWave E (fun t x => ∫ s, (g s : ℂ) • u (t + s) x) := by
  intro hS n E u g T hu hg
  haveI := FiniteDimensional.complete ℂ E.V
  have hu0 : JS u := hu.1
  have hv : JS (av g u) := av_smooth hu0 hg
  have hu1 : JS (fun s y => deriv (fun r => u r y) s) :=
    GlobalTheory.CompanionTheory.WaveSpd.SmCalc.smooth_deriv GlobalTheory.CompanionTheory.WaveAll.isOpen_GLs hu.1
  change IsWave E (av g u)
  refine ⟨hv, fun t => ⟨GlobalTheory.CompanionTheory.WaveSpd.SmCalc.smooth_slice hv t, ?_⟩, ?_, ?_⟩
  · intro x hx k
    have hint := av_integrable hu0 hg t hx
    change ∫ s, (g s : ℂ) • u (t + s) (x * k.1) = E.ρ k⁻¹ (∫ s, (g s : ℂ) • u (t + s) x)
    rw [← (E.ρ k⁻¹).integral_comp_comm hint]
    congr 1
    funext s
    rw [(hu.2.1 (t + s)).2 x hx k, map_smul]
  · intro t x hx
    have e1 : deriv (fun r => av g u r x) =
        fun t => av g (fun s y => deriv (fun r => u r y) s) t x :=
      funext fun t => deriv_av hu0 hg t hx
    rw [iteratedDeriv_two_eq, e1, deriv_av hu1 hg t hx, good_Om.2.2 u g T hu0 hg t x hx]
    unfold av
    congr 1
    funext s
    have h := hu.2.2.1 (t + s) x hx
    rw [iteratedDeriv_two_eq] at h
    exact congrArg (fun v => (g s : ℂ) • v) h
  · intro x hx
    rw [deriv_av hu0 hg 0 hx]
    have hU := GlobalTheory.CompanionTheory.WaveK.Uniq.waveUniq_of_waveSpeed hS n E (fun s => u (-s)) u
      (GlobalTheory.CompanionTheory.WaveSpd.isWave_time_refl E u hu) hu (fun y _ => by simp)
    have ev : (fun r => u (-r) x) = fun r => u r x := funext fun r => hU r x hx
    have odd : ∀ s, deriv (fun r => u r x) (-s) = -deriv (fun r => u r x) s := by
      intro s
      have h := deriv_comp_neg (𝕜 := ℝ) (fun r => u r x) s
      rw [ev] at h
      rw [h, neg_neg]
    have h1 : ∫ s, ((g (-s) : ℝ) : ℂ) • deriv (fun r => u r x) (-s) =
        ∫ s, (g s : ℂ) • deriv (fun r => u r x) s :=
      integral_neg_eq_self (fun s => (g s : ℂ) • deriv (fun r => u r x) s) volume
    have h2 : (fun s => ((g (-s) : ℝ) : ℂ) • deriv (fun r => u r x) (-s)) =
        fun s => -((g s : ℂ) • deriv (fun r => u r x) s) := by
      funext s
      rw [hg.2.1 s, odd s, smul_neg]
    rw [h2, integral_neg] at h1
    have h3 : ∫ s, (g s : ℂ) • deriv (fun r => u r x) s = 0 := by
      generalize (∫ s, (g s : ℂ) • deriv (fun r => u r x) s) = I at h1 ⊢
      have h5 : (2 : ℝ) • I = 0 := by
        rw [two_smul]
        nth_rw 1 [← h1]
        exact neg_add_cancel I
      exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
    simpa [av] using h3
end GlobalTheory.CompanionTheory.WaveMult.WaveAvg
