-- Prove2me | solution 1 for GlobalTheory.Amp.EntryLaw.volume_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:05:54.592708+00:00
-- url     : https://prove2.me/submissions/4cfd5199-ee37-4fb4-adec-b3a1d848e325

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_5c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryMulVecEqOfFormEq
import Definitions.hex_52.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarUnitaryLastDiagonalEntryLaw
import Theorems.hex_d5.hex_25.Thm_P2M_GlobalTheory_Amp_EntryLaw_sq_nonneg__e54ac19afaf8
import Theorems.hex_62.hex_c7.Thm_GlobalTheory_Amp_EntryLaw_sq_cont
import Theorems.hex_50.hex_d7.Thm_GlobalTheory_Amp_EntryLaw_sq_smul
import Theorems.hex_56.hex_2b.Thm_GlobalTheory_Amp_EntryLaw_le_sq
import Theorems.hex_38.hex_1f.Thm_GlobalTheory_Amp_EntryLaw_volume_cone_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.EntryLaw
namespace GlobalTheory.Amp.EntryLaw
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    volume (cone k t) = ENNReal.ofReal (t ^ k) * volume (cone k 1) := by
  have hpos : ∀ s : ℝ, 0 < s → s ≤ 1 →
      volume (cone k s) = ENNReal.ofReal (s ^ k) * volume (cone k 1) := by
    intro s hs0 hs1
    rw [volume_cone_eq k s hs0 hs1, volume_cone_eq k 1 one_pos le_rfl]
    have hc : (√s)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hs0).ne'
    have hF : Measurable fun y : Fin k → ℂ => ENNReal.ofReal (Real.pi * (1 - sq y / 1)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.sub (sq_cont.measurable.div_const _)))
    have hcomp : ∫⁻ y : Fin k → ℂ, ENNReal.ofReal (Real.pi * (1 - sq y / s)) =
        ∫⁻ y : Fin k → ℂ, ENNReal.ofReal (Real.pi * (1 - sq ((√s)⁻¹ • y) / 1)) := by
      refine lintegral_congr fun y => ?_
      rw [sq_smul, inv_pow, Real.sq_sqrt hs0.le, div_one, inv_mul_eq_div]
    have hd : Module.finrank ℝ (Fin k → ℂ) = 2 * k := by
      simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
    rw [hcomp, ← lintegral_map hF (measurable_const_smul _), Measure.map_addHaar_smul volume hc,
      lintegral_smul_measure, smul_eq_mul]
    congr 2
    rw [hd, abs_of_nonneg (by positivity), pow_mul, inv_pow, Real.sq_sqrt hs0.le, inv_pow, inv_inv]
  have hfin : volume (cone k 1) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : Fin (k + 1) → ℂ)) (r := 1)).ne
      (measure_mono ?_)
    intro x hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h := (le_sq x i).trans hx.1
    nlinarith [norm_nonneg (x i)]
  rcases h0.lt_or_eq with ht | ht
  · exact hpos t ht h1
  · subst ht
    rw [zero_pow (by omega : k ≠ 0), ENNReal.ofReal_zero, zero_mul]
    refine le_antisymm ?_ (by simp)
    have hlim : Tendsto (fun s : ℝ => ENNReal.ofReal (s ^ k) * volume (cone k 1)) (𝓝[>] 0) (𝓝 0) := by
      have h := ((continuous_pow k).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [zero_pow (by omega : k ≠ 0)] at h
      have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h) (Or.inr hfin)
      rwa [ENNReal.ofReal_zero, zero_mul] at h2
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
    rw [← hpos s hs.1 hs.2]
    refine measure_mono fun x hx => ⟨hx.1, ?_⟩
    have := sq_nonneg' x
    have := hx.2
    nlinarith [hs.1]
end GlobalTheory.Amp.EntryLaw
