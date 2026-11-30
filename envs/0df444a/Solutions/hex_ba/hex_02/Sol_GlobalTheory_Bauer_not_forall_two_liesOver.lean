-- Prove2me | solution 1 for GlobalTheory.Bauer.not_forall_two_liesOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:01:24.697057+00:00
-- url     : https://prove2.me/submissions/4ee5cdb4-ea2d-4e08-8b25-485044e145b7

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_10.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NumberFieldPrimeZetaSumAddLogIsBigO
import Definitions.hex_83.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableInvAbsNormPrimesOfNotPrimeNorm
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
import Theorems.hex_3e.hex_88.Thm_GlobalTheory_Bauer_one_le_absNorm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fc.hex_0f.Thm_GlobalTheory_ChebCyc_primeSum_add_log_isBigO
import Theorems.hex_ae.hex_90.Thm_GlobalTheory_countable_ideal_and_summable_absNorm_rpow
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
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open Filter Topology Asymptotics
open scoped Pointwise
open GlobalTheory GlobalTheory.Bauer
namespace GlobalTheory.Bauer
theorem _root_.solution (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : Summable fun v : S => ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ)⁻¹) :
    ¬ ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ∃ P P' : HeightOneSpectrum (𝓞 M), P ≠ P' ∧
      P.asIdeal.LiesOver v.asIdeal ∧ P'.asIdeal.LiesOver v.asIdeal ∧
      Ideal.absNorm P.asIdeal = Ideal.absNorm v.asIdeal ∧
      Ideal.absNorm P'.asIdeal = Ideal.absNorm v.asIdeal := by
  intro h
  choose P P' hne hP hP' hN hN' using h
  have huniq : ∀ (Q : HeightOneSpectrum (𝓞 M)) (v w : HeightOneSpectrum (𝓞 K)),
      Q.asIdeal.LiesOver v.asIdeal → Q.asIdeal.LiesOver w.asIdeal → v = w := by
    intro Q v w hv hw
    exact HeightOneSpectrum.ext (hv.over.trans hw.over.symm)
  let i : (Sᶜ : Set _) ⊕ (Sᶜ : Set _) → HeightOneSpectrum (𝓞 M) :=
    Sum.elim (fun v => P v.1 v.2) (fun v => P' v.1 v.2)
  have hi : Function.Injective i := by
    rintro (⟨v, hv⟩ | ⟨v, hv⟩) (⟨w, hw⟩ | ⟨w, hw⟩) e
    · have e' : P v hv = P w hw := e
      have := huniq _ v w (hP v hv) (e' ▸ hP w hw)
      subst this; rfl
    · have e' : P v hv = P' w hw := e
      have := huniq _ v w (hP v hv) (e' ▸ hP' w hw)
      subst this; exact absurd e' (hne v hv)
    · have e' : P' v hv = P w hw := e
      have := huniq _ v w (hP' v hv) (e' ▸ hP w hw)
      subst this; exact absurd e'.symm (hne v hv)
    · have e' : P' v hv = P' w hw := e
      have := huniq _ v w (hP' v hv) (e' ▸ hP' w hw)
      subst this; rfl
  set c : ℝ := ∑' v : S, ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ)⁻¹ with hc
  have key : ∀ s : ℝ, 1 < s →
      2 * ((∑' v : HeightOneSpectrum (𝓞 K), ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s)) - c) ≤
        ∑' Q : HeightOneSpectrum (𝓞 M), ((Ideal.absNorm Q.asIdeal : ℕ) : ℝ) ^ (-s) := by
    intro s hs
    have hf := ((GlobalTheory.countable_ideal_and_summable_absNorm_rpow K).2 s hs).2
    have hg := ((GlobalTheory.countable_ideal_and_summable_absNorm_rpow M).2 s hs).2
    have h0 := hf.tsum_subtype_add_tsum_subtype_compl S
    have h1 : ∑' v : S, ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ) ^ (-s) ≤ c := by
      refine (hf.subtype S).tsum_le_tsum (fun v => ?_) hS
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_absNorm _) (by linarith)
    have hT := (hf.subtype (Sᶜ : Set _)).hasSum
    have hsum : HasSum ((fun Q : HeightOneSpectrum (𝓞 M) =>
        ((Ideal.absNorm Q.asIdeal : ℕ) : ℝ) ^ (-s)) ∘ i)
        ((∑' v : (Sᶜ : Set _), ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ) ^ (-s)) +
          ∑' v : (Sᶜ : Set _), ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ) ^ (-s)) := by
      apply HasSum.sum
      · refine hT.congr_fun ?_
        rintro ⟨v, hv⟩
        show ((Ideal.absNorm (P v hv).asIdeal : ℕ) : ℝ) ^ (-s) = _
        rw [hN v hv]; rfl
      · refine hT.congr_fun ?_
        rintro ⟨v, hv⟩
        show ((Ideal.absNorm (P' v hv).asIdeal : ℕ) : ℝ) ^ (-s) = _
        rw [hN' v hv]; rfl
    have hle := tsum_comp_le_tsum_of_inj hg (fun _ => by positivity) hi
    rw [hsum.tsum_eq] at hle
    linarith
  obtain ⟨C, hC⟩ := (GlobalTheory.ChebCyc.primeSum_add_log_isBigO K).bound
  obtain ⟨D, hD⟩ := (GlobalTheory.ChebCyc.primeSum_add_log_isBigO M).bound
  have hlog : Tendsto (fun s : ℝ => Real.log (s - 1)) (𝓝[>] 1) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp ?_
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_id.sub continuous_const).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using hs
  have hev := hlog.eventually_lt_atBot (-(2 * C + D + 2 * c))
  have : ∀ᶠ s : ℝ in 𝓝[>] 1, False := by
    filter_upwards [hC, hD, hev, self_mem_nhdsWithin] with s h1 h2 h3 hs
    have h4 := key s hs
    rw [norm_one, mul_one, Real.norm_eq_abs, abs_le] at h1 h2
    linarith [h1.1, h2.2]
  exact this.exists.elim fun _ h => h
end GlobalTheory.Bauer
