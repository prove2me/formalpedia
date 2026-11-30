-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobCube.norm_sq_left_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:04:47.204126+00:00
-- url     : https://prove2.me/submissions/186d237b-d73c-4bf3-8f51-c2cdf3062e56

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_e2.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoincareValueBoundOnCube
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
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
open MeasureTheory Matrix Finset
open scoped ContDiff ENNReal
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobCube
namespace GlobalTheory.CompanionTheory.SobCube
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {ε : ℝ} (hε : 0 < ε) (h h' : ℝ → V)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) ε, HasDerivAt h (h' s) s)
    (hc : ContinuousOn h' (Set.Icc 0 ε)) :
    ‖h 0‖ ^ 2 ≤ (2 / ε) * (∫ s in Set.Icc (0 : ℝ) ε, ‖h s‖ ^ 2)
      + (2 * ε) * ∫ s in Set.Icc (0 : ℝ) ε, ‖h' s‖ ^ 2 := by
  have hε' : (0 : ℝ) ≤ ε := hε.le
  have hu : Set.uIcc (0 : ℝ) ε = Set.Icc 0 ε := Set.uIcc_of_le hε'
  have hcu : ContinuousOn (fun s => ‖h' s‖) (Set.uIcc (0 : ℝ) ε) := by
    rw [hu]; exact hc.norm
  have hhc : ContinuousOn h (Set.Icc 0 ε) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  set A : ℝ := ∫ s in (0 : ℝ)..ε, ‖h' s‖ with hA
  set B : ℝ := ∫ s in (0 : ℝ)..ε, ‖h' s‖ ^ 2 with hB
  have hAnn : 0 ≤ A := intervalIntegral.integral_nonneg hε' (fun _ _ => norm_nonneg _)

  have step1 : ∀ s ∈ Set.Icc (0 : ℝ) ε, ‖h 0‖ ≤ ‖h s‖ + A := by
    intro s hs
    have hsub : Set.uIcc (0 : ℝ) s ⊆ Set.Icc 0 ε := by
      rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc le_rfl hs.2
    have hint : IntervalIntegrable h' volume 0 s := (hc.mono hsub).intervalIntegrable
    have hftc : ∫ y in (0 : ℝ)..s, h' y = h s - h 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hd y (hsub hy)) hint
    have h1 : ‖h s - h 0‖ ≤ ∫ y in (0 : ℝ)..s, ‖h' y‖ := by
      rw [← hftc]; exact intervalIntegral.norm_integral_le_integral_norm hs.1
    have h2 : ∫ y in (0 : ℝ)..s, ‖h' y‖ ≤ A :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) hcu.intervalIntegrable
    have h3 : ‖h 0‖ ≤ ‖h s‖ + ‖h s - h 0‖ := by
      have := norm_sub_le (h s) (h s - h 0)
      simpa using this
    linarith

  have step2 : A ^ 2 ≤ ε * B := by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..ε, (‖h' s‖ - A / ε) ^ 2 :=
      intervalIntegral.integral_nonneg hε' (fun _ _ => sq_nonneg _)
    have hi1 : IntervalIntegrable (fun s => ‖h' s‖ ^ 2) volume 0 ε :=
      (hcu.pow 2).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s => ‖h' s‖) volume 0 ε := hcu.intervalIntegrable
    have hexp : ∫ s in (0 : ℝ)..ε, (‖h' s‖ - A / ε) ^ 2 = B - 2 * (A / ε) * A + (A / ε) ^ 2 * ε := by
      have : ∀ s, (‖h' s‖ - A / ε) ^ 2 = ‖h' s‖ ^ 2 - 2 * (A / ε) * ‖h' s‖ + (A / ε) ^ 2 := by
        intro s; ring
      simp_rw [this]
      rw [intervalIntegral.integral_add (hi1.sub (hi2.const_mul _)) (by simp),
        intervalIntegral.integral_sub hi1 (hi2.const_mul _),
        intervalIntegral.integral_const_mul]
      simp [hA, hB]
      ring
    rw [hexp] at hnn
    have h4 : B - 2 * (A / ε) * A + (A / ε) ^ 2 * ε = B - A ^ 2 / ε := by
      field_simp
      ring
    rw [h4] at hnn
    have h5 : A ^ 2 / ε ≤ B := by linarith
    rw [div_le_iff₀ hε] at h5
    linarith

  have hi3 : IntervalIntegrable (fun s => ‖h s‖ ^ 2) volume 0 ε := by
    have : ContinuousOn (fun s => ‖h s‖ ^ 2) (Set.uIcc (0 : ℝ) ε) := by
      rw [hu]; exact hhc.norm.pow 2
    exact this.intervalIntegrable
  have step3 : ε * ‖h 0‖ ^ 2 ≤ 2 * (∫ s in (0 : ℝ)..ε, ‖h s‖ ^ 2) + ε * (2 * A ^ 2) := by
    have hmono : ∫ _s in (0 : ℝ)..ε, ‖h 0‖ ^ 2 ≤ ∫ s in (0 : ℝ)..ε, (2 * ‖h s‖ ^ 2 + 2 * A ^ 2) := by
      refine intervalIntegral.integral_mono_on hε' (by simp)
        ((hi3.const_mul 2).add (by simp)) ?_
      intro s hs
      have h6 := step1 s hs
      have h7 : ‖h 0‖ ^ 2 ≤ (‖h s‖ + A) ^ 2 := by gcongr
      nlinarith [sq_nonneg (‖h s‖ - A)]
    rw [intervalIntegral.integral_add (hi3.const_mul 2) (by simp),
      intervalIntegral.integral_const_mul] at hmono
    simp at hmono
    linarith
  have conv : ∀ f : ℝ → ℝ, ∫ s in Set.Icc (0 : ℝ) ε, f s = ∫ s in (0 : ℝ)..ε, f s := by
    intro f
    rw [intervalIntegral.integral_of_le hε', integral_Icc_eq_integral_Ioc]
  rw [conv, conv, ← hB]
  have h8 : ‖h 0‖ ^ 2 ≤ (2 * (∫ s in (0 : ℝ)..ε, ‖h s‖ ^ 2) + ε * (2 * A ^ 2)) / ε := by
    rw [le_div_iff₀ hε]; linarith
  have h9 : (2 * (∫ s in (0 : ℝ)..ε, ‖h s‖ ^ 2) + ε * (2 * A ^ 2)) / ε
      = 2 / ε * (∫ s in (0 : ℝ)..ε, ‖h s‖ ^ 2) + 2 * A ^ 2 := by
    field_simp
  nlinarith
end GlobalTheory.CompanionTheory.SobCube
