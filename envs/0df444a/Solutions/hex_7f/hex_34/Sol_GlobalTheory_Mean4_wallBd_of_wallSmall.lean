-- Prove2me | solution 1 for GlobalTheory.Mean4.wallBd_of_wallSmall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:16:36.845971+00:00
-- url     : https://prove2.me/submissions/28a6790f-b4c5-41d3-8764-4959fa5aec69

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_76.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialLipschitzCoefficientBoundStatement
import Definitions.hex_b2.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsDenseInWallStatement
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallBoundOfPolySize
import Theorems.hex_fd.hex_3a.Thm_GlobalTheory_Mean4_wallPt_norm_le
import Theorems.hex_50.hex_33.Thm_GlobalTheory_Mean4_wallPt_sub_norm_le
import Theorems.hex_b4.hex_aa.Thm_GlobalTheory_Mean4_continuous_evS
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_30.hex_b8.Thm_GlobalTheory_T_polynomial_lipschitz_coefficient_bound
import Theorems.hex_1c.hex_e7.Thm_GlobalTheory_T_rational_points_dense_in_wall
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4
variable {D : D7} {Y : ShimX D.what₂.Tau}
namespace GlobalTheory.Mean4
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (A : SlopeTestRemainingChoices Y), ∀ (Φ : ℝ → Fn Y),
    2 < D.R.f * (Y.N - 1) → PolySize A Φ → Agree A → WallSmall A → WallBd Φ := by
  intro D Y A Φ hf ⟨C1, h1⟩ hA ⟨Cw, B1, hw⟩
  obtain ⟨s₀, hs₀, Ca, hA⟩ := hA 1
  obtain ⟨n, hn, hL⟩ := GlobalTheory.T.polynomial_lipschitz_coefficient_bound (Option (D.what₂.Tau × Fin Y.N)) (dimY Y + 1)
  have hK : 0 ≤ ‖A.dir‖ := norm_nonneg _
  have hf0 : 0 < D.R.f := by
    rcases Nat.eq_zero_or_pos D.R.f with h | h
    · rw [h] at hf; simp at hf
    · exact h
  have hfR : (0 : ℝ) < D.R.f := by exact_mod_cast hf0
  set K := ‖A.dir‖ with hKdef
  set κ : ℝ := 5 * (D.R.f : ℝ) with hκ
  have hκ0 : 0 < κ := by positivity
  set δ : ℝ := min s₀ (1 / (2 * (3 + K))) with hδ
  have hδ0 : 0 < δ := lt_min hs₀ (by positivity)
  obtain ⟨B2, hB2⟩ := exists_nat_ge (κ / δ)
  refine ⟨Cw + (Fintype.card Y.Comp : ℝ) * (|Ca| * κ ^ 2 + n * |C1| * (3 + K) * κ), max B1 (max B2 3), ?_⟩
  intro B hB τ₀ u hu
  have hB1 : B1 ≤ B := le_trans (le_max_left _ _) hB
  have hB2' : B2 ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB
  have hB3 : 3 ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB
  have hB3R : (3 : ℝ) ≤ B := by exact_mod_cast hB3
  have hBpos : (0 : ℝ) < B := by linarith
  have hlog : 1 ≤ Real.log B := by
    rw [Real.le_log_iff_exp_le hBpos]
    have := Real.exp_one_lt_d9
    linarith
  obtain ⟨hP, hsum⟩ := h1 B (by linarith)
  have hcont : Continuous fun u : Wt Y => atWt Y (Φ B) u := by
    have : (fun u : Wt Y => atWt Y (Φ B) u) = fun u => ∑ c, evS Y (A.Ps B c) u 0 := funext fun u => (hsum u).symm
    rw [this]
    exact continuous_finset_sum _ fun c _ => continuous_evS _
  have hcl := GlobalTheory.T.rational_points_dense_in_wall D.what₂.Tau Y.N Y.j τ₀ Y.j_pos Y.j_lt hu
  refine closure_minimal ?_ (isClosed_le hcont.abs continuous_const) hcl
  clear hcl hu u
  rintro u ⟨hu, hrat⟩
  obtain ⟨hdom, hsmall⟩ := hw B hB1 τ₀ u hu hrat _ rfl
  set t : ℚ := 5 * (D.R.f : ℚ) / B with ht
  have htR : (t : ℝ) = κ / B := by rw [ht, hκ]; push_cast; ring
  have ht0 : (0 : ℝ) < t := by rw [htR]; positivity
  have htδ : (t : ℝ) ≤ δ := by
    rw [htR, div_le_iff₀ hBpos]
    have h2 : κ / δ ≤ B := le_trans hB2 (by exact_mod_cast hB2')
    rw [div_le_iff₀ hδ0] at h2
    linarith
  have hts : (t : ℝ) ≤ s₀ := le_trans htδ (min_le_left _ _)
  have htK : (3 + K) * t ≤ 1 / 2 := by
    have h2 : (t : ℝ) ≤ 1 / (2 * (3 + K)) := le_trans htδ (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  have ht1 : (t : ℝ) ≤ 1 / 6 := by nlinarith
  have hrat' : IsRat Y (offWall Y τ₀ t u) := by
    intro τ i
    obtain ⟨q, hq⟩ := hrat τ i
    simp only [offWall]
    split_ifs
    · exact ⟨q + 2 * t, by rw [hq]; push_cast; ring⟩
    · exact ⟨q, by rw [hq]; simp⟩
  have hsup : supAbs Y (offWall Y τ₀ t u) ≤ 1 := by
    refine Real.iSup_le ?_ zero_le_one
    intro x
    have := abs_le.1 (hu.1 x.1 x.2)
    simp only [offWall]
    split_ifs <;> (rw [abs_le]; constructor <;> linarith)
  have hag := hA B (by linarith) (offWall Y τ₀ t u) (t ^ 2) hrat' hsup
    (by have : (0 : ℚ) < t := by exact_mod_cast ht0
        positivity)
    (by push_cast; nlinarith) (by push_cast; exact hdom)
  push_cast at hag
  have hdiff := wallPt_sub_norm_le A τ₀ u t ht0.le (by linarith)
  have hb := wallPt_norm_le u hu.1
  have ha : ‖wallPt (A.sh (offWall Y τ₀ t u) ((t : ℝ) ^ 2)) ((t : ℝ) ^ 2)‖ ≤ 1 := by
    have := norm_le_norm_add_norm_sub' (wallPt (A.sh (offWall Y τ₀ t u) ((t : ℝ) ^ 2)) ((t : ℝ) ^ 2)) (wallPt u 0)
    linarith
  have hc : ∀ c, |evS Y (A.Ps B c) u 0 - Y.arSelfC (Y.Mbar B (offWall Y τ₀ t u) (t ^ 2)) c| ≤
      (|Ca| * κ ^ 2 + n * |C1| * (3 + K) * κ) * Real.log B / B := by
    intro c
    have e1 := hag c
    have e2 : |evS Y (A.Ps B c) (A.sh (offWall Y τ₀ t u) ((t : ℝ) ^ 2)) ((t : ℝ) ^ 2) - evS Y (A.Ps B c) u 0| ≤ _ :=
      hL (A.Ps B c) (|C1| * Real.log B) _ _ (hP c).1
        (fun m => le_trans ((hP c).2 m) (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))) ha
        (le_trans hb (by norm_num))
    have e3 : n * (|C1| * Real.log B) * ‖wallPt (A.sh (offWall Y τ₀ t u) ((t : ℝ) ^ 2)) ((t : ℝ) ^ 2) - wallPt u 0‖ ≤
        n * |C1| * (3 + K) * κ * Real.log B / B := by
      refine le_trans (mul_le_mul_of_nonneg_left hdiff (by positivity)) (le_of_eq ?_)
      rw [htR]; ring
    have e4 : Ca * (t : ℝ) ^ 2 ≤ |Ca| * κ ^ 2 * Real.log B / B := by
      refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) ?_
      have e5 : (1 : ℝ) / B ≤ Real.log B := le_trans (by rw [div_le_one hBpos]; linarith) hlog
      calc |Ca| * (t : ℝ) ^ 2 = |Ca| * κ ^ 2 * (1 / B) / B := by rw [htR]; ring
        _ ≤ _ := by gcongr
    have e6 := abs_le.1 (le_trans e1 e4)
    have e7 := abs_le.1 (le_trans e2 e3)
    rw [add_mul, add_div, abs_le]
    constructor <;> linarith
  have hs : |atWt Y (Φ B) u - Y.arSelf (Y.Mbar B (offWall Y τ₀ t u) (t ^ 2))| ≤
      (Fintype.card Y.Comp : ℝ) * ((|Ca| * κ ^ 2 + n * |C1| * (3 + K) * κ) * Real.log B / B) := by
    rw [← hsum u, Y.arSelf_sum, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun c _ => hc c) ?_
    simp
  show |atWt Y (Φ B) u| ≤ _
  have e8 := abs_le.1 hs
  have e9 := abs_le.1 hsmall
  have e10 : (Cw + (Fintype.card Y.Comp : ℝ) * (|Ca| * κ ^ 2 + n * |C1| * (3 + K) * κ)) * Real.log B / B =
      Cw * Real.log B / B +
        (Fintype.card Y.Comp : ℝ) * ((|Ca| * κ ^ 2 + n * |C1| * (3 + K) * κ) * Real.log B / B) := by ring
  rw [e10, abs_le]
  constructor <;> linarith
end GlobalTheory.Mean4
