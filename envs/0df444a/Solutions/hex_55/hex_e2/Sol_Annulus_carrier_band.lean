-- Prove2me | solution 1 for Annulus.carrier_band
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:16.06814+00:00
-- url     : https://prove2.me/submissions/9fe8fdab-2683-41cb-ba27-5ae90927a443

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_f8.hex_7d.Def_PlanksLean_Overlap_Carrier
public import Theorems.hex_21.hex_3a.Thm_Annulus_sigma_sq
public import Theorems.hex_e4.hex_42.Thm_Annulus_abs_sub_mid_le_of_mem_carrierBand
public import Theorems.hex_9b.hex_40.Thm_Annulus_norm_le_of_mem_carrierBand
public import Theorems.hex_13.hex_39.Thm_Annulus_Plank_abs_mid_le_of_mem_carrier
public import Theorems.hex_7b.hex_5e.Thm_Annulus_Plank_ang_comm
public import Theorems.hex_bf.hex_f5.Thm_Annulus_Plank_ang_le
public import Theorems.hex_78.hex_86.Thm_Annulus_Plank_ang_nonneg
public import Theorems.hex_ac.hex_46.Thm_Annulus_Plank_crossPt_mem_left
public import Theorems.hex_91.hex_ff.Thm_Annulus_Plank_crossPt_mem_right
public import Theorems.hex_5b.hex_7c.Thm_Annulus_Plank_mem_carrier_iff
public import Theorems.hex_df.hex_54.Thm_Annulus_Plank_norm_sub_crossPt_le
public import Theorems.hex_07.hex_93.Thm_Annulus_Plank_sin_ang
public import Theorems.hex_7b.hex_76.Thm_Annulus_Plank_sin_ang_le_one
public import Theorems.hex_9e.hex_a8.Thm_Annulus_Plank_sin_ang_pos
public import Theorems.hex_10.hex_5f.Thm_Annulus_hull_subset_strip
public import Theorems.hex_22.hex_ce.Thm_Annulus_kRho_pos
public import Theorems.hex_c0.hex_bd.Thm_Annulus_rect_mem_hull
public import Theorems.hex_d3.hex_33.Thm_Annulus_two_div_pi_mul_le_sin
public import Theorems.hex_53.hex_56.Thm_Annulus_volume_hull_le


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
set_option maxHeartbeats 2000000
namespace Annulus
theorem _root_.solution (P : ι → Plank) {w : ℝ} (hw0 : 0 < w) (hw : EqualWidth P w)
    (hsep : AngleSep P w) {S : Finset ι} {k l : ι} (hcand : IsCandidate P k l)
    (hnr : ¬ IsRemovable P k l)
    (hmax : ∀ m ∈ S, IsCandidate P k m →
      |inner ℝ (J (P k).n) (P m).n| ≤ |inner ℝ (J (P k).n) (P l).n|) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      volume (carrierBand (P k) σ (7 / 100 * kRho * |inner ℝ (J (P k).n) (P l).n|) \
          holeS P S) ≤
        ENNReal.ofReal (kTau * (8 * kRho ^ 2 * |inner ℝ (J (P k).n) (P l).n|)) ∧
      carrierBand (P k) σ (7 / 100 * kRho * |inner ℝ (J (P k).n) (P l).n|) ⊆ ball 0 1 := by
  classical
  obtain ⟨hkl, hcen, hdeep, hang, c, hc, hck, hcl⟩ := hcand
  have hρ := kRho_pos
  set s := |inner ℝ (J (P k).n) (P l).n| with hs_def
  set n := (P k).n with hn_def
  have hs0 : 0 < s := Plank.sin_ang_pos hang
  have hs1 : s ≤ 1 := Plank.sin_ang_le_one _ _
  set h := 7 / 100 * kRho * s with hh_def
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 7 / 100 * kRho := by
    have := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ 7 / 100 * kRho)
    simpa [hh_def] using this
  -- `w` is tiny
  have hβ := Plank.ang_nonneg (P k) (P l)
  have hβ2 := Plank.ang_le (P k) (P l)
  have hwsep := hsep k l hang
  have hsβ : (P k).ang (P l) / 2 ≤ s := by
    have h1 := two_div_pi_mul_le_sin hβ hβ2
    rw [Plank.sin_ang] at h1
    have h2 : 1 / 2 ≤ 2 / π := by rw [le_div_iff₀ pi_pos]; linarith [pi_le_four]
    nlinarith
  have hwh : w / 2 ≤ h := by
    norm_num [kA] at hwsep
    simp only [hh_def]
    nlinarith
  have hwρ : w ≤ kRho / 1000 := by
    norm_num [kA] at hwsep
    nlinarith [pi_le_four]
  have hcP : c ∈ chord (P k) := ⟨hck, mem_closedBall_zero_iff.2 hc⟩
  have hcQ : c ∈ chord (P l) := ⟨hcl, mem_closedBall_zero_iff.2 hc⟩
  obtain ⟨σ, hσ, hrect⟩ := rect_mem_hull hcen hdeep hck hcl hs0
  -- the band lies in the hull
  have hband_hull : carrierBand (P k) σ h ⊆ hull (P k) (P l) := by
    intro x hx
    have hu : |inner ℝ x (J n)| ≤ 3 / 5 * kRho := hx.1
    have hv : σ * (inner ℝ x n - (P k).mid) ≤ 11 / 100 * kRho * s := by
      have := hx.2.2
      have : h ≤ 11 / 100 * kRho * s := by simp only [hh_def]; nlinarith
      linarith
    have := hrect _ _ hu hx.2.1 hv
    convert this using 1
    rw [← mul_assoc, sigma_sq hσ, one_mul]
    conv_lhs => rw [decomp_frame (P k).norm_n x]
    module
  have hhull := hull_subset_strip hcP hcQ
  have hband_ball : carrierBand (P k) σ h ⊆ ball 0 1 := by
    intro x hx
    have := (hhull (hband_hull hx)).1
    rw [mem_closedBall_zero_iff] at this
    rw [mem_ball_zero_iff]
    have : kRho < 1 := by norm_num [kRho]
    linarith
  refine ⟨σ, hσ, ?_, hband_ball⟩
  -- every survivor meeting the band belongs to `N(P_k, P_l)`
  have hsub : carrierBand (P k) σ h \ holeS P S ⊆
      hull (P k) (P l) ∩ ⋃ m ∈ nbhdFam P k l, (P m).carrier := by
    rintro x ⟨hx, hxH⟩
    refine ⟨hband_hull hx, ?_⟩
    have hxS : ∃ m ∈ S, x ∈ (P m).carrier := by
      by_contra hcon
      push_neg at hcon
      exact hxH ⟨hband_ball hx, by simpa using hcon⟩
    obtain ⟨m, hmS, hxm⟩ := hxS
    simp only [mem_iUnion]
    refine ⟨m, ?_, hxm⟩
    by_contra hmN
    simp only [nbhdFam, mem_setOf_eq, not_lt, le_min_iff] at hmN
    have hgt : (P k).ang (P l) < (P k).ang (P m) := by
      rw [Plank.ang_comm (P k) (P m)]
      have : 0 < (P k).ang (P l) := lt_of_le_of_ne hβ (Ne.symm hang)
      linarith [hmN.1]
    have hsin : s < |inner ℝ (J n) (P m).n| := by
      rw [← Plank.sin_ang, hs_def, ← Plank.sin_ang]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (Plank.ang_le _ _) hgt
    have hangm : (P k).ang (P m) ≠ 0 := by linarith [hβ]
    have hxnorm := norm_le_of_mem_carrierBand hσ hcen hh1 hx
    have hcand' : IsCandidate P k m := by
      refine ⟨?_, hcen, ?_, hangm, (P k).crossPt (P m), ?_, Plank.crossPt_mem_left _ _,
        Plank.crossPt_mem_right hangm⟩
      · rintro rfl
        rw [inner_J_self, abs_zero] at hsin
        linarith
      · have := Plank.abs_mid_le_of_mem_carrier hxm
        rw [hw m] at this
        unfold IsDeep
        linarith
      · have hsm : 0 < |inner ℝ (J n) (P m).n| := by linarith
        have h1 : |inner ℝ x (P k).n - (P k).mid| ≤ h := abs_sub_mid_le_of_mem_carrierBand hσ hx
        have h2 : |inner ℝ x (P m).n - (P m).mid| ≤ h := by
          have := (P m).mem_carrier_iff x |>.1 hxm
          rw [hw m] at this; linarith
        have h3 := Plank.norm_sub_crossPt_le hangm h1 h2
        have h4 : 2 * h / |inner ℝ (J n) (P m).n| ≤ 14 / 100 * kRho := by
          rw [div_le_iff₀ hsm]
          simp only [hh_def]
          nlinarith
        have h5 : ‖(P k).crossPt (P m)‖ ≤ ‖x‖ + ‖x - (P k).crossPt (P m)‖ := by
          calc ‖(P k).crossPt (P m)‖ = ‖x - (x - (P k).crossPt (P m))‖ := by rw [sub_sub_cancel]
            _ ≤ _ := norm_sub_le _ _
        linarith
    have := hmax m hmS hcand'
    linarith
  -- non-removability
  have hlt : volume (hull (P k) (P l) ∩ ⋃ m ∈ nbhdFam P k l, (P m).carrier) <
      ENNReal.ofReal kTau * volume (hull (P k) (P l)) := by
    by_contra hcon
    push_neg at hcon
    exact hnr ⟨⟨hkl, hcen, hdeep, hang, c, hc, hck, hcl⟩, hcon⟩
  calc volume (carrierBand (P k) σ h \ holeS P S)
      ≤ volume (hull (P k) (P l) ∩ ⋃ m ∈ nbhdFam P k l, (P m).carrier) := measure_mono hsub
    _ ≤ ENNReal.ofReal kTau * volume (hull (P k) (P l)) := hlt.le
    _ ≤ ENNReal.ofReal kTau * ENNReal.ofReal (8 * kRho ^ 2 * s) := by
        gcongr; exact volume_hull_le hcP hcQ
    _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num [kTau])]
end Annulus
