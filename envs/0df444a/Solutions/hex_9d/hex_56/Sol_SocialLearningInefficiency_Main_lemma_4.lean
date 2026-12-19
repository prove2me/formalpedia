-- Prove2me | solution 1 for SocialLearningInefficiency.Main.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:57:38.914365+00:00
-- url     : https://prove2.me/submissions/86c2aa2f-d507-482d-9e76-60a43d041ad5

import Definitions.hex_a4.hex_de.Def_SocialLearningInefficiency_Main_BeliefUpdates
import Definitions.hex_c8.hex_97.Def_SocialLearningInefficiency_Main_SymmetricPrivateBeliefs
import Definitions.hex_d8.hex_d1.Def_SocialLearningInefficiency_Main_TailRegular

noncomputable section
open SocialLearningInefficiency.Main MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω} {α : ℝ}

private lemma hmono (m : Model Ω) : Monotone (highCDF m) := by
  intro x y h
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => le_trans hω h)

private lemma lmono (m : Model Ω) : Monotone (lowCDF m) := by
  intro x y h
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => le_trans hω h)

private lemma fmono (m : Model Ω) : Monotone (unconditionalCDF m) := by
  intro x y h
  exact div_le_div_of_nonneg_right (add_le_add (hmono m h) (lmono m h)) (by norm_num)

private lemma fnonneg (m : Model Ω) (x : ℝ) : 0 ≤ unconditionalCDF m x := by
  unfold unconditionalCDF highCDF lowCDF
  positivity

private lemma fcont (hc : ContinuousPrivateCDFs m) : Continuous (unconditionalCDF m) :=
  (hc.1.add hc.2).div_const _

private lemma low_bounds (hb : BayesConsistentPrivateBeliefs m) {q : ℝ} (hq : 0 < q)
    (hq' : q ≤ 1 / 2) : unconditionalCDF m q ≤ lowCDF m q ∧
    lowCDF m q ≤ 2 * unconditionalCDF m q ∧ highCDF m q ≤ 2 * q * unconditionalCDF m q := by
  obtain ⟨e, f⟩ := hb.2 q ⟨hq.le, by linarith⟩
  have hI := intervalIntegral.integral_nonneg_of_forall (μ := volume) hq.le (fnonneg m)
  have H : 0 ≤ highCDF m q := ENNReal.toReal_nonneg
  have E : 2 * unconditionalCDF m q = highCDF m q + lowCDF m q := by
    unfold unconditionalCDF; ring
  have h := mul_le_mul_of_nonneg_right hq' (fnonneg m q)
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma tails {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (α : ℝ)
    (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m)
    (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) :
    PowerTailAtZero (lowCDF m) α ∧ PowerTailAtZero (highCDF m) (α + 1) := by
  obtain ⟨ha, c, C, δ, hc, hcC, hd, ht⟩ := htail
  have hC := hc.trans_le hcC
  let b := c / (2 * C)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*C)).mpr (by linarith)
  let t := b ^ (1 / α)
  have ht0 : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := Real.rpow_le_one hb.le hb' (by positivity)
  have htp : C * t ^ α = c / 2 := by
    unfold t
    rw [← Real.rpow_mul hb.le, div_mul_cancel₀ _ ha.ne', Real.rpow_one]
    unfold b; field_simp
  constructor
  · refine ⟨c, 2*C, min δ (1/2), hc, by linarith, by positivity, ?_⟩
    intro q hq hq'
    obtain ⟨h, h'⟩ := ht q hq (lt_min_iff.mp hq').1
    obtain ⟨u, v, -⟩ := low_bounds hbayes hq (lt_min_iff.mp hq').2.le
    exact ⟨h.trans u, by linarith⟩
  refine ⟨t*c, 2*C, min δ (1/2), by positivity, by nlinarith, by positivity, ?_⟩
  intro q hq hq'
  obtain ⟨hδ, hhalf⟩ := lt_min_iff.mp hq'
  obtain ⟨h, h'⟩ := ht q hq hδ
  change t*c * q ^ (α+1) ≤ _ ∧ _ ≤ 2*C * q ^ (α+1)
  change c * q ^ α ≤ unconditionalCDF m q at h
  change unconditionalCDF m q ≤ C * q ^ α at h'
  rw [Real.rpow_add_one hq.ne']
  have hle : t*q ≤ q := mul_le_of_le_one_left hq.le ht1
  have hsmall := (ht (t*q) (by positivity) (hle.trans_lt hδ)).2
  change unconditionalCDF m (t*q) ≤ C * (t*q) ^ α at hsmall
  rw [Real.mul_rpow ht0.le hq.le, ← mul_assoc, htp] at hsmall
  have bound (a x : ℝ) (hax : a ≤ x) :
      (∫ u in a..x, unconditionalCDF m u) ≤ (x - a) * unconditionalCDF m x := by
    have hcmp := intervalIntegral.integral_mono_on hax
      ((fcont hcont).intervalIntegrable a x (μ := volume))
      (intervalIntegrable_const (c := unconditionalCDF m x)) (fun u hu => fmono m hu.2)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hcmp
  have hi := intervalIntegral.integral_add_adjacent_intervals
    ((fcont hcont).intervalIntegrable 0 (t*q) (μ := volume))
    ((fcont hcont).intervalIntegrable (t*q) q)
  have e := (hbayes.2 q ⟨hq.le, by linarith⟩).1
  have k := (low_bounds hbayes hq hhalf.le).2.2
  constructor
  · linarith [bound 0 (t*q) (by positivity), bound (t*q) q hle,
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t*q),
      mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ t*q)]
  · linarith [mul_le_mul_of_nonneg_left h' hq.le]

private lemma low_zero (hs : SymmetricPrivateBeliefs m) : lowCDF m 0 = 0 := by
  have he : highCDF m 1 = 1 := by
    have hun : m.highLaw {ω | m.privateBelief 0 ω ≤ 1} = 1 :=
      (mem_ae_iff_prob_eq_one (measurableSet_le (m.iid_high.1 0) measurable_const)).mp (show ∀ᵐ ω ∂m.highLaw, m.privateBelief 0 ω ≤ 1 from
        (m.privateBelief_high_range 0).mono fun _ h => h.2)
    simp [highCDF, hun]
  have h := hs 1 ⟨by norm_num, le_rfl⟩
  rw [he, sub_self] at h
  linarith

private lemma log_bounds {H L : ℝ} (hh : 0 ≤ H) (hl : 0 < L)
    (hd : H ≤ L / 2) (hl' : L ≤ 1 / 2) :
    L / 2 ≤ Real.log ((1-H)/(1-L)) ∧ Real.log ((1-H)/(1-L)) ≤ 2*L := by
  have hH : 0 < 1 - H := by linarith
  have hL : 0 < 1 - L := by linarith
  have hR : 0 < (1-H)/(1-L) := div_pos hH hL
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hR)
  rw [Real.log_inv, inv_div] at hi
  have a : (1-L)/(1-H) ≤ 1 - L/2 := by
    rw [div_le_iff₀ hH]; nlinarith
  have b : (1-H)/(1-L) ≤ 1 + 2*L := by
    rw [div_le_iff₀ hL]; nlinarith
  exact ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hR]⟩

theorem solution {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (α : ℝ)
    (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m)
    (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) :
    PowerTailAtZero (highUpdate m) α ∧
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
        ∀ μ : ℝ, 0 < μ → μ < δ → |lowUpdate m μ - Real.log μ| ≤ C := by
  obtain ⟨⟨a,A,d,ha,haA,hd,hL⟩, ⟨b,B,e,hb,hbB,he,hH⟩⟩ :=
    tails m α hcont hbayes hsymm htail
  have hA := ha.trans_le haA
  have hB := hb.trans_le hbB
  constructor
  · obtain ⟨u,hu,hsmall⟩ := Metric.continuousAt_iff.mp (hcont.2.continuousAt (x := 0))
      (1/2) (by norm_num)
    refine ⟨a/2, 2*A, min d (min u (1/4)), by positivity, by linarith, by positivity, ?_⟩
    intro q hq hq'
    simp only [lt_min_iff] at hq'
    obtain ⟨l,l'⟩ := hL q hq hq'.1
    have pos : 0 < lowCDF m q := lt_of_lt_of_le (by exact mul_pos ha (Real.rpow_pos_of_pos hq α)) l
    obtain ⟨f,-,g⟩ := low_bounds hbayes hq (by linarith [hq'.2.2])
    have hqL : lowCDF m q ≤ 1/2 := by
      have hx := hsmall (x := q) (by simpa [Real.dist_eq, abs_of_pos hq] using hq'.2.1)
      simpa [Real.dist_eq, low_zero hsymm, abs_of_pos pos] using hx.le
    have hqH : highCDF m q ≤ lowCDF m q / 2 := by
      linarith [mul_le_mul_of_nonneg_right hq'.2.2.le (fnonneg m q)]
    obtain ⟨j,k⟩ := log_bounds (H := highCDF m q) ENNReal.toReal_nonneg pos hqH hqL
    unfold highUpdate
    exact ⟨by linarith, by linarith⟩
  refine ⟨1 + |Real.log (b/A)| + |Real.log (B/a)|, min d e, by positivity, by positivity, ?_⟩
  intro q hq hq'
  obtain ⟨l,l'⟩ := hL q hq (lt_min_iff.mp hq').1
  obtain ⟨h,h'⟩ := hH q hq (lt_min_iff.mp hq').2
  change a * q ^ α ≤ lowCDF m q at l
  change lowCDF m q ≤ A * q ^ α at l'
  change b * q ^ (α + 1) ≤ highCDF m q at h
  change highCDF m q ≤ B * q ^ (α + 1) at h'
  rw [Real.rpow_add_one hq.ne'] at h h'
  have pos := lt_of_lt_of_le (mul_pos ha (Real.rpow_pos_of_pos hq α)) l
  have lo : b/A ≤ highCDF m q / lowCDF m q / q := by
    rw [le_div_iff₀ hq, le_div_iff₀ pos, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_iff₀ hA]
    linarith [mul_le_mul_of_nonneg_left l' (mul_pos hb hq).le, mul_le_mul_of_nonneg_right h hA.le]
  have hi : highCDF m q / lowCDF m q / q ≤ B/a := by
    rw [div_le_iff₀ hq, div_le_iff₀ pos, div_mul_eq_mul_div, div_mul_eq_mul_div,
      le_div_iff₀ ha]
    linarith [mul_le_mul_of_nonneg_left l (mul_pos hB hq).le, mul_le_mul_of_nonneg_right h' ha.le]
  have p0 := (div_pos hb hA).trans_le lo
  have p1 : 0 < highCDF m q / lowCDF m q := div_pos (lt_of_lt_of_le (by positivity) h) pos
  unfold lowUpdate
  rw [← Real.log_div p1.ne' hq.ne', abs_le]
  constructor
  · linarith [Real.log_le_log (div_pos hb hA) lo, neg_le_abs (Real.log (b/A)),
      abs_nonneg (Real.log (B/a))]
  · linarith [Real.log_le_log p0 hi, le_abs_self (Real.log (B/a)), abs_nonneg (Real.log (b/A))]
