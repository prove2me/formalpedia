-- Prove2me | solution 1 for HopfieldPSpin.Shattering.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:14:13.140943+00:00
-- url     : https://prove2.me/submissions/4e7cbc79-994a-4426-bf47-0060022c2e7a

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

private noncomputable def rate (t : ℝ) : ℝ :=
  Real.log 2 - Real.binEntropy ((1 - t) / 2)
private noncomputable def value (p : ℕ) (t : ℝ) : ℝ :=
  (1 + t ^ p) / t ^ p * rate t
private noncomputable def lambdaP (p : ℕ) : ℝ :=
  ⨅ t : Set.Ioc (0 : ℝ) 1, value p t

private theorem rate_zero : rate 0 = 0 := by
  simp [rate, one_div]
private theorem rate_one : rate 1 = Real.log 2 := by simp [rate]
private theorem rate_continuous : Continuous rate := by
  exact continuous_const.sub (Real.binEntropy_continuous.comp
    ((continuous_const.sub continuous_id).div_const 2))
private theorem rate_nonneg (t : ℝ) : 0 ≤ rate t := by
  exact sub_nonneg.mpr Real.binEntropy_le_log_two
private theorem rate_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : rate t ≤ Real.log 2 := by
  have h := Real.binEntropy_nonneg (show 0 ≤ (1-t)/2 by linarith)
    (show (1-t)/2 ≤ 1 by linarith)
  dsimp [rate]
  linarith
private theorem rate_mono : MonotoneOn rate (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have h := Real.binEntropy_strictMonoOn.monotoneOn
    (show (1-y)/2 ∈ Set.Icc (0 : ℝ) 2⁻¹ by constructor <;> norm_num at * <;> linarith [hy.1,hy.2])
    (show (1-x)/2 ∈ Set.Icc (0 : ℝ) 2⁻¹ by constructor <;> norm_num at * <;> linarith [hx.1,hx.2])
    (show (1-y)/2 ≤ (1-x)/2 by linarith)
  exact sub_le_sub_left h _

private theorem rate_deriv (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ => rate x - x^2 / 4)
      ((Real.log (1+t) - Real.log (1-t)) / 2 - t / 2) t := by
  have hp : 0 < (1-t)/2 := by linarith
  have hp1 : (1-t)/2 < 1 := by linarith
  have hg : HasDerivAt (fun x : ℝ => (1-x)/2) (-1/2) t := by
    convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).div_const 2 using 1 <;> try rfl
    ring
  have hb := (Real.hasDerivAt_binEntropy hp.ne' (ne_of_lt hp1)).comp t hg
  have hd := ((hasDerivAt_const t (Real.log 2)).sub hb).sub
    (((hasDerivAt_id' t).pow 2).div_const 4)
  convert hd using 1 <;> try rfl
  rw [show 1 - (1-t)/2 = (1+t)/2 by ring]
  rw [Real.log_div (show 1+t ≠ 0 by linarith) (by norm_num),
    Real.log_div (show 1-t ≠ 0 by linarith) (by norm_num)]
  ring

private theorem rate_quadratic {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t^2 / 4 ≤ rate t := by
  rcases lt_or_eq_of_le ht1 with ht1 | rfl
  · have hc : Continuous (fun x : ℝ => rate x - x^2 / 4) :=
      rate_continuous.sub ((continuous_id.pow 2).div_const 4)
    have hm : MonotoneOn (fun x : ℝ => rate x - x^2 / 4) (Set.Icc 0 t) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
        (f' := fun x => (Real.log (1+x) - Real.log (1-x))/2 - x/2)
      · intro x hx
        rw [interior_Icc] at hx
        exact (rate_deriv x hx.1.le (hx.2.trans ht1)).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hp := Real.log_nonneg (show 1 ≤ 1+x by linarith [hx.1])
        have hn := Real.log_le_sub_one_of_pos (show 0 < 1-x by linarith [hx.2])
        linarith
    have hh := hm ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    dsimp only at hh
    rw [rate_zero] at hh
    nlinarith
  · rw [rate_one]
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith

private theorem value_nonneg (p : ℕ) (t : Set.Ioc (0 : ℝ) 1) : 0 ≤ value p t := by
  have ht : 0 < (t : ℝ) := t.property.1
  exact mul_nonneg (div_nonneg (by positivity) (pow_nonneg ht.le _)) (rate_nonneg _)
private theorem lambda_nonneg (p : ℕ) : 0 ≤ lambdaP p := by
  letI : Nonempty (Set.Ioc (0 : ℝ) 1) := ⟨⟨1, by norm_num⟩⟩
  exact le_ciInf (value_nonneg p)
private theorem lambda_upper (p : ℕ) : lambdaP p ≤ 2 * Real.log 2 := by
  have hb : BddBelow (Set.range (fun t : Set.Ioc (0 : ℝ) 1 => value p t)) := by
    refine ⟨0, ?_⟩
    rintro x ⟨t, rfl⟩
    exact value_nonneg p t
  have h := ciInf_le hb (⟨1, by norm_num⟩ : Set.Ioc (0 : ℝ) 1)
  norm_num [value, rate_one] at h
  exact h

private theorem near_lower {a t : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ t) (ht1 : t ≤ 1)
    (ht0 : 0 < t) (p : ℕ) : 2 * rate a ≤ value p t := by
  have htp : 0 < t^p := pow_pos ht0 _
  have htp1 : t^p ≤ 1 := pow_le_one₀ ht0.le ht1
  have hrate := rate_mono ⟨ha0, hat.trans ht1⟩ ⟨ht0.le, ht1⟩ hat
  have hnon := rate_nonneg a
  rw [value, div_mul_eq_mul_div, le_div_iff₀ htp]
  nlinarith [mul_nonneg (sub_nonneg.mpr htp1) hnon,
    mul_nonneg (show 0 ≤ 1+t^p by positivity) (sub_nonneg.mpr hrate)]

private theorem far_lower {a t C : ℝ} (hC : 0 ≤ C) (ht0 : 0 < t)
    (hta : t ≤ a) (ha1 : a < 1) (n : ℕ) (hsmall : 4 * C * a^n ≤ 1) :
    C ≤ value (n+2) t := by
  have htn : t^n ≤ a^n := pow_le_pow_left₀ ht0.le hta _
  have hsmallt : 4 * C * t^n ≤ 1 :=
    (mul_le_mul_of_nonneg_left htn (by positivity)).trans hsmall
  have hsq := mul_le_mul_of_nonneg_right hsmallt (sq_nonneg t)
  have htp : 0 < t^(n+2) := pow_pos ht0 _
  have hid : t^(n+2) = t^n * t^2 := pow_add t n 2
  have hI := rate_quadratic ht0.le (hta.trans ha1.le)
  have hprod := mul_nonneg (pow_nonneg ht0.le (n+2)) (rate_nonneg t)
  rw [value, div_mul_eq_mul_div, le_div_iff₀ htp]
  rw [hid] at hprod ⊢
  nlinarith

/-- The scalar variational threshold converges to twice the logarithm of two. -/
theorem solution : Tendsto (fun p : ℕ => lambdaP p) atTop (𝓝 (2 * Real.log 2)) := by
  apply (tendsto_add_atTop_iff_nat 2).mp
  rw [tendsto_order]
  constructor
  · intro b hb
    by_cases hb0 : b < 0
    · exact Filter.Eventually.of_forall fun n => hb0.trans_le (lambda_nonneg (n+2))
    have hb0 : 0 ≤ b := le_of_not_gt hb0
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let c : ℝ := (b + 2 * Real.log 2) / 4
    have hc0 : 0 < c := by dsimp [c]; linarith
    have hc1 : c < Real.log 2 := by dsimp [c]; linarith
    have hbc : b < 2*c := by dsimp [c]; linarith
    obtain ⟨a, ha, hac⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
      rate_continuous.continuousOn (show c ∈ Set.Icc (rate 0) (rate 1) by
        rw [rate_zero, rate_one]; exact ⟨hc0.le, hc1.le⟩)
    have ha0 : 0 < a := by
      by_contra hn
      have haz : a=0 := le_antisymm (le_of_not_gt hn) ha.1
      rw [haz, rate_zero] at hac
      linarith
    have ha1 : a < 1 := by
      by_contra hn
      have hao : a=1 := le_antisymm ha.2 (le_of_not_gt hn)
      rw [hao, rate_one] at hac
      linarith
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).const_mul
      (4 * (2 * Real.log 2))
    have he : ∀ᶠ n : ℕ in atTop, 4 * (2*Real.log 2) * a^n < 1 := by
      exact hp.eventually (gt_mem_nhds (by simp))
    filter_upwards [he] with n hn
    have hl : 2 * rate a ≤ lambdaP (n+2) := by
      letI : Nonempty (Set.Ioc (0 : ℝ) 1) := ⟨⟨1, by norm_num⟩⟩
      apply le_ciInf
      intro t
      rcases le_total a (t : ℝ) with hat | hta
      · exact near_lower ha0.le hat t.property.2 t.property.1 (n+2)
      · exact (mul_le_mul_of_nonneg_left (rate_le ha.1 ha.2) (by norm_num)).trans
          (far_lower (by positivity) t.property.1 hta ha1 n hn.le)
    rw [hac] at hl
    exact hbc.trans_le hl
  · intro b hb
    exact Filter.Eventually.of_forall fun n => (lambda_upper (n+2)).trans_lt hb

#print axioms solution
