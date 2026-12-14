-- Prove2me | solution 1 for CryptoMiningMFG.value_product_form
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:46:23.675167+00:00
-- url     : https://prove2.me/submissions/2f86dd53-00df-4f2f-ba0c-6fe4c2322690

import Mathlib
import Definitions.hex_d0.hex_07.Def_CryptoMiningMFG_Admissible
import Definitions.hex_6d.hex_ca.Def_CryptoMiningMFG_Value

open MeasureTheory ProbabilityTheory Set CryptoMiningMFG
open scoped ENNReal

private def noRewardClocks (P : Model) : Set (ℕ → ℝ) :=
  (fun E => E 0) ⁻¹' Ioi (P.K * (P.T - P.t0))

private lemma clocks_measurable (P : Model) : MeasurableSet (noRewardClocks P) :=
  (measurable_pi_apply 0) measurableSet_Ioi

private lemma clocks_positive (P : Model) : 0 < clockLaw (noRewardClocks P) := by
  let B := P.K * (P.T - P.t0)
  have hB : 0 ≤ B := mul_nonneg P.K_pos.le (sub_nonneg.mpr P.t0_lt_T.le)
  have hpre : clockLaw (noRewardClocks P) = expMeasure 1 (Ioi B) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) 0).measure_preimage
      measurableSet_Ioi.nullMeasurableSet
  rw [hpre]
  have hreal : (expMeasure 1).real (Ioi B) = Real.exp (-B) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
      cdf_expMeasure_eq one_pos, if_pos hB, one_mul]
    ring
  have hpos : 0 < (expMeasure 1).real (Ioi B) := hreal.symm ▸ Real.exp_pos (-B)
  exact (ENNReal.toReal_pos_iff.mp hpos).1

private lemma cum_bound (P : Model) (abar : ℝ → ℝ) (ha : Admissible P abar)
    (t s : ℝ) (u : Control) (τ : Fin 0 → ℝ) :
    u.cumIntensity P abar t 0 τ s ≤ ENNReal.ofReal (P.K * (P.T - P.t0)) := by
  classical
  let S := Icc P.t0 P.T
  have hdom (v : ℝ) : ENNReal.ofReal (u.intensity P abar 0 τ v) ≤
      S.indicator (fun _ => ENNReal.ofReal P.K) v := by
    unfold Control.intensity
    split_ifs with h
    · rw [indicator_of_mem (s := S) h.1]
      apply ENNReal.ofReal_le_ofReal
      have hp := mul_pos P.M_pos (ha.2 v h.1)
      apply (div_le_iff₀ (add_pos h.2 hp)).mpr
      nlinarith [mul_pos P.K_pos hp]
    · simp
  unfold Control.cumIntensity
  calc
    _ ≤ ∫⁻ v, ENNReal.ofReal (u.intensity P abar 0 τ v) := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ v, S.indicator (fun _ => ENNReal.ofReal P.K) v := lintegral_mono hdom
    _ = _ := by
      rw [lintegral_indicator (show MeasurableSet S from measurableSet_Icc), setLIntegral_const,
        show volume S = ENNReal.ofReal (P.T - P.t0) from Real.volume_Icc,
        ENNReal.ofReal_mul P.K_pos.le]

private lemma count_on_tail (P : Model) (abar : ℝ → ℝ) (ha : Admissible P abar)
    (t : ℝ) (u : Control) (E : ℕ → ℝ) (he : E ∈ noRewardClocks P) :
    u.rewardCount P abar t E P.T = 0 := by
  classical
  change P.K * (P.T - P.t0) < E 0 at he
  have he' : ENNReal.ofReal (P.K * (P.T - P.t0)) < ENNReal.ofReal (E 0) :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_trans (mul_pos P.K_pos (sub_pos.mpr P.t0_lt_T)) he)).mpr he
  have hn (τ : Fin 0 → ℝ) : u.nextReward P abar t 0 τ (E 0) = none := by
    unfold Control.nextReward
    rw [if_neg]
    rintro ⟨s, _, hs⟩
    exact (not_le_of_gt he') (hs.trans (cum_bound P abar ha t s u τ))
  have hh (j : ℕ) : u.history P abar t E (j+1) = none := by
    induction j with
    | zero => simp [Control.history, hn]
    | succ n ih => rw [Control.history, ih]; rfl
  unfold Control.rewardCount
  have empty : {j : ℕ | 1 ≤ j ∧ u.rewardTime P abar t E j ≤ (P.T : WithTop ℝ)} = ∅ := by
    ext j
    cases j with
    | zero => simp
    | succ n => simp [Control.rewardTime, hh]
  simp [empty]

private lemma inf_bounds (P : Model) (abar : ℝ → ℝ) (ha : Admissible P abar) (t : ℝ) :
    0 < (⨅ u : Control, costExp P abar t 0 u) ∧ (⨅ u : Control, costExp P abar t 0 u) < ∞ := by
  classical
  constructor
  · apply lt_of_lt_of_le (clocks_positive P)
    apply le_iInf
    intro u
    unfold costExp
    calc
      _ = ∫⁻ E, (noRewardClocks P).indicator (fun _ => (1 : ℝ≥0∞)) E ∂clockLaw := by
        rw [lintegral_indicator (clocks_measurable P), setLIntegral_const, one_mul]
      _ ≤ _ := by
        apply lintegral_mono
        intro E
        by_cases h : E ∈ noRewardClocks P
        · have hn := count_on_tail P abar ha t u E h
          simp only [indicator_of_mem h, hn, ENat.zero_ne_top, if_false]
          have hw : u.wealth P abar t 0 E P.T ≤ 0 := by
            simp only [Control.wealth, hn, ENat.toNat_zero, Nat.cast_zero, mul_zero, add_zero, zero_sub]
            exact neg_nonpos.mpr (mul_nonneg P.c_pos.le ENNReal.toReal_nonneg)
          exact_mod_cast ENNReal.ofReal_le_ofReal (Real.one_le_exp (show 0 ≤ -P.γ * u.wealth P abar t 0 E P.T from mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr P.γ_pos.le) hw))
        · simp [indicator_of_notMem h]
  · refine lt_of_le_of_lt (iInf_le _ (constControl 0)) ?_
    let u := constControl 0
    have hrate (E : ℕ → ℝ) (s : ℝ) : u.rateAt P abar t E s = 0 := by
      unfold Control.rateAt
      apply Eq.trans (b := ∑' _ : ℕ, (0 : ℝ)) _ tsum_zero
      apply tsum_congr
      intro j
      cases u.history P abar t E j <;> simp [u, constControl]
    have hw (E : ℕ → ℝ) : 0 ≤ u.wealth P abar t 0 E P.T := by
      simp [Control.wealth, hrate]
      exact mul_nonneg P.r_pos.le (Nat.cast_nonneg _)
    let _ : IsProbabilityMeasure clockLaw := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => expMeasure 1)))
    unfold costExp
    apply lt_of_le_of_lt (b := ∫⁻ _ : ℕ → ℝ, (1 : ℝ≥0∞) ∂clockLaw) (lintegral_mono ?_) (by simp)
    intro E
    dsimp only
    split_ifs
    · exact zero_le
    · simpa using ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.γ_pos.le) (hw E)))

private lemma cost_shift (P : Model) (abar : ℝ → ℝ) (t x : ℝ) (u : Control) :
    costExp P abar t x u = ENNReal.ofReal (Real.exp (-P.γ*x)) * costExp P abar t 0 u := by
  classical
  unfold costExp
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro E
  split_ifs
  · simp
  · have hw : u.wealth P abar t x E P.T = x + u.wealth P abar t 0 E P.T := by
      unfold Control.wealth; ring
    rw [hw, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

set_option linter.unusedVariables false in
theorem solution (P : Model) (abar : ℝ → ℝ) (habar : Admissible P abar)
    (t : ℝ) (ht : t ∈ Set.Icc P.t0 P.T) :
    (∃ h : ℝ, 0 < h ∧ ∀ x : ℝ, value P t x abar = P.U x * h) ∧
    ∀ x : ℝ, DifferentiableAt ℝ (fun y => value P t y abar) x ∧
      0 < deriv (fun y => value P t y abar) x ∧
      0 < value P t (x + P.r) abar - value P t x abar ∧
      (value P t (x + P.r) abar - value P t x abar) / deriv (fun y => value P t y abar) x
        = P.w := by
  let H := ⨅ u : Control, costExp P abar t 0 u
  obtain ⟨hp,hf⟩ := inf_bounds P abar habar t
  have hh : 0 < H.toReal := ENNReal.toReal_pos hp.ne' hf.ne
  have form (x : ℝ) : value P t x abar = P.U x * H.toReal := by
    unfold value Model.U
    simp_rw [cost_shift P abar t x]
    rw [← ENNReal.mul_iInf_of_ne (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))) ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    dsimp [H]; ring
  refine ⟨⟨H.toReal, hh, form⟩, ?_⟩
  intro x
  have hd : HasDerivAt (fun y => value P t y abar) (Real.exp (-P.γ*x) * H.toReal) x := by
    simp_rw [form]
    have D := ((((hasDerivAt_id x).const_mul (-P.γ)).exp.const_mul (-(1/P.γ))).mul_const H.toReal)
    convert D using 1 <;> try rfl
    simp only [id_eq, mul_one]
    field_simp [P.γ_pos.ne']
  have hr : 0 < 1 - Real.exp (-P.γ * P.r) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr P.γ_pos) P.r_pos))
  have delta : value P t (x + P.r) abar - value P t x abar =
      (Real.exp (-P.γ * x) * H.toReal) * P.w := by
    rw [form, form]; unfold Model.U Model.w
    rw [mul_add, Real.exp_add]; ring
  have dpos := mul_pos (Real.exp_pos (-P.γ*x)) hh
  exact ⟨hd.differentiableAt, hd.deriv ▸ dpos, delta ▸ mul_pos dpos (div_pos hr P.γ_pos),
    by rw [delta, hd.deriv]; field_simp [dpos.ne']⟩
