-- Prove2me | solution 1 for IncentInfoAcq.section6_difference_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:54:22.580567+00:00
-- url     : https://prove2.me/submissions/f1a7e952-b4fa-420b-be8d-8997fee0d621

import Mathlib
import Definitions.hex_97.hex_66.Def_IncentInfoAcq_Implementation
import Definitions.hex_e2.hex_73.Def_IncentInfoAcq_GeneralTransfer
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity
import Theorems.hex_98.hex_3e.Thm_IncentInfoAcq_lemma_3
import Theorems.hex_07.hex_49.Thm_IncentInfoAcq_lemma_5
import Theorems.hex_c1.hex_74.Thm_IncentInfoAcq_cutoff_truthful
import Theorems.hex_d7.hex_8b.Thm_IncentInfoAcq_etaInv_finite

open MeasureTheory Set Filter Topology

namespace IncentInfoAcq
namespace S6

lemma T4_A1_diff {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) : Differentiable ℝ ϕ :=
  hϕ.1.differentiable one_ne_zero

lemma T4_A1_cont_deriv {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) : Continuous (deriv ϕ) :=
  hϕ.1.continuous_deriv le_rfl

lemma T4_A1_deriv_neg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (y : ℝ) :
    deriv ϕ (-y) = - deriv ϕ y := by
  have h1 : HasDerivAt (fun x => ϕ (-x)) (deriv ϕ (-y) * (-1)) y :=
    ((T4_A1_diff hϕ) (-y)).hasDerivAt.comp y (hasDerivAt_neg y)
  have h2 : (fun x => ϕ (-x)) = ϕ := funext fun x => hϕ.2.2.2.2.1 x
  rw [h2] at h1
  have := h1.deriv
  linarith

lemma deriv_nonpos_of_nonneg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {y : ℝ} (hy : 0 ≤ y) :
    deriv ϕ y ≤ 0 := by
  have hanti : AntitoneOn ϕ (Ici y) :=
    hϕ.2.2.2.2.2.mono (Ici_subset_Ici.mpr hy)
  have h := hanti.derivWithin_nonpos (x := y)
  rwa [((T4_A1_diff hϕ) y).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici y)] at h

lemma mul_deriv_nonpos {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (y : ℝ) : y * deriv ϕ y ≤ 0 := by
  rcases le_total 0 y with hy | hy
  · exact mul_nonpos_of_nonneg_of_nonpos hy (deriv_nonpos_of_nonneg hϕ hy)
  · have h := deriv_nonpos_of_nonneg hϕ (neg_nonneg.mpr hy)
    rw [T4_A1_deriv_neg hϕ] at h
    nlinarith

lemma deriv_eq_zero_of_eq_zero {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {y : ℝ} (h : ϕ y = 0) :
    deriv ϕ y = 0 := by
  have hmin : IsLocalMin ϕ y :=
    Filter.Eventually.of_forall (fun x => by rw [h]; exact hϕ.2.1 x)
  exact hmin.deriv_eq_zero

lemma T4_A1_phi_abs {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (y : ℝ) : ϕ |y| = ϕ y := by
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, hϕ.2.2.2.2.1]

lemma phi_le_of_abs_le {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {x y : ℝ} (h : |x| ≤ |y|) :
    ϕ y ≤ ϕ x := by
  rw [← T4_A1_phi_abs hϕ x, ← T4_A1_phi_abs hϕ y]
  exact hϕ.2.2.2.2.2 (abs_nonneg x) (abs_nonneg y) h

lemma hasDerivAt_mul_phi {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (y : ℝ) :
    HasDerivAt (fun y => y * ϕ y) (ϕ y + y * deriv ϕ y) y := by
  have h := (hasDerivAt_id y).mul ((T4_A1_diff hϕ) y).hasDerivAt
  simp only [id, one_mul] at h
  exact h

lemma kfun_even {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (y : ℝ) :
    ϕ (-y) + (-y) * deriv ϕ (-y) = ϕ y + y * deriv ϕ y := by
  rw [hϕ.2.2.2.2.1, T4_A1_deriv_neg hϕ]; ring

lemma T4_A1_k_cont {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) :
    Continuous (fun y => ϕ y + y * deriv ϕ y) :=
  hϕ.1.continuous.add (continuous_id.mul (T4_A1_cont_deriv hϕ))

lemma T4_A1_g_cont {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) :
    Continuous (fun y => y * deriv ϕ y) :=
  continuous_id.mul (T4_A1_cont_deriv hϕ)

lemma T4_A1_int_phi_le {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ y in (0:ℝ)..R, ϕ y ≤ 1 := by
  rw [intervalIntegral.integral_of_le hR, ← hϕ.2.2.2.1]
  exact setIntegral_le_integral hϕ.2.2.1 (Filter.Eventually.of_forall hϕ.2.1)

lemma T4_A1_g_ioi {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) :
    IntegrableOn (fun y => y * deriv ϕ y) (Ioi 0) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := atTop) (b := id) 1 0 ?_
    tendsto_id ?_
  · intro i
    exact ((T4_A1_g_cont hϕ).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    have hk := T4_A1_k_cont hϕ
    have hftc : ∫ y in (0:ℝ)..R, (ϕ y + y * deriv ϕ y) = R * ϕ R - 0 * ϕ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_mul_phi hϕ y)
        (hk.intervalIntegrable _ _)
    have hsplit : ∫ y in (0:ℝ)..R, (ϕ y + y * deriv ϕ y) =
        (∫ y in (0:ℝ)..R, ϕ y) + ∫ y in (0:ℝ)..R, y * deriv ϕ y :=
      intervalIntegral.integral_add (hϕ.1.continuous.intervalIntegrable _ _)
        ((T4_A1_g_cont hϕ).intervalIntegrable _ _)
    have hnorm : ∫ y in (0:ℝ)..R, ‖id y * deriv ϕ (id y)‖ = - ∫ y in (0:ℝ)..R, y * deriv ϕ y := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [uIcc_of_le hR] at hy
      simp only [id, Real.norm_eq_abs]
      exact abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hy.1 (deriv_nonpos_of_nonneg hϕ hy.1))
    have h1 := T4_A1_int_phi_le hϕ hR
    have hRphi : 0 ≤ R * ϕ R := mul_nonneg hR (hϕ.2.1 R)
    simp only [id] at hnorm ⊢
    rw [hnorm]
    linarith

/-- `y ↦ y ϕ'(y)` is integrable (`∫ |y ϕ'(y)| = 1`). -/
lemma kfun_integrable {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) :
    Integrable (fun y => ϕ y + y * deriv ϕ y) := by
  refine hϕ.2.2.1.add ?_
  set g : ℝ → ℝ := fun y => y * deriv ϕ y with hg
  have hgp : Integrable ((Ioi (0:ℝ)).indicator g) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (T4_A1_g_ioi hϕ)
  have hgn : Integrable (fun y => (Ioi (0:ℝ)).indicator g ((-1) * y)) :=
    hgp.comp_mul_left' (by norm_num)
  have heq : g = fun y => (Ioi (0:ℝ)).indicator g y + (Ioi (0:ℝ)).indicator g ((-1) * y) := by
    funext y
    rcases lt_trichotomy y 0 with h | h | h
    · have h1 : y ∉ Ioi (0:ℝ) := by simp; linarith
      have h2 : (-1) * y ∈ Ioi (0:ℝ) := by simp; linarith
      rw [indicator_of_notMem h1, indicator_of_mem h2]
      simp only [hg, zero_add, neg_one_mul, T4_A1_deriv_neg hϕ]; ring
    · subst h; simp [hg]
    · have h1 : y ∈ Ioi (0:ℝ) := h
      have h2 : (-1) * y ∉ Ioi (0:ℝ) := by simp; linarith
      rw [indicator_of_mem h1, indicator_of_notMem h2, add_zero]
  rw [heq]
  exact hgp.add hgn

lemma kfun_comp_integrable {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x => ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) :=
  (kfun_integrable hϕ).comp_mul_left' hlam.ne'

lemma T4_A1_cutoff_mul (d : ℝ) (f : ℝ → ℝ) :
    (fun x => cutoff d x * f x) = (Icc (-d) d).indicator f := by
  funext x
  by_cases hx : |x| ≤ d
  · have hm : x ∈ Icc (-d) d := by rw [mem_Icc]; exact abs_le.mp hx
    simp [cutoff, hx, hm]
  · have hm : x ∉ Icc (-d) d := by rw [mem_Icc]; exact fun h => hx (abs_le.mpr h)
    simp [cutoff, hx, hm]

lemma T4_A1_int_cutoff (d : ℝ) (hd : 0 ≤ d) (f : ℝ → ℝ) :
    ∫ x, cutoff d x * f x = ∫ x in (-d)..d, f x := by
  rw [T4_A1_cutoff_mul, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith)]

/-- The marginal incentive of the cutoff `d` at precision `λ`: `∫_{|x| ≤ d} k(λx) dx = H(λd)/λ`. -/
lemma integral_cutoff_k {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {lam : ℝ} (hlam : 0 < lam) {d : ℝ}
    (hd : 0 ≤ d) :
    ∫ x, cutoff d x * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) = Hfun ϕ (lam * d) / lam := by
  rw [T4_A1_int_cutoff d hd]
  have h := intervalIntegral.integral_comp_mul_left (a := -d) (b := d)
    (fun y => ϕ y + y * deriv ϕ y) hlam.ne'
  rw [h]
  have hftc : ∫ y in (lam * -d)..(lam * d), (ϕ y + y * deriv ϕ y) =
      (lam * d) * ϕ (lam * d) - (lam * -d) * ϕ (lam * -d) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_mul_phi hϕ y)
      ((T4_A1_k_cont hϕ).intervalIntegrable _ _)
  rw [hftc, show lam * -d = -(lam * d) by ring, hϕ.2.2.2.2.1, smul_eq_mul, Hfun]
  field_simp
  ring

/-- The expected payment of the cutoff `d` at precision `λ` under truthful reporting. -/
lemma integral_cutoff_sigDens {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {lam : ℝ} (hlam : 0 < lam)
    {d : ℝ} (hd : 0 ≤ d) :
    ∫ x, cutoff d x * sigDens ϕ x 0 lam = Gfun ϕ (lam * d) := by
  obtain ⟨htr, hE⟩ := cutoff_truthful ϕ hϕ d lam hd hlam.le
  have hE' : E ϕ lam (cutoff d) = reportPayoff ϕ lam (cutoff d) 0 := by
    unfold E
    rw [if_pos hlam]
    exact IsGreatest.csSup_eq ⟨⟨0, rfl⟩, by rintro _ ⟨b, rfl⟩; exact htr b⟩
  have h0 : reportPayoff ϕ lam (cutoff d) 0 = ∫ x, cutoff d x * sigDens ϕ x 0 lam := by
    simp only [reportPayoff, sub_zero]
  rw [← h0, ← hE', hE, Gfun]

lemma Gfun_zero {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) : Gfun ϕ 0 = 0 := by
  have hi := hϕ.2.2.1
  have hr := integral_comp_neg_Ioi (0:ℝ) ϕ
  simp only [hϕ.2.2.2.2.1, neg_zero] at hr
  have hs := intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ)) hi.integrableOn hi.integrableOn
  rw [hϕ.2.2.2.1] at hs
  unfold Gfun cdf
  linarith

lemma Hfun_nonneg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ Hfun ϕ z := by
  unfold Hfun
  have := hϕ.2.1 z
  positivity

lemma Hfun_continuous {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) : Continuous (Hfun ϕ) := by
  unfold Hfun
  exact (continuous_const.mul continuous_id).mul hϕ.1.continuous

/-! ## Expected transfer: attainment of the optimal report -/

lemma T4_A1_sigDens_integrable {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x => sigDens ϕ x 0 lam) := by
  unfold sigDens
  simp only [sub_zero]
  exact ((hϕ.2.2.1).comp_mul_left' hlam.ne').const_mul lam

lemma T4_A1_sigDens_integral {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, sigDens ϕ x 0 lam = 1 := by
  unfold sigDens
  simp only [sub_zero]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => ϕ x) lam, hϕ.2.2.2.1, smul_eq_mul,
    mul_one, abs_of_pos (inv_pos.mpr hlam)]
  field_simp

lemma payoff_le_one {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {lam : ℝ} (hlam : 0 < lam) (b : ℝ) : reportPayoff ϕ lam t b ≤ 1 := by
  unfold reportPayoff
  rw [← T4_A1_sigDens_integral hϕ hlam]
  have hs : ∀ x, 0 ≤ sigDens ϕ x 0 lam := fun x => mul_nonneg hlam.le (hϕ.2.1 _)
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
    mul_nonneg (ht.2.1 _).1 (hs x)) (T4_A1_sigDens_integrable hϕ hlam)
    (Filter.Eventually.of_forall fun x => ?_)
  calc t (x - b) * sigDens ϕ x 0 lam ≤ 1 * sigDens ϕ x 0 lam :=
        mul_le_mul_of_nonneg_right (ht.2.1 _).2 (hs x)
    _ = sigDens ϕ x 0 lam := one_mul _

lemma payoff_le_E {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {lam : ℝ} (hlam : 0 < lam) (b : ℝ) : reportPayoff ϕ lam t b ≤ E ϕ lam t := by
  unfold E
  rw [if_pos hlam]
  exact le_csSup ⟨1, by rintro _ ⟨b', rfl⟩; exact payoff_le_one hϕ ht hlam b'⟩ ⟨b, rfl⟩

lemma E_attained {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {lam : ℝ} (hlam : 0 < lam) : ∃ b, E ϕ lam t = reportPayoff ϕ lam t b := by
  obtain ⟨a, ha⟩ := lemma_5 ϕ hϕ t ht 0 lam hlam
  refine ⟨a, ?_⟩
  unfold E
  rw [if_pos hlam]
  exact IsGreatest.csSup_eq ⟨⟨a, rfl⟩, by rintro _ ⟨b, rfl⟩; exact ha b⟩

end S6
end IncentInfoAcq


open MeasureTheory Set Filter Topology

namespace IncentInfoAcq
namespace S6

/-! Stubs (owned by fork A1). -/

/-! Own lemmas. -/

lemma T4_A2_hasDerivAt_g {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (x ν : ℝ) :
    HasDerivAt (fun ν => ν * ϕ (ν * x)) (ϕ (ν * x) + ν * x * deriv ϕ (ν * x)) ν := by
  have hd : Differentiable ℝ ϕ := hϕ.1.differentiable (by norm_num)
  have h1 : HasDerivAt (fun ν => ϕ (ν * x)) (deriv ϕ (ν * x) * x) ν := by
    exact (hd (ν * x)).hasDerivAt.comp ν (hasDerivAt_mul_const x)
  exact ((hasDerivAt_id' ν).mul h1).congr_deriv (by ring)

lemma T4_A2_sigDens (ϕ : ℝ → ℝ) (x μ : ℝ) : sigDens ϕ x 0 μ = μ * ϕ (μ * x) := by
  simp [sigDens]

lemma T4_A2_int {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {τ : ℝ → ℝ} (hτm : Measurable τ)
    (hτ : ∀ x, 0 ≤ τ x ∧ τ x ≤ 1) {μ : ℝ} (hμ : μ ≠ 0) :
    Integrable (fun x => τ x * sigDens ϕ x 0 μ) := by
  have h1 : Integrable (fun x => sigDens ϕ x 0 μ) := by
    simp only [T4_A2_sigDens]
    exact (hϕ.2.2.1.comp_mul_left' hμ).const_mul μ
  refine h1.bdd_mul (c := 1) hτm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hτ x]

lemma T4_A2_slope_eq (f : ℝ → ℝ) (a b : ℝ) : slope f a b = (f a - f b) / (a - b) := by
  rw [slope_def_field, ← neg_sub (f a), ← neg_sub a, neg_div_neg_eq]

/-- The one-sided first-order condition (reverse Fatou): if `λ` beats every lower precision for
`Ê(·; τ) - c`, then `c'(λ) ≤ ∫ τ(x) k(λx) dx`. -/
lemma foc_le {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {τ : ℝ → ℝ} (hτm : Measurable τ)
    (hτ : ∀ x, 0 ≤ τ x ∧ τ x ≤ 1) {lam : ℝ} (hlam : 0 < lam) {c : ℝ → ℝ} {c' : ℝ}
    (hc : HasDerivWithinAt c c' (Ici 0) lam)
    (hIC : ∀ μ, 0 < μ → μ < lam →
      c lam - c μ ≤ (∫ x, τ x * sigDens ϕ x 0 lam) - ∫ x, τ x * sigDens ϕ x 0 μ) :
    c' ≤ ∫ x, τ x * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) := by
  have hcont : Continuous ϕ := hϕ.1.continuous
  set K : ℝ → ℝ := fun x => ϕ (lam * x) + lam * x * deriv ϕ (lam * x) with hK
  set C : ℝ → ℝ := fun x => ϕ (lam / 2 * x) with hC
  have hCint : Integrable C := hϕ.2.2.1.comp_mul_left' (by positivity)
  have hCnn : ∀ x, 0 ≤ C x := fun x => hϕ.2.1 _
  have hCm : Measurable C := hcont.measurable.comp (measurable_const_mul _)
  -- the sequence μ_n ↑ λ
  set μs : ℕ → ℝ := fun n => lam - lam / (2 * ((n : ℝ) + 1)) with hμs
  have hpos1 : ∀ n : ℕ, 0 < 2 * ((n : ℝ) + 1) := fun n => by positivity
  have hμ_lt : ∀ n, μs n < lam := fun n => by
    have : 0 < lam / (2 * ((n : ℝ) + 1)) := div_pos hlam (hpos1 n)
    simp only [hμs]; linarith
  have hμ_ge : ∀ n, lam / 2 ≤ μs n := fun n => by
    have h1 : lam / (2 * ((n : ℝ) + 1)) ≤ lam / 2 := by
      apply div_le_div_of_nonneg_left hlam.le (by norm_num)
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    simp only [hμs]; linarith
  have hμ_pos : ∀ n, 0 < μs n := fun n => lt_of_lt_of_le (by linarith) (hμ_ge n)
  have hμ_tend : Tendsto μs atTop (𝓝 lam) := by
    have h : Tendsto (fun n : ℕ => lam / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      apply Tendsto.div_atTop tendsto_const_nhds
      apply Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := lam)).sub h
  have hμ_ne : Tendsto μs atTop (𝓝[≠] lam) :=
    tendsto_nhdsWithin_iff.2 ⟨hμ_tend, Eventually.of_forall fun n => ne_of_lt (hμ_lt n)⟩
  have hμ_within : Tendsto μs atTop (𝓝[Ici 0 \ {lam}] lam) :=
    tendsto_nhdsWithin_iff.2 ⟨hμ_tend, Eventually.of_forall fun n =>
      ⟨mem_Ici.2 (hμ_pos n).le, ne_of_lt (hμ_lt n)⟩⟩
  -- difference quotients
  set q : ℕ → ℝ → ℝ := fun n x => (lam * ϕ (lam * x) - μs n * ϕ (μs n * x)) / (lam - μs n)
    with hq
  have hsub_pos : ∀ n, 0 < lam - μs n := fun n => sub_pos.2 (hμ_lt n)
  have hτq_eq : ∀ n, (fun x => τ x * q n x) =
      fun x => (τ x * sigDens ϕ x 0 lam - τ x * sigDens ϕ x 0 (μs n)) / (lam - μs n) := by
    intro n; funext x; simp only [hq, T4_A2_sigDens]; ring
  have hint_lam := T4_A2_int hϕ hτm hτ hlam.ne'
  have hint_n : ∀ n, Integrable (fun x => τ x * sigDens ϕ x 0 (μs n)) :=
    fun n => T4_A2_int hϕ hτm hτ (hμ_pos n).ne'
  have hτq_int : ∀ n, Integrable (fun x => τ x * q n x) := by
    intro n; rw [hτq_eq n]; exact (hint_lam.sub (hint_n n)).div_const _
  have hτq_integral : ∀ n, ∫ x, τ x * q n x =
      ((∫ x, τ x * sigDens ϕ x 0 lam) - ∫ x, τ x * sigDens ϕ x 0 (μs n)) / (lam - μs n) := by
    intro n; rw [hτq_eq n, integral_div, integral_sub hint_lam (hint_n n)]
  -- slopes of c
  set s : ℕ → ℝ := fun n => (c lam - c (μs n)) / (lam - μs n) with hs
  have hs_le : ∀ n, s n ≤ ∫ x, τ x * q n x := by
    intro n; rw [hτq_integral n]
    exact div_le_div_of_nonneg_right (hIC _ (hμ_pos n) (hμ_lt n)) (hsub_pos n).le
  have hs_tend : Tendsto s atTop (𝓝 c') := by
    have h := (hasDerivWithinAt_iff_tendsto_slope.1 hc).comp hμ_within
    refine h.congr fun n => ?_
    simp only [Function.comp, T4_A2_slope_eq, hs]
  -- pointwise bound τ q_n ≤ C
  have hq_le : ∀ n x, q n x ≤ C x := by
    intro n x
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun ν => ν * ϕ (ν * x))
      (fun ν => ϕ (ν * x) + ν * x * deriv ϕ (ν * x)) (hμ_lt n)
      (fun ν _ => (T4_A2_hasDerivAt_g hϕ x ν).continuousAt.continuousWithinAt)
      (fun ν _ => T4_A2_hasDerivAt_g hϕ x ν)
    have hqx : q n x = ϕ (ξ * x) + ξ * x * deriv ϕ (ξ * x) := by
      rw [hξeq]
    rw [hqx]
    have h1 := mul_deriv_nonpos hϕ (ξ * x)
    have h2 : ϕ (ξ * x) ≤ C x := by
      apply phi_le_of_abs_le hϕ
      rw [abs_mul, abs_mul]
      have hξ0 : lam / 2 ≤ ξ := le_trans (hμ_ge n) hξ.1.le
      rw [abs_of_pos (by positivity : (0 : ℝ) < lam / 2), abs_of_pos (by linarith : (0 : ℝ) < ξ)]
      exact mul_le_mul_of_nonneg_right hξ0 (abs_nonneg x)
    linarith
  have hτq_le : ∀ n x, τ x * q n x ≤ C x := by
    intro n x
    rcases le_total 0 (q n x) with h | h
    · calc τ x * q n x ≤ 1 * q n x := mul_le_mul_of_nonneg_right (hτ x).2 h
        _ = q n x := one_mul _
        _ ≤ C x := hq_le n x
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hτ x).1 h) (hCnn x)
  -- pointwise convergence q_n → K
  have hq_lim : ∀ x, Tendsto (fun n => q n x) atTop (𝓝 (K x)) := by
    intro x
    have h := (hasDerivAt_iff_tendsto_slope.1 (T4_A2_hasDerivAt_g hϕ x lam)).comp hμ_ne
    refine h.congr fun n => ?_
    simp only [Function.comp, T4_A2_slope_eq, hq]
  -- c' ≤ ∫ C
  have hc'C : c' ≤ ∫ x, C x := by
    refine le_of_tendsto' hs_tend fun n => le_trans (hs_le n) ?_
    exact integral_mono (hτq_int n) hCint (hτq_le n)
  -- integrability of τ K
  have hτK_int : Integrable (fun x => τ x * K x) := by
    refine (kfun_comp_integrable hϕ hlam).bdd_mul (c := 1) hτm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hτ x]
  have hτK_le : ∀ x, τ x * K x ≤ C x := fun x =>
    le_of_tendsto' ((tendsto_const_nhds (x := τ x)).mul (hq_lim x)) fun n => hτq_le n x
  -- Fatou
  have hFm : ∀ n, Measurable (fun x => ENNReal.ofReal (C x - τ x * q n x)) := by
    intro n
    refine (hCm.sub (hτm.mul ?_)).ennreal_ofReal
    simp only [hq]
    exact ((measurable_const.mul (hcont.measurable.comp (measurable_const_mul _))).sub
      (measurable_const.mul (hcont.measurable.comp (measurable_const_mul _)))).div_const _
  have hfatou := lintegral_liminf_le (μ := volume) (u := atTop) hFm
  have hliminf : ∀ x, liminf (fun n => ENNReal.ofReal (C x - τ x * q n x)) atTop =
      ENNReal.ofReal (C x - τ x * K x) := by
    intro x
    exact (ENNReal.tendsto_ofReal (tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := τ x)).mul (hq_lim x)))).liminf_eq
  simp only [hliminf] at hfatou
  rw [← ofReal_integral_eq_lintegral_ofReal (μ := volume)
    (hCint.sub hτK_int : Integrable (fun x => C x - τ x * K x))
    (Eventually.of_forall fun x => sub_nonneg.2 (hτK_le x))] at hfatou
  have hbound : ∀ n, ∫⁻ x, ENNReal.ofReal (C x - τ x * q n x) ≤
      ENNReal.ofReal ((∫ x, C x) - s n) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (μ := volume)
      (hCint.sub (hτq_int n) : Integrable (fun x => C x - τ x * q n x))
      (Eventually.of_forall fun x => sub_nonneg.2 (hτq_le n x))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_sub hCint (hτq_int n)]
    linarith [hs_le n]
  have hlim2 : liminf (fun n => ∫⁻ x, ENNReal.ofReal (C x - τ x * q n x)) atTop ≤
      ENNReal.ofReal ((∫ x, C x) - c') := by
    calc liminf (fun n => ∫⁻ x, ENNReal.ofReal (C x - τ x * q n x)) atTop
        ≤ liminf (fun n => ENNReal.ofReal ((∫ x, C x) - s n)) atTop :=
          liminf_le_liminf (Eventually.of_forall hbound)
      _ = ENNReal.ofReal ((∫ x, C x) - c') :=
          (ENNReal.tendsto_ofReal (tendsto_const_nhds.sub hs_tend)).liminf_eq
  have hfin := le_trans hfatou hlim2
  rw [ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hc'C), integral_sub hCint hτK_int] at hfin
  linarith

end S6
end IncentInfoAcq


open MeasureTheory Set Filter Topology

namespace IncentInfoAcq
namespace S6

/-! stubs (owned by fork A1) -/
/-! helpers -/

lemma T4_B_phi_abs {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (y : ℝ) : ϕ |y| = ϕ y := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, hϕ.2.2.2.2.1]

lemma T4_B_k_abs {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (y : ℝ) :
    ϕ |y| + |y| * deriv ϕ |y| = ϕ y + y * deriv ϕ y := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, kfun_even hϕ]

lemma T4_B_k_eq {ϕ : ℝ → ℝ} {y : ℝ} (h : 0 < ϕ y) :
    ϕ y + y * deriv ϕ y = ϕ y * (1 - etaReal ϕ y) := by
  unfold etaReal; field_simp; ring

lemma T4_B_eta_of_pos {ϕ : ℝ → ℝ} {y : ℝ} (h : 0 < ϕ y) : eta ϕ y = ((etaReal ϕ y : ℝ) : EReal) := by
  simp [eta, h.ne']

lemma T4_B_pos_of_eta_lt_one {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {y : ℝ} (h : eta ϕ y < 1) :
    0 < ϕ y ∧ etaReal ϕ y < 1 := by
  have hne : ϕ y ≠ 0 := by
    intro h0; simp [eta, h0] at h
  have hpos : 0 < ϕ y := lt_of_le_of_ne (hϕ.2.1 y) (Ne.symm hne)
  refine ⟨hpos, ?_⟩
  rw [T4_B_eta_of_pos hpos] at h
  exact_mod_cast h

lemma T4_B_etaReal_nonneg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {y : ℝ} (hy : 0 ≤ y)
    (h : 0 < ϕ y) : 0 ≤ etaReal ϕ y := by
  unfold etaReal
  apply div_nonneg _ h.le
  have := deriv_nonpos_of_nonneg hϕ hy
  nlinarith

lemma T4_B_k_cont {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) :
    Continuous (fun y => ϕ y + y * deriv ϕ y) := by
  have h1 := hϕ.1.continuous
  have h2 := hϕ.1.continuous_deriv le_rfl
  fun_prop

lemma T4_B_cutoff_meas (d : ℝ) : Measurable (cutoff d) := by
  unfold cutoff
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const measurable_const

lemma T4_B_cutoff_bdd (d x : ℝ) : 0 ≤ cutoff d x ∧ cutoff d x ≤ 1 := by
  unfold cutoff; split_ifs <;> norm_num

lemma T4_B_sig_integrable {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x => sigDens ϕ x 0 lam) := by
  have := (hϕ.2.2.1.comp_mul_left' hlam.ne').const_mul lam
  simpa [sigDens] using this

lemma T4_B_bdd_mul {f g : ℝ → ℝ} (hg : Integrable g) (hf : Measurable f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable (fun x => f x * g x) := by
  refine hg.bdd_mul (c := 1) hf.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hb x]

/-! ## owned lemmas -/

lemma exists_z0 {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (hIEB : IncreasingElasticityBelow ϕ) :
    ∃ z0 : ℝ, 0 < z0 ∧ (∀ y, |y| < z0 → 0 < ϕ y + y * deriv ϕ y) ∧
      (∀ y, z0 < |y| → ϕ y + y * deriv ϕ y ≤ 0) ∧
      (∀ z, 0 < z → z < z0 → 0 < 1 - etaReal ϕ z ∧
        (∀ y, |y| ≤ z → (1 - etaReal ϕ z) * ϕ y ≤ ϕ y + y * deriv ϕ y) ∧
        (∀ y, z < |y| → ϕ y + y * deriv ϕ y ≤ (1 - etaReal ϕ z) * ϕ y)) := by
  obtain ⟨⟨δ, hδ, hδη⟩, ⟨x1, hx1, hx1η⟩, -⟩ := etaInv_finite ϕ hϕ
  set S := {z : ℝ | 0 < z ∧ 1 ≤ eta ϕ z} with hS
  have hSne : S.Nonempty := ⟨x1, hx1, hx1η.le⟩
  have hSbdd : BddBelow S := ⟨0, fun z hz => hz.1.le⟩
  set z0 := sInf S with hz0def
  have hδz0 : δ ≤ z0 := by
    apply le_csInf hSne
    intro z hz
    by_contra hlt; push Not at hlt
    have := hδη z ⟨hz.1, hlt⟩
    exact absurd hz.2 (not_le.2 this)
  have hz0 : 0 < z0 := lt_of_lt_of_le hδ hδz0
  -- below z0, η < 1
  have hF1 : ∀ y, 0 < y → y < z0 → eta ϕ y < 1 := by
    intro y hy hyz
    by_contra h; push Not at h
    exact absurd (csInf_le hSbdd ⟨hy, h⟩) (not_le.2 hyz)
  -- above z0, η ≥ 1
  have hF2 : ∀ y, z0 < y → 1 ≤ eta ϕ y := by
    intro y hy
    obtain ⟨z', hz'S, hz'y⟩ := exists_lt_of_csInf_lt hSne hy
    have hm := hIEB (show z' ∈ Ioi (0:ℝ) from hz'S.1) (show y ∈ Ioi (0:ℝ) by
      exact lt_trans hz'S.1 hz'y) hz'y.le
    simp only at hm
    rw [min_eq_right hz'S.2] at hm
    exact le_trans hm (min_le_left _ _)
  have hϕ0 : 0 < ϕ 0 := by
    have h := (T4_B_pos_of_eta_lt_one hϕ (hF1 (z0/2) (by linarith) (by linarith))).1
    have := hϕ.2.2.2.2.2 (mem_Ici.2 (le_refl (0:ℝ)))
      (show z0/2 ∈ Ici (0:ℝ) from by simp; linarith) (by linarith)
    linarith
  refine ⟨z0, hz0, ?_, ?_, ?_⟩
  · intro y hy
    rw [← T4_B_k_abs hϕ]
    rcases (abs_nonneg y).eq_or_lt with h0 | hpos
    · rw [← h0]; simpa using hϕ0
    · obtain ⟨hp, hlt⟩ := T4_B_pos_of_eta_lt_one hϕ (hF1 _ hpos hy)
      rw [T4_B_k_eq hp]; exact mul_pos hp (by linarith)
  · intro y hy
    rw [← T4_B_k_abs hϕ]
    have h1 := hF2 _ hy
    rcases (hϕ.2.1 |y|).eq_or_lt with h0 | hp
    · rw [deriv_eq_zero_of_eq_zero hϕ h0.symm, ← h0]; simp
    · rw [T4_B_eta_of_pos hp] at h1
      have : (1:ℝ) ≤ etaReal ϕ |y| := by exact_mod_cast h1
      rw [T4_B_k_eq hp]; exact mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)
  · intro z hz hzz0
    obtain ⟨hpz, hez⟩ := T4_B_pos_of_eta_lt_one hϕ (hF1 z hz hzz0)
    have hηz : eta ϕ z = ((etaReal ϕ z : ℝ) : EReal) := T4_B_eta_of_pos hpz
    have hez0 := T4_B_etaReal_nonneg hϕ hz.le hpz
    refine ⟨by linarith, ?_, ?_⟩
    · intro y hy
      rw [← T4_B_k_abs hϕ, ← T4_B_phi_abs hϕ y]
      rcases (abs_nonneg y).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
        nlinarith [hϕ.2.1 0]
      · have hm := hIEB (show |y| ∈ Ioi (0:ℝ) from hpos) (show z ∈ Ioi (0:ℝ) from hz) hy
        simp only at hm
        have hz1 : eta ϕ z < 1 := hF1 z hz hzz0
        rw [min_eq_left hz1.le] at hm
        have hy1 : eta ϕ |y| < 1 := by
          by_contra h; push Not at h
          rw [min_eq_right h] at hm
          exact absurd hz1 (not_lt.2 hm)
        obtain ⟨hpy, -⟩ := T4_B_pos_of_eta_lt_one hϕ hy1
        rw [min_eq_left hy1.le, T4_B_eta_of_pos hpy, hηz] at hm
        have : etaReal ϕ |y| ≤ etaReal ϕ z := by exact_mod_cast hm
        rw [T4_B_k_eq hpy]
        nlinarith
    · intro y hy
      rw [← T4_B_k_abs hϕ, ← T4_B_phi_abs hϕ y]
      have hypos : 0 < |y| := lt_trans hz hy
      have hm := hIEB (show z ∈ Ioi (0:ℝ) from hz) (show |y| ∈ Ioi (0:ℝ) from hypos) hy.le
      simp only at hm
      have hz1 : eta ϕ z < 1 := hF1 z hz hzz0
      rw [min_eq_left hz1.le] at hm
      rcases (hϕ.2.1 |y|).eq_or_lt with h0 | hp
      · rw [deriv_eq_zero_of_eq_zero hϕ h0.symm, ← h0]; simp
      · rw [T4_B_eta_of_pos hp, hηz] at hm
        have : etaReal ϕ z ≤ etaReal ϕ |y| := by
          rcases le_total ((etaReal ϕ |y| : ℝ) : EReal) 1 with h | h
          · rw [min_eq_left h] at hm; exact_mod_cast hm
          · have h' : (1:ℝ) ≤ etaReal ϕ |y| := by exact_mod_cast h
            linarith
        rw [T4_B_k_eq hp]
        nlinarith

lemma T4_B_Hfun_eq {ϕ : ℝ → ℝ} : Hfun ϕ = fun y => 2 * (y * ϕ y) := by
  funext y; simp [Hfun]; ring

lemma T4_B_hasDerivAt_H {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (y : ℝ) :
    HasDerivAt (Hfun ϕ) (2 * (ϕ y + y * deriv ϕ y)) y := by
  rw [T4_B_Hfun_eq]; exact (hasDerivAt_mul_phi hϕ y).const_mul 2

lemma Hfun_strictMonoOn {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {z0 : ℝ} (hz0 : 0 < z0)
    (hk1 : ∀ y, |y| < z0 → 0 < ϕ y + y * deriv ϕ y) : StrictMonoOn (Hfun ϕ) (Icc 0 z0) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 z0) (Hfun_continuous hϕ).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(T4_B_hasDerivAt_H hϕ x).deriv]
  have := hk1 x (by rw [abs_of_pos hx.1]; exact hx.2)
  linarith

lemma Hfun_le_z0 {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {z0 : ℝ} (hz0 : 0 < z0)
    (hk1 : ∀ y, |y| < z0 → 0 < ϕ y + y * deriv ϕ y)
    (hk2 : ∀ y, z0 < |y| → ϕ y + y * deriv ϕ y ≤ 0) {z : ℝ} (hz : 0 ≤ z) :
    Hfun ϕ z ≤ Hfun ϕ z0 := by
  rcases le_total z z0 with h | h
  · exact (Hfun_strictMonoOn hϕ hz0 hk1).monotoneOn ⟨hz, h⟩ ⟨hz0.le, le_rfl⟩ h
  · have hanti : AntitoneOn (Hfun ϕ) (Ici z0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici z0) (Hfun_continuous hϕ).continuousOn
      · intro x _; exact (T4_B_hasDerivAt_H hϕ x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(T4_B_hasDerivAt_H hϕ x).deriv]
        have := hk2 x (by rw [abs_of_pos (lt_trans hz0 hx)]; exact hx)
        linarith
    exact hanti (le_refl z0 : z0 ∈ Ici z0) (h : z ∈ Ici z0) h

lemma least_root {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {z0 : ℝ} (hz0 : 0 < z0)
    (hk1 : ∀ y, |y| < z0 → 0 < ϕ y + y * deriv ϕ y) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : K ≤ Hfun ϕ z0) :
    ∃ z, IsLeast {z | 0 ≤ z ∧ Hfun ϕ z = K} z ∧ z ≤ z0 ∧ (K < Hfun ϕ z0 → z < z0) := by
  set T := {z | 0 ≤ z ∧ Hfun ϕ z = K}
  have hH0 : Hfun ϕ 0 = 0 := by simp [Hfun]
  obtain ⟨w, hw, hwK⟩ := intermediate_value_Icc hz0.le (Hfun_continuous hϕ).continuousOn
    (show K ∈ Icc (Hfun ϕ 0) (Hfun ϕ z0) from ⟨by rw [hH0]; exact hK0, hK⟩)
  have hTne : T.Nonempty := ⟨w, hw.1, hwK⟩
  have hTbdd : BddBelow T := ⟨0, fun z hz => hz.1⟩
  have hTcl : IsClosed T :=
    isClosed_Ici.inter (isClosed_eq (Hfun_continuous hϕ) continuous_const)
  have hmem := hTcl.csInf_mem hTne hTbdd
  have hle : sInf T ≤ z0 := le_trans (csInf_le hTbdd ⟨hw.1, hwK⟩) hw.2
  refine ⟨sInf T, ⟨hmem, fun z hz => csInf_le hTbdd hz⟩, hle, fun hlt => ?_⟩
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso; have := hmem.2; rw [h] at this; linarith

lemma T4_B_k_nonneg_closed {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {z0 : ℝ} (hz0 : 0 < z0)
    (hk1 : ∀ y, |y| < z0 → 0 < ϕ y + y * deriv ϕ y) {y : ℝ} (hy : |y| ≤ z0) :
    0 ≤ ϕ y + y * deriv ϕ y := by
  have hcl : IsClosed {y : ℝ | 0 ≤ ϕ y + y * deriv ϕ y} :=
    isClosed_le continuous_const (T4_B_k_cont hϕ)
  have hsub : Ioo (-z0) z0 ⊆ {y : ℝ | 0 ≤ ϕ y + y * deriv ϕ y} := by
    intro x hx; exact (hk1 x (abs_lt.2 hx)).le
  have := closure_minimal hsub hcl
  rw [closure_Ioo (by linarith)] at this
  exact this (abs_le.1 hy)

/-- pointwise domination used for `marginal_le` and the boundary case. -/
lemma T4_B_pointwise {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {z0 : ℝ} (hz0 : 0 < z0)
    (hk1 : ∀ y, |y| < z0 → 0 < ϕ y + y * deriv ϕ y)
    (hk2 : ∀ y, z0 < |y| → ϕ y + y * deriv ϕ y ≤ 0) {τ : ℝ → ℝ}
    (hτ : ∀ x, 0 ≤ τ x ∧ τ x ≤ 1) {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    τ x * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) ≤
      cutoff (z0 / lam) x * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) := by
  unfold cutoff
  have habs : |lam * x| = lam * |x| := by rw [abs_mul, abs_of_pos hlam]
  split_ifs with h
  · have : |lam * x| ≤ z0 := by
      rw [habs]; rw [le_div_iff₀ hlam] at h; linarith
    have hk := T4_B_k_nonneg_closed hϕ hz0 hk1 this
    rw [one_mul]; exact mul_le_of_le_one_left hk (hτ x).2
  · have : z0 < |lam * x| := by
      rw [habs]; push Not at h; rw [div_lt_iff₀ hlam] at h; linarith
    have hk := hk2 _ this
    rw [zero_mul]; exact mul_nonpos_of_nonneg_of_nonpos (hτ x).1 hk

lemma marginal_le {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {z0 : ℝ} (hz0 : 0 < z0)
    (hk1 : ∀ y, |y| < z0 → 0 < ϕ y + y * deriv ϕ y)
    (hk2 : ∀ y, z0 < |y| → ϕ y + y * deriv ϕ y ≤ 0) {τ : ℝ → ℝ} (hτm : Measurable τ)
    (hτ : ∀ x, 0 ≤ τ x ∧ τ x ≤ 1) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, τ x * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) ≤ Hfun ϕ z0 / lam := by
  have hki := kfun_comp_integrable hϕ hlam
  have h := integral_mono (T4_B_bdd_mul hki hτm hτ)
    (T4_B_bdd_mul hki (T4_B_cutoff_meas _) (T4_B_cutoff_bdd _))
    (T4_B_pointwise hϕ hz0 hk1 hk2 hτ hlam)
  rw [integral_cutoff_k hϕ hlam (div_nonneg hz0.le hlam.le), mul_div_cancel₀ _ hlam.ne'] at h
  exact h

lemma cost_lower_bound {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {z0 : ℝ} (hz0 : 0 < z0)
    (hk1 : ∀ y, |y| < z0 → 0 < ϕ y + y * deriv ϕ y)
    (hk2 : ∀ y, z0 < |y| → ϕ y + y * deriv ϕ y ≤ 0)
    (hk3 : ∀ z, 0 < z → z < z0 → 0 < 1 - etaReal ϕ z ∧
        (∀ y, |y| ≤ z → (1 - etaReal ϕ z) * ϕ y ≤ ϕ y + y * deriv ϕ y) ∧
        (∀ y, z < |y| → ϕ y + y * deriv ϕ y ≤ (1 - etaReal ϕ z) * ϕ y))
    {z : ℝ} (hz : 0 ≤ z) (hzz0 : z ≤ z0) {τ : ℝ → ℝ} (hτm : Measurable τ)
    (hτ : ∀ x, 0 ≤ τ x ∧ τ x ≤ 1) {lam : ℝ} (hlam : 0 < lam)
    (hmarg : Hfun ϕ z / lam ≤ ∫ x, τ x * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))) :
    Gfun ϕ z ≤ ∫ x, τ x * sigDens ϕ x 0 lam := by
  have hki := kfun_comp_integrable hϕ hlam
  have hwi := T4_B_sig_integrable hϕ hlam
  have hw0 : ∀ x, 0 ≤ sigDens ϕ x 0 lam := fun x => by
    unfold sigDens; exact mul_nonneg hlam.le (hϕ.2.1 _)
  have habs : ∀ x, |lam * x| = lam * |x| := fun x => by rw [abs_mul, abs_of_pos hlam]
  rcases hz.eq_or_lt with h0 | hzpos
  · rw [← h0, Gfun_zero hϕ]
    exact integral_nonneg fun x => mul_nonneg (hτ x).1 (hw0 x)
  set d := z / lam with hd
  have hdnn : 0 ≤ d := div_nonneg hz hlam.le
  have hld : lam * d = z := by rw [hd, mul_div_cancel₀ _ hlam.ne']
  have i1 := T4_B_bdd_mul hki hτm hτ
  have i2 := T4_B_bdd_mul hki (T4_B_cutoff_meas d) (T4_B_cutoff_bdd d)
  have i3 := T4_B_bdd_mul hwi hτm hτ
  have i4 := T4_B_bdd_mul hwi (T4_B_cutoff_meas d) (T4_B_cutoff_bdd d)
  have hcm := integral_cutoff_k hϕ hlam hdnn
  have hcw := integral_cutoff_sigDens hϕ hlam hdnn
  rw [hld] at hcm hcw
  rcases hzz0.lt_or_eq with hlt | heq
  · obtain ⟨hρ, hin, hout⟩ := hk3 z hzpos hlt
    set ρ := 1 - etaReal ϕ z
    set ρ' := ρ / lam
    have hρ' : 0 < ρ' := div_pos hρ hlam
    have hpt : ∀ x, ((ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) - ρ' * sigDens ϕ x 0 lam) *
        (τ x - cutoff d x) ≤ 0 := by
      intro x
      have hw : ρ' * sigDens ϕ x 0 lam = ρ * ϕ (lam * x) := by
        simp only [ρ', sigDens, sub_zero]; field_simp
      rw [hw]
      unfold cutoff
      split_ifs with h
      · have : |lam * x| ≤ z := by rw [habs]; rw [hd, le_div_iff₀ hlam] at h; linarith
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hin _ this]) (by linarith [(hτ x).2])
      · have : z < |lam * x| := by
          rw [habs]; push Not at h; rw [hd, div_lt_iff₀ hlam] at h; linarith
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hout _ this]) (by linarith [(hτ x).1])
    have hint := integral_nonpos (μ := volume) hpt
    have hexp : (fun x => ((ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) - ρ' * sigDens ϕ x 0 lam) *
        (τ x - cutoff d x)) = fun x =>
        (τ x * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) -
          cutoff d x * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))) -
        (ρ' * (τ x * sigDens ϕ x 0 lam) - ρ' * (cutoff d x * sigDens ϕ x 0 lam)) := by
      funext x; ring
    rw [hexp, integral_sub, integral_sub i1 i2, integral_sub (i3.const_mul ρ') (i4.const_mul ρ'),
      integral_const_mul, integral_const_mul, hcm, hcw] at hint
    rotate_left
    · exact i1.sub i2
    · exact (i3.const_mul ρ').sub (i4.const_mul ρ')
    nlinarith
  · -- boundary case z = z0
    subst heq
    have hd' : d = z / lam := rfl
    have hpt := T4_B_pointwise hϕ hz0 hk1 hk2 hτ hlam
    have hnn : ∀ x, 0 ≤ (cutoff d x - τ x) * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) := by
      intro x; have := hpt x; rw [hd']; nlinarith
    have hint0 : ∫ x, (cutoff d x - τ x) * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) = 0 := by
      have heq2 : (fun x => (cutoff d x - τ x) * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))) =
          fun x => cutoff d x * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) -
            τ x * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) := by funext x; ring
      have h1 : ∫ x, (cutoff d x - τ x) * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) ≤ 0 := by
        rw [heq2, integral_sub i2 i1, hcm]; linarith
      exact le_antisymm h1 (integral_nonneg hnn)
    have hae := (integral_eq_zero_iff_of_nonneg hnn (by
      have heq2 : (fun x => (cutoff d x - τ x) * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))) =
          fun x => cutoff d x * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) -
            τ x * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) := by funext x; ring
      rw [heq2]; exact i2.sub i1)).1 hint0
    have hcwle : ∫ x, cutoff d x * sigDens ϕ x 0 lam ≤ ∫ x, τ x * sigDens ϕ x 0 lam := by
      apply integral_mono_ae i4 i3
      filter_upwards [hae, Measure.ae_ne volume d, Measure.ae_ne volume (-d)] with x hx hxd hxnd
      simp only [Pi.zero_apply] at hx
      unfold cutoff
      split_ifs with h
      · have hlt : |x| < d := by
          rcases h.lt_or_eq with h' | h'
          · exact h'
          · exfalso
            rcases abs_eq hdnn |>.1 h' with h'' | h''
            · exact hxd h''
            · exact hxnd h''
        have : |lam * x| < z := by rw [habs]; rw [hd, lt_div_iff₀ hlam] at hlt; linarith
        have hk := hk1 _ this
        unfold cutoff at hx
        rw [if_pos h] at hx
        have : 1 - τ x = 0 := by
          rcases mul_eq_zero.1 hx with h1 | h1
          · exact h1
          · linarith
        have : τ x = 1 := by linarith
        rw [this]
      · rw [zero_mul]; exact mul_nonneg (hτ x).1 (hw0 x)
    rw [hcw] at hcwle
    exact hcwle

end S6
end IncentInfoAcq


open MeasureTheory Set Filter Topology

namespace IncentInfoAcq
namespace S6

/-! ## Basic facts about the signal density -/

/-! ## Expected transfer: attainment of the optimal report -/

/-! ## Structure of the elasticity under increasing elasticity below 1 -/

/-! ## The marginal-incentive bound and the cost lower bound -/

/-! ## Feasibility of the candidate cutoff -/

lemma T4_C_cdf_hasDerivAt {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (x : ℝ) :
    HasDerivAt (cdf ϕ) (ϕ x) x := by
  have hc := hϕ.1.continuous
  have hi := hϕ.2.2.1
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (cdf ϕ 0)
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  exact (sub_add_cancel _ _).symm

lemma T4_C_cutoff_admissible (d : ℝ) : IsAdmissible (cutoff d) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const measurable_const
  · intro x
    unfold cutoff
    split_ifs <;> norm_num
  · apply HasCompactSupport.is_zero_at_infty
    refine HasCompactSupport.intro (K := Icc (-|d|) |d|) isCompact_Icc ?_
    intro x hx
    unfold cutoff
    rw [if_neg]
    intro h
    apply hx
    rw [mem_Icc, ← abs_le]
    exact h.trans (le_abs_self d)

lemma T4_C_hasDerivAt_G {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (d μ : ℝ) :
    HasDerivAt (fun μ => 2 * cdf ϕ (μ * d) - 1) (2 * (d * ϕ (μ * d))) μ := by
  have h := (T4_C_cdf_hasDerivAt hϕ (μ * d)).comp μ ((hasDerivAt_id μ).mul_const d)
  have h2 := (h.const_mul 2).sub_const 1
  have e : (2 * (d * ϕ (μ * d))) = 2 * (ϕ (μ * d) * (1 * d)) := by ring
  rw [e]; exact h2

lemma cutoff_feasible {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {c : ℝ → ℝ} (hc : CostClassC c)
    {lam : ℝ} (hlam : 0 < lam) {d : ℝ} (hd : 0 ≤ d)
    (hH : Hfun ϕ (lam * d) = lam * derivWithin c (Ici 0) lam) :
    FeasibleFor5 ϕ c lam (cutoff d) := by
  obtain ⟨hC1, hc0, hmono, hconv⟩ := hc
  have hEq : ∀ μ, 0 ≤ μ → E ϕ μ (cutoff d) = 2 * cdf ϕ (μ * d) - 1 := by
    intro μ hμ
    have := (cutoff_truthful ϕ hϕ d μ hd hμ).2
    rw [this, mul_comm μ d]
  set c' := derivWithin c (Ici 0) lam with hc'
  have hcd : HasDerivWithinAt c c' (Ici 0) lam :=
    ((hC1.differentiableOn one_ne_zero) lam (mem_Ici.2 hlam.le)).hasDerivWithinAt
  have hslope : 2 * (d * ϕ (lam * d)) = c' := by
    unfold Hfun at hH
    have : lam * (2 * (d * ϕ (lam * d))) = lam * c' := by rw [← hH]; ring
    exact mul_left_cancel₀ hlam.ne' this
  -- the cutoff part
  let g : ℝ → ℝ := fun μ => 2 * cdf ϕ (μ * d) - 1
  have hgd : ∀ μ, HasDerivAt g (2 * (d * ϕ (μ * d))) μ := fun μ => T4_C_hasDerivAt_G hϕ d μ
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun μ => (hgd μ).continuousAt
  have hanti : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ϕ (ν' * d) ≤ ϕ (ν * d) := by
    intro ν ν' hν hνν'
    exact hϕ.2.2.2.2.2 (mem_Ici.2 (mul_nonneg hν hd)) (mem_Ici.2 (mul_nonneg (hν.trans hνν') hd))
      (mul_le_mul_of_nonneg_right hνν' hd)
  have key : ∀ μ, 0 ≤ μ → g μ - c μ ≤ g lam - c lam := by
    intro μ hμ
    rcases lt_trichotomy μ lam with h | h | h
    · -- μ < lam
      obtain ⟨ν, hν, hνeq⟩ := exists_hasDerivAt_eq_slope g (fun μ => 2 * (d * ϕ (μ * d))) h
        hgc.continuousOn (fun x _ => hgd x)
      have hge : 2 * (d * ϕ (lam * d)) ≤ 2 * (d * ϕ (ν * d)) := by
        have := hanti ν lam (hμ.trans hν.1.le) hν.2.le
        nlinarith
      have hg : (2 * (d * ϕ (lam * d))) * (lam - μ) ≤ g lam - g μ := by
        have hpos : 0 < lam - μ := sub_pos.2 h
        rw [hνeq] at hge
        rw [le_div_iff₀ hpos] at hge
        linarith
      have hcs := hconv.slope_le_of_hasDerivWithinAt (mem_Ici.2 hμ) (mem_Ici.2 hlam.le) h hcd
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at hcs
      rw [hslope] at hg
      linarith
    · rw [h]
    · -- lam < μ
      obtain ⟨ν, hν, hνeq⟩ := exists_hasDerivAt_eq_slope g (fun μ => 2 * (d * ϕ (μ * d))) h
        hgc.continuousOn (fun x _ => hgd x)
      have hle : 2 * (d * ϕ (ν * d)) ≤ 2 * (d * ϕ (lam * d)) := by
        have := hanti lam ν hlam.le hν.1.le
        nlinarith
      have hg : g μ - g lam ≤ (2 * (d * ϕ (lam * d))) * (μ - lam) := by
        have hpos : 0 < μ - lam := sub_pos.2 h
        rw [hνeq, div_le_iff₀ hpos] at hle
        linarith
      have hcs := hconv.le_slope_of_hasDerivWithinAt (mem_Ici.2 hlam.le) (mem_Ici.2 hμ) h hcd
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at hcs
      rw [hslope] at hg
      linarith
  refine ⟨T4_C_cutoff_admissible d, ⟨hlam.le, ?_⟩, ?_⟩
  · intro μ hμ
    beta_reduce
    rw [hEq μ hμ, hEq lam hlam.le]
    exact key μ hμ
  · rw [hEq lam hlam.le]
    have h0 := key 0 le_rfl
    have hg0 : g 0 = 0 := by
      have := Gfun_zero hϕ
      simp only [g, zero_mul]
      unfold Gfun at this
      exact this
    rw [hg0, hc0] at h0
    simp only [g] at h0
    linarith

end S6
end IncentInfoAcq

open MeasureTheory Set Filter Topology

namespace IncentInfoAcq
namespace S6

lemma S6_density_integrable {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {l : ℝ} (hl : 0 < l)
    (s : ℝ) : Integrable (fun x => sigDens ϕ x s l) :=
  ((hϕ.2.2.1.comp_mul_left' hl.ne').comp_sub_right s).const_mul l

lemma S6_payoff_continuous {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ → ℝ}
    (ht : IsGeneralTransfer t) {l : ℝ} (hl : 0 < l) :
    Continuous (fun p : ℝ × ℝ => generalPayoff ϕ t l p.1 p.2) := by
  let G := fun (p : ℝ × ℝ) (y : ℝ) => t (y+p.2) p.2 * sigDens ϕ (y+p.2) p.1 l
  have heq : (fun p : ℝ × ℝ => generalPayoff ϕ t l p.1 p.2) = fun p => ∫ y, G p y := by
    funext p
    exact (integral_add_right_eq_self (fun x => t x p.2 * sigDens ϕ x p.1 l) p.2).symm
  rw [heq]
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hc := hϕ.1.continuous
  have hn := hϕ.2.1
  let K := |p.2-p.1| + 1
  let B := fun y : ℝ => (Icc (-2*K) (2*K)).indicator (fun _ => l * ϕ 0) y + l * ϕ (l/2*y)
  have hB : Integrable B := by
    have h : IntegrableOn (fun _ : ℝ => l * ϕ 0) (Icc (-2*K) (2*K)) := integrableOn_const (by simp)
    exact (h.integrable_indicator measurableSet_Icc).add
      ((hϕ.2.2.1.comp_mul_left' (show l/2 ≠ 0 by positivity)).const_mul l)
  have hrad {x y : ℝ} (h : |x| ≤ |y|) : ϕ y ≤ ϕ x := by
    have habs (z : ℝ) : ϕ |z| = ϕ z := by
      rcases le_total 0 z with hz|hz
      · rw [abs_of_nonneg hz]
      · rw [abs_of_nonpos hz, hϕ.2.2.2.2.1]
    simpa only [habs] using hϕ.2.2.2.2.2 (abs_nonneg x) (abs_nonneg y) h
  refine tendsto_integral_filter_of_dominated_convergence (F := G) (f := G p) B ?_ ?_ hB ?_
  · exact Eventually.of_forall fun q => ((ht.1.comp (show Measurable (fun y => (y+q.2,q.2)) by fun_prop)).mul
      (show Measurable (fun y => sigDens ϕ (y+q.2) q.1 l) by unfold sigDens; fun_prop)).aestronglyMeasurable
  · have hk : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.2-q.1| < K :=
      ((continuous_snd.sub continuous_fst).abs.continuousAt).eventually (gt_mem_nhds (show |p.2-p.1| < K by unfold K; linarith))
    filter_upwards [hk] with q hq
    refine Eventually.of_forall fun y => ?_
    obtain ⟨ht0,ht1⟩ := ht.2.1 (y+q.2) q.2
    have hsg : 0 ≤ sigDens ϕ (y+q.2) q.1 l := mul_nonneg hl.le (hn _)
    unfold G B
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 hsg)]
    refine (mul_le_of_le_one_left hsg ht1).trans ?_
    unfold sigDens
    by_cases hy : y ∈ Icc (-2*K) (2*K)
    · rw [indicator_of_mem hy]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hrad (by rw [abs_zero]; exact abs_nonneg _)) hl.le)
        (mul_nonneg hl.le (hn _))
    rw [indicator_of_notMem hy, zero_add]
    apply mul_le_mul_of_nonneg_left _ hl.le
    apply hrad
    rw [abs_mul, abs_mul, abs_of_pos hl, abs_of_pos (half_pos hl), div_mul_eq_mul_div, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hl.le
    have hle : 2*K < |y| := by
      by_contra! h
      exact hy ⟨by linarith [(abs_le.mp h).1], (abs_le.mp h).2⟩
    have htri := abs_sub (y+q.2-q.1) (q.2-q.1)
    rw [show y+q.2-q.1-(q.2-q.1) = y by ring] at htri
    linarith
  · refine Eventually.of_forall fun y => ?_
    have hty : Continuous (fun q : ℝ × ℝ => t (y+q.2) q.2) := (ht.2.2.1.continuous y).comp continuous_snd
    have hG : Continuous (fun q => G q y) := hty.mul (by unfold sigDens; fun_prop)
    exact hG.tendsto p

lemma S6_optimal_report {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ → ℝ}
    (ht : IsGeneralTransfer t) {l : ℝ} (hl : 0 < l) :
    ∃ a : ℝ → ℝ, Measurable a ∧ ∀ s, generalValue ϕ t l s = generalPayoff ϕ t l s (a s) := by
  classical
  let P := generalPayoff ϕ t l
  let C := {p : ℝ × ℝ | ∀ b, P p.1 b ≤ P p.1 p.2}
  have hC : IsClosed C := by
    have hP : Continuous (fun p : ℝ × ℝ => P p.1 p.2) := S6_payoff_continuous hϕ ht hl
    unfold C
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun b => isClosed_le (hP.comp (continuous_fst.prodMk (continuous_const (y := b)))) hP
  have hex (s : ℝ) : ∃ z : ℝ, (s,z) ∈ C ∧ ∀ y : ℝ, (s,y) ∈ C → |z| ≤ |y| := by
    obtain ⟨a,ha⟩ := lemma_3 ϕ hϕ t ht s l hl
    have hca : (s,a) ∈ C := ha
    have hK : IsCompact (Icc (-|a|) |a| ∩ {b : ℝ | (s,b) ∈ C}) :=
      isCompact_Icc.inter_right (hC.preimage (continuous_const.prodMk continuous_id))
    obtain ⟨z,hz,hm⟩ := hK.exists_isMinOn ⟨a,abs_le.mp le_rfl,hca⟩ continuous_abs.continuousOn
    refine ⟨z,hz.2,fun y hy => ?_⟩
    rcases le_total |y| |a| with h|h
    · exact hm ⟨abs_le.mp h,hy⟩
    · exact (abs_le.mpr hz.1).trans h
  choose z hz hmin using hex
  let r := fun s => |z s|
  have hr : Measurable r := by
    apply measurable_of_Iic
    intro b
    let f := fun p : ℝ × Icc (-b) b => (p.1, (p.2 : ℝ))
    have heq : r ⁻¹' Iic b = Prod.fst '' (f ⁻¹' C) := by
      ext s
      constructor
      · intro hs
        exact ⟨(s,⟨z s,abs_le.mp hs⟩),hz s,rfl⟩
      · rintro ⟨⟨s',y⟩,hy,rfl⟩
        exact (hmin s' y hy).trans (abs_le.mpr y.property)
    rw [heq]
    exact (isClosedMap_fst_of_compactSpace _ (hC.preimage (show Continuous f by unfold f; fun_prop))).measurableSet
  let a := fun s => if (s,r s) ∈ C then r s else -r s
  refine ⟨a, Measurable.ite (hC.measurableSet.preimage (measurable_id.prodMk hr)) hr hr.neg, ?_⟩
  intro s
  have ha : (s,a s) ∈ C := by
    unfold a
    split
    · assumption
    · rename_i hh
      rcases le_total 0 (z s) with h|h
      · exact (hh (by simpa [r, abs_of_nonneg h] using hz s)).elim
      · simpa [r, abs_of_nonpos h] using hz s
  exact IsGreatest.csSup_eq ⟨⟨a s,rfl⟩, by rintro _ ⟨b,rfl⟩; exact ha b⟩

lemma S6_selected_payoff {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ → ℝ}
    (ht : IsGeneralTransfer t) {ν : Measure ℝ} [IsFiniteMeasure ν] {l : ℝ} (hl : 0 < l)
    {a : ℝ → ℝ} (ha : Measurable a) :
    Integrable (fun s => generalPayoff ϕ t l s (a s)) ν ∧
    (∫ s, generalPayoff ϕ t l s (a s) ∂ν) = ∫ x, (∫ s, t (x+s) (a s) ∂ν) * sigDens ϕ x 0 l := by
  let G := fun s x => t (x+s) (a s) * sigDens ϕ x 0 l
  have heq : (fun s => generalPayoff ϕ t l s (a s)) = fun s => ∫ x, G s x := by
    funext s
    unfold generalPayoff G
    rw [← integral_add_right_eq_self (fun x => t x (a s) * sigDens ϕ x s l) s]
    simp only [sigDens, add_sub_cancel_right, sub_zero]
  have hG : Integrable (Function.uncurry G) (ν.prod volume) := by
    refine ((S6_density_integrable hϕ hl 0).comp_snd ν).mono' ?_ ?_
    · have hc := hϕ.1.continuous
      exact ((ht.1.comp ((measurable_snd.add measurable_fst).prodMk (ha.comp measurable_fst))).mul
        (show Measurable (fun p : ℝ × ℝ => sigDens ϕ p.2 0 l) by unfold sigDens; fun_prop)).aestronglyMeasurable
    · refine Eventually.of_forall fun ⟨s,x⟩ => ?_
      have hn : 0 ≤ sigDens ϕ x 0 l := mul_nonneg hl.le (hϕ.2.1 _)
      change ‖t (x+s) (a s) * sigDens ϕ x 0 l‖ ≤ sigDens ϕ x 0 l
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ht.2.1 _ _).1 hn)]
      exact mul_le_of_le_one_left hn (ht.2.1 _ _).2
  rw [heq]
  refine ⟨hG.integral_prod_left, ?_⟩
  rw [integral_integral_swap hG]
  simp only [G, integral_mul_const]


lemma S6_part1 (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (A : Set ℝ)
    (hA0 : 0 < MeasureTheory.volume A) (hA1 : MeasureTheory.volume A < ⊤)
    (c : ℝ → ℝ) (lbar : ℝ) (hl : 0 < lbar) (t : ℝ → ℝ → ℝ)
    (ht : IsGeneralTransfer t) (hbest : IsBestPrecision (EA ϕ A t) c lbar) :
    ∃ tt : ℝ → ℝ, IsAdmissible tt ∧ Ehat ϕ lbar tt = EA ϕ A t lbar ∧
      (∀ μ, 0 ≤ μ → Ehat ϕ μ tt ≤ EA ϕ A t μ) ∧
      IsBestPrecision (fun μ => Ehat ϕ μ tt) c lbar := by
  classical
  let ν := volume.restrict A
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hA1.ne
  let m := (volume A).toReal
  have hm : 0 < m := ENNReal.toReal_pos hA0.ne' hA1.ne
  obtain ⟨a,ha,hopt⟩ := S6_optimal_report hϕ ht hl
  let tt := fun x => m⁻¹ * ∫ s, t (x+s) (a s) ∂ν
  have hmt : Measurable (Function.uncurry (fun x s => t (x+s) (a s))) :=
    ht.1.comp ((measurable_fst.add measurable_snd).prodMk (ha.comp measurable_snd))
  have hbound (x s : ℝ) : ‖t (x+s) (a s)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (ht.2.1 _ _).1]
    exact (ht.2.1 _ _).2
  have hms (x : ℝ) : Measurable (fun s => t (x+s) (a s)) :=
    ht.1.comp ((measurable_const.add measurable_id).prodMk ha)
  have had : IsAdmissible tt := by
    refine ⟨measurable_const.mul (hmt.stronglyMeasurable.integral_prod_right (ν := ν)).measurable, ?_, ?_⟩
    · intro x
      refine ⟨mul_nonneg (inv_nonneg.mpr hm.le) (integral_nonneg fun s => (ht.2.1 _ _).1), ?_⟩
      have hi : Integrable (fun s => t (x+s) (a s)) ν :=
        (integrable_const (1 : ℝ)).mono' (hms x).aestronglyMeasurable (Eventually.of_forall (hbound x))
      have hle := integral_mono hi (integrable_const (1 : ℝ)) (fun s => (ht.2.1 (x+s) (a s)).2)
      have hmass : (∫ _ : ℝ, (1 : ℝ) ∂ν) = m := by simp [ν, m, Measure.real]
      rw [hmass] at hle
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hm.le)).trans (inv_mul_cancel₀ hm.ne').le
    · have : (cocompact ℝ).IsCountablyGenerated := by rw [cocompact_eq_atBot_atTop]; infer_instance
      have htend : Tendsto (fun x => ∫ s, t (x+s) (a s) ∂ν) (cocompact ℝ) (𝓝 0) := by
        rw [← integral_zero ℝ ℝ (μ := ν)]
        refine tendsto_integral_filter_of_dominated_convergence (F := fun x s => t (x+s) (a s))
          (fun _ => 1) (Eventually.of_forall fun x => (hms x).aestronglyMeasurable)
          (Eventually.of_forall fun x => Eventually.of_forall (hbound x)) (integrable_const _) ?_
        refine Eventually.of_forall fun s => Metric.tendsto_nhds.mpr fun ε hε => ?_
        obtain ⟨K,hK⟩ := ht.2.2.2 ε hε
        filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (K + |a s - s|))] with x hx
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (ht.2.1 _ _).1]
        rw [Real.norm_eq_abs] at hx
        have hdist : K < |a s - (x+s)| := by
          rw [show a s - (x+s) = -(x-(a s-s)) by ring, abs_neg]
          linarith [abs_sub_abs_le_abs_sub x (a s-s)]
        simpa using hK (x+s) (a s-(x+s)) hdist
      simpa [tt] using htend.const_mul m⁻¹
  have hid (u : ℝ) (hu : 0 < u) : Ehat ϕ u tt = m⁻¹ * ∫ s, generalPayoff ϕ t u s (a s) ∂ν := by
    rw [Ehat, if_pos hu, reportPayoff, (S6_selected_payoff hϕ ht (ν := ν) hu ha).2]
    simp only [tt, sub_zero, mul_assoc, integral_const_mul]
  have heq : Ehat ϕ lbar tt = EA ϕ A t lbar := by
    rw [hid lbar hl, EA, if_pos hl, funext hopt]
  have hle (u : ℝ) : Ehat ϕ u tt ≤ EA ϕ A t u := by
    by_cases hp : 0 < u
    · obtain ⟨b,hb,hval⟩ := S6_optimal_report hϕ ht hp
      rw [hid u hp, EA, if_pos hp]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm.le)
      have hi : Integrable (generalValue ϕ t u) ν := by
        rw [funext hval]
        exact (S6_selected_payoff hϕ ht hp hb).1
      apply integral_mono (S6_selected_payoff hϕ ht hp ha).1 hi
      intro s
      obtain ⟨z,hz⟩ := lemma_3 ϕ hϕ t ht s u hp
      have hm' : IsGreatest (range (generalPayoff ϕ t u s)) (generalPayoff ϕ t u s z) :=
        ⟨⟨z,rfl⟩, by rintro _ ⟨v,rfl⟩; exact hz v⟩
      exact (hz (a s)).trans hm'.csSup_eq.ge
    · simp [Ehat, EA, hp]
  refine ⟨tt, had, heq, fun u _ => hle u, hbest.1, ?_⟩
  intro u hu
  dsimp only
  rw [heq]
  exact (sub_le_sub (hle u) le_rfl).trans (hbest.2 u hu)

lemma S6_part2 (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (hIEB : IncreasingElasticityBelow ϕ)
    (c : ℝ → ℝ) (hc : CostClassC c) (lbar : ℝ) (hl : 0 < lbar) (tt : ℝ → ℝ)
    (htt : IsAdmissible tt) (hbest : IsBestPrecision (fun μ => Ehat ϕ μ tt) c lbar) :
    ∃ z : ℝ, IsLeast {z | 0 ≤ z ∧ Hfun ϕ z = lbar * derivWithin c (Set.Ici 0) lbar} z ∧
      FeasibleFor5 ϕ c lbar (cutoff (z / lbar)) ∧ IsTruthful ϕ lbar (cutoff (z / lbar)) ∧
      E ϕ lbar (cutoff (z / lbar)) ≤ Ehat ϕ lbar tt := by
  obtain ⟨z0, hz0, hk1, hk2, hk3⟩ := exists_z0 hϕ hIEB
  have hcder : 0 ≤ derivWithin c (Set.Ici 0) lbar := hc.2.2.1.derivWithin_nonneg
  have hcd : HasDerivWithinAt c (derivWithin c (Ici 0) lbar) (Ici 0) lbar :=
    ((hc.1.differentiableOn one_ne_zero) lbar (mem_Ici.2 hl.le)).hasDerivWithinAt
  have hEh : ∀ μ, 0 < μ → Ehat ϕ μ tt = ∫ x, tt x * sigDens ϕ x 0 μ := by
    intro μ hμ
    simp only [Ehat, if_pos hμ, reportPayoff, sub_zero]
  have hfoc : derivWithin c (Ici 0) lbar ≤
      ∫ x, tt x * (ϕ (lbar * x) + lbar * x * deriv ϕ (lbar * x)) := by
    refine foc_le hϕ htt.1 htt.2.1 hl hcd ?_
    intro μ hμ _
    have h1 := hbest.2 μ hμ.le
    simp only at h1
    rw [hEh μ hμ, hEh lbar hl] at h1
    linarith
  have hK : lbar * derivWithin c (Set.Ici 0) lbar ≤ Hfun ϕ z0 := by
    have := marginal_le hϕ hz0 hk1 hk2 htt.1 htt.2.1 hl
    have h2 : derivWithin c (Set.Ici 0) lbar ≤ Hfun ϕ z0 / lbar := hfoc.trans this
    rw [le_div_iff₀ hl] at h2
    linarith
  obtain ⟨z, hzl, hzz0, -⟩ := least_root hϕ hz0 hk1 (mul_nonneg hl.le hcder) hK
  have hz : 0 ≤ z := hzl.1.1
  have hd : 0 ≤ z / lbar := div_nonneg hz hl.le
  have hlz : lbar * (z / lbar) = z := by field_simp
  have hfeas : FeasibleFor5 ϕ c lbar (cutoff (z / lbar)) := by
    apply cutoff_feasible hϕ hc hl hd
    rw [hlz]; exact hzl.1.2
  have hEc : E ϕ lbar (cutoff (z / lbar)) = Gfun ϕ z := by
    rw [(cutoff_truthful ϕ hϕ (z / lbar) lbar hd hl.le).2, hlz]; rfl
  refine ⟨z, hzl, hfeas, (cutoff_truthful ϕ hϕ (z / lbar) lbar hd hl.le).1, ?_⟩
  rw [hEc, hEh lbar hl]
  apply cost_lower_bound hϕ hz0 hk1 hk2 hk3 hz hzz0 htt.1 htt.2.1 hl
  rw [hzl.1.2, mul_div_cancel_left₀ _ hl.ne']
  exact hfoc

end S6

theorem S6_main (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (A : Set ℝ)
    (hA : MeasurableSet A) (hA0 : 0 < MeasureTheory.volume A) (hA1 : MeasureTheory.volume A < ⊤)
    (c : ℝ → ℝ) (hc : CostClassC c) (lbar : ℝ) (hl : 0 < lbar) (t : ℝ → ℝ → ℝ)
    (ht : IsGeneralTransfer t) (hIC : IsBestPrecision (EA ϕ A t) c lbar)
    (hIR : 0 ≤ EA ϕ A t lbar - c lbar) :
    (∃ tt : ℝ → ℝ, IsAdmissible tt ∧ Ehat ϕ lbar tt = EA ϕ A t lbar ∧
      (∀ μ, 0 ≤ μ → Ehat ϕ μ tt ≤ EA ϕ A t μ) ∧ IsBestPrecision (fun μ => Ehat ϕ μ tt) c lbar) ∧
    (IncreasingElasticityBelow ϕ →
      ∃ z : ℝ, IsLeast {z | 0 ≤ z ∧ Hfun ϕ z = lbar * derivWithin c (Set.Ici 0) lbar} z ∧
        FeasibleFor5 ϕ c lbar (cutoff (z / lbar)) ∧ IsTruthful ϕ lbar (cutoff (z / lbar)) ∧
        E ϕ lbar (cutoff (z / lbar)) ≤ EA ϕ A t lbar) := by
  obtain ⟨tt, had, heq, hle, hbest⟩ := S6.S6_part1 ϕ hϕ A hA0 hA1 c lbar hl t ht hIC
  refine ⟨⟨tt, had, heq, hle, hbest⟩, fun hIEB => ?_⟩
  obtain ⟨z, h1, h2, h3, h4⟩ := S6.S6_part2 ϕ hϕ hIEB c hc lbar hl tt had hbest
  exact ⟨z, h1, h2, h3, heq ▸ h4⟩

end IncentInfoAcq

open IncentInfoAcq in
theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (A : Set ℝ)
    (hA : MeasurableSet A) (hA0 : 0 < MeasureTheory.volume A) (hA1 : MeasureTheory.volume A < ⊤)
    (c : ℝ → ℝ) (hc : CostClassC c) (lbar : ℝ) (hl : 0 < lbar) (t : ℝ → ℝ → ℝ)
    (ht : IsGeneralTransfer t) (hIC : IsBestPrecision (EA ϕ A t) c lbar)
    (hIR : 0 ≤ EA ϕ A t lbar - c lbar) :
    (∃ tt : ℝ → ℝ, IsAdmissible tt ∧ Ehat ϕ lbar tt = EA ϕ A t lbar ∧
      (∀ μ, 0 ≤ μ → Ehat ϕ μ tt ≤ EA ϕ A t μ) ∧ IsBestPrecision (fun μ => Ehat ϕ μ tt) c lbar) ∧
    (IncreasingElasticityBelow ϕ →
      ∃ z : ℝ, IsLeast {z | 0 ≤ z ∧ Hfun ϕ z = lbar * derivWithin c (Set.Ici 0) lbar} z ∧
        FeasibleFor5 ϕ c lbar (cutoff (z / lbar)) ∧ IsTruthful ϕ lbar (cutoff (z / lbar)) ∧
        E ϕ lbar (cutoff (z / lbar)) ≤ EA ϕ A t lbar) :=
  IncentInfoAcq.S6_main ϕ hϕ A hA hA0 hA1 c hc lbar hl t ht hIC hIR
