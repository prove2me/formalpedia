-- Prove2me | solution 1 for RGGThreshold.rbp_coord
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:20:27.28201+00:00
-- url     : https://prove2.me/submissions/56754344-d907-49d2-9253-1e31064042b5

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Theorems.hex_19.hex_9b.Thm_RGGThreshold_rbp_sph_half
import Theorems.hex_3a.hex_b7.Thm_RGGThreshold_rbf52_zp
import Theorems.hex_b3.hex_8f.Thm_RGGThreshold_rbf_cpkle
import Theorems.hex_a4.hex_a0.Thm_RGGThreshold_lemma_4_1
import Theorems.hex_e0.hex_7d.Thm_RGGThreshold_rbf52_lam_lip
import Theorems.hex_6c.hex_e7.Thm_RGGThreshold_rbt_flam
import Theorems.hex_fe.hex_ef.Thm_RGGThreshold_rbc_sph_moments
import Theorems.hex_96.hex_16.Thm_RGGThreshold_rbc_sph_tail
import Theorems.hex_ae.hex_c6.Thm_RGGThreshold_rbp_core

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace RBPcond

lemma cond_int (μ : Measure ℝ) [IsFiniteMeasure μ] (A : Set ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(cond μ A) = (μ.real A)⁻¹ * ∫ x in A, f x ∂μ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    measureReal_def]

noncomputable def gt (ρ b x : ℝ) : ℝ := if |x * ρ| ≤ b then x * ρ else 0

lemma meas_gt (ρ b : ℝ) : Measurable (gt ρ b) := by
  unfold gt
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const

lemma gt_abs (ρ b x : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : |gt ρ b x| ≤ |x| := by
  unfold gt
  split_ifs
  · rw [abs_mul, abs_of_nonneg hρ0]; exact mul_le_of_le_one_right (abs_nonneg _) hρ1
  · simp

lemma gt_err1 (ρ b x : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx : |x| ≤ 1) :
    |gt ρ b x - x * ρ| ≤ {y : ℝ | b ≤ |y|}.indicator (fun _ => (1 : ℝ)) x := by
  unfold gt
  have hxr : |x * ρ| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg hρ0]; exact mul_le_of_le_one_right (abs_nonneg _) hρ1
  split_ifs with h
  · simp only [sub_self, abs_zero]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · push Not at h
    rw [Set.indicator_of_mem (show x ∈ {y : ℝ | b ≤ |y|} from (h.trans_le hxr).le), zero_sub,
      abs_neg]
    linarith

lemma gt_err2 (ρ b x : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx : |x| ≤ 1) :
    |gt ρ b x ^ 2 - (x * ρ) ^ 2| ≤ {y : ℝ | b ≤ |y|}.indicator (fun _ => (1 : ℝ)) x := by
  unfold gt
  have hxr : |x * ρ| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg hρ0]; exact mul_le_of_le_one_right (abs_nonneg _) hρ1
  split_ifs with h
  · simp only [sub_self, abs_zero]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · push Not at h
    rw [Set.indicator_of_mem (show x ∈ {y : ℝ | b ≤ |y|} from (h.trans_le hxr).le)]
    have h1 : (x * ρ) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (x * ρ)]
    have h2 : 0 ≤ (x * ρ) ^ 2 := sq_nonneg _
    rw [show (0 : ℝ) ^ 2 - (x * ρ) ^ 2 = -((x * ρ) ^ 2) by ring, abs_neg, abs_of_nonneg h2]
    exact h1

lemma integrable_of_abs_le (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ 1)
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∀ x, |x| ≤ 1 → |f x| ≤ 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (hμ.mono fun x hx => by
    rw [Real.norm_eq_abs]; exact hb x hx)

/-- truncation error, first moment -/
lemma trunc1 (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ 1) (A : Set ℝ)
    (ρ b : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    |(∫ x in A, gt ρ b x ∂μ) - ρ * ∫ x in A, x ∂μ| ≤ μ.real {y : ℝ | b ≤ |y|} := by
  have hS : MeasurableSet {y : ℝ | b ≤ |y|} := measurableSet_le measurable_const (by fun_prop)
  have i1 : Integrable (gt ρ b) μ := integrable_of_abs_le μ hμ _ (meas_gt ρ b)
    (fun x hx => (gt_abs ρ b x hρ0 hρ1).trans hx)
  have i2 : Integrable (fun x : ℝ => x) μ := integrable_of_abs_le μ hμ _ measurable_id (fun x hx => hx)
  have i3 : Integrable ({y : ℝ | b ≤ |y|}.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [← integral_const_mul, ← integral_sub i1.integrableOn (i2.const_mul ρ).integrableOn]
  calc |∫ x in A, (gt ρ b x - ρ * x) ∂μ| ≤ ∫ x in A, {y : ℝ | b ≤ |y|}.indicator (fun _ => (1 : ℝ)) x ∂μ :=
        norm_integral_le_of_norm_le (f := fun x => gt ρ b x - ρ * x) i3.integrableOn
          (ae_restrict_of_ae (hμ.mono fun x hx => by
            rw [Real.norm_eq_abs, mul_comm ρ x]; exact gt_err1 ρ b x hρ0 hρ1 hx))
    _ ≤ ∫ x, {y : ℝ | b ≤ |y|}.indicator (fun _ => (1 : ℝ)) x ∂μ :=
        setIntegral_le_integral i3 (Eventually.of_forall fun x =>
          Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    _ = μ.real {y : ℝ | b ≤ |y|} := by
        rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]

/-- truncation error, second moment -/
lemma trunc2 (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ 1) (A : Set ℝ)
    (ρ b : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    |(∫ x in A, gt ρ b x ^ 2 ∂μ) - ρ ^ 2 * ∫ x in A, x ^ 2 ∂μ| ≤ μ.real {y : ℝ | b ≤ |y|} := by
  have hS : MeasurableSet {y : ℝ | b ≤ |y|} := measurableSet_le measurable_const (by fun_prop)
  have i1 : Integrable (fun x => gt ρ b x ^ 2) μ := integrable_of_abs_le μ hμ _
    ((meas_gt ρ b).pow_const 2)
    (fun x hx => by
      have := (gt_abs ρ b x hρ0 hρ1).trans hx
      rw [abs_pow]; nlinarith [abs_nonneg (gt ρ b x)])
  have i2 : Integrable (fun x : ℝ => x ^ 2) μ := integrable_of_abs_le μ hμ _ (by fun_prop)
    (fun x hx => by rw [abs_pow]; nlinarith [abs_nonneg x])
  have i3 : Integrable ({y : ℝ | b ≤ |y|}.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [← integral_const_mul, ← integral_sub i1.integrableOn (i2.const_mul (ρ ^ 2)).integrableOn]
  calc |∫ x in A, (gt ρ b x ^ 2 - ρ ^ 2 * x ^ 2) ∂μ| ≤ ∫ x in A, {y : ℝ | b ≤ |y|}.indicator (fun _ => (1 : ℝ)) x ∂μ :=
        norm_integral_le_of_norm_le (f := fun x => gt ρ b x ^ 2 - ρ ^ 2 * x ^ 2) i3.integrableOn
          (ae_restrict_of_ae (hμ.mono fun x hx => by
            rw [Real.norm_eq_abs, show ρ ^ 2 * x ^ 2 = (x * ρ) ^ 2 by ring]
            exact gt_err2 ρ b x hρ0 hρ1 hx))
    _ ≤ ∫ x, {y : ℝ | b ≤ |y|}.indicator (fun _ => (1 : ℝ)) x ∂μ :=
        setIntegral_le_integral i3 (Eventually.of_forall fun x =>
          Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    _ = μ.real {y : ℝ | b ≤ |y|} := by
        rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]

/-- fourth moment comparison -/
lemma trunc4 (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ 1) (A : Set ℝ)
    (ρ b : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∫ x in A, gt ρ b x ^ 4 ∂μ ≤ ∫ x in A, x ^ 4 ∂μ := by
  have i2 : Integrable (fun x : ℝ => x ^ 4) μ := integrable_of_abs_le μ hμ _ (by fun_prop)
    (fun x hx => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx)
  have i1 : Integrable (fun x => gt ρ b x ^ 4) μ := integrable_of_abs_le μ hμ _
    ((meas_gt ρ b).pow_const 4)
    (fun x hx => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ((gt_abs ρ b x hρ0 hρ1).trans hx))
  refine setIntegral_mono i1.integrableOn i2.integrableOn (fun x => ?_)
  have h := gt_abs ρ b x hρ0 hρ1
  have e1 : gt ρ b x ^ 4 = |gt ρ b x| ^ 4 := by rw [pow_abs]; exact (abs_of_nonneg (by positivity)).symm
  have e2 : x ^ 4 = |x| ^ 4 := by rw [pow_abs]; exact (abs_of_nonneg (by positivity)).symm
  show gt ρ b x ^ 4 ≤ x ^ 4
  rw [e1, e2]; exact pow_le_pow_left₀ (abs_nonneg _) h 4

end RBPcond


namespace RBPalg

lemma geo (d m ε ρ ρv : ℝ) (hd : 0 < d) (hm : d / 2 ≤ m) (hmd : m ≤ d) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 100) (hρ : 0 < ρ) (hρv : 0 < ρv) (h1 : |ρ ^ 2 - m / d| ≤ ε)
    (h2 : |ρv ^ 2 - m / d| ≤ ε) :
    |Real.sqrt m / (Real.sqrt d * (ρ * ρv)) - 1| ≤ 4 * ((d - m) / d + 6 * ε) ∧
    |ρ / Real.sqrt m - 1 / Real.sqrt d| ≤ 4 * ε / Real.sqrt d ∧
    |ρ ^ 2 / m - 1 / d| ≤ 2 * ε / d := by
  obtain ⟨a, ha⟩ : ∃ a, a = m / d := ⟨_, rfl⟩
  rw [← ha] at h1 h2
  have ha1 : a ≤ 1 := by rw [ha, div_le_one hd]; exact hmd
  have ha2 : 1 / 2 ≤ a := by rw [ha, le_div_iff₀ hd]; linarith
  have hm0 : 0 < m := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt a := ⟨_, rfl⟩
  have hr2 : r ^ 2 = a := by rw [hr]; exact Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by rw [hr]; exact Real.sqrt_le_one.mpr ha1
  have hr7 : 7 / 10 ≤ r := by nlinarith
  have hsm : Real.sqrt m = r * Real.sqrt d := by
    rw [hr, ← Real.sqrt_mul (by linarith), ha, div_mul_cancel₀ _ hd.ne']
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  -- product
  have hpp : |ρ * ρv - a| ≤ 6 * ε := by
    have hq : |(ρ * ρv) ^ 2 - a ^ 2| ≤ 3 * ε := by
      have e : (ρ * ρv) ^ 2 - a ^ 2 = (ρ ^ 2 - a) * ρv ^ 2 + a * (ρv ^ 2 - a) := by ring
      rw [e]
      have hv : ρv ^ 2 ≤ 2 := by linarith
      have t1 : |(ρ ^ 2 - a) * ρv ^ 2| ≤ ε * 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ρv)]
        exact mul_le_mul h1 hv (sq_nonneg _) hε0
      have t2 : |a * (ρv ^ 2 - a)| ≤ 1 * ε := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ a)]
        exact mul_le_mul ha1 h2 (abs_nonneg _) zero_le_one
      calc _ ≤ |(ρ ^ 2 - a) * ρv ^ 2| + |a * (ρv ^ 2 - a)| := abs_add_le _ _
        _ ≤ _ := by linarith
    have hpos : 1 / 2 ≤ ρ * ρv + a := by nlinarith [mul_pos hρ hρv]
    have e : (ρ * ρv) ^ 2 - a ^ 2 = (ρ * ρv - a) * (ρ * ρv + a) := by ring
    rw [e, abs_mul, abs_of_pos (by linarith : 0 < ρ * ρv + a)] at hq
    nlinarith [abs_nonneg (ρ * ρv - a)]
  obtain ⟨hpa, hpb⟩ := abs_le.1 hpp
  have hpq : 1 / 4 ≤ ρ * ρv := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hrr : r * Real.sqrt d / (Real.sqrt d * (ρ * ρv)) = r / (ρ * ρv) := by
      field_simp
    rw [hsm, hrr]
    have hra : |r - ρ * ρv| ≤ (1 - a) + 6 * ε := by
      have : r - a ≤ 1 - a := by nlinarith
      have : 0 ≤ r - a := by nlinarith
      rw [abs_le]; constructor <;> linarith
    have e1 : (d - m) / d = 1 - a := by rw [ha]; field_simp
    rw [e1, div_sub_one (by linarith : ρ * ρv ≠ 0), abs_div, abs_of_pos (by linarith : 0 < ρ * ρv),
      div_le_iff₀ (by linarith : 0 < ρ * ρv)]
    have h0 : 0 ≤ 1 - a + 6 * ε := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hpq h0]
  · rw [hsm]
    have hρr : |ρ - r| ≤ 2 * ε := by
      have e : ρ ^ 2 - a = (ρ - r) * (ρ + r) := by rw [← hr2]; ring
      rw [e, abs_mul, abs_of_pos (by linarith : 0 < ρ + r)] at h1
      nlinarith [abs_nonneg (ρ - r)]
    have e : ρ / (r * Real.sqrt d) - 1 / Real.sqrt d = (ρ - r) / r / Real.sqrt d := by
      field_simp
    rw [e, abs_div, abs_div, abs_of_pos hsd, abs_of_pos (by linarith : 0 < r)]
    apply div_le_div_of_nonneg_right _ hsd.le
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · have e : ρ ^ 2 / m - 1 / d = (ρ ^ 2 - a) / m := by rw [ha]; field_simp
    rw [e, abs_div, abs_of_pos hm0, div_le_div_iff₀ hm0 hd]
    nlinarith [abs_nonneg (ρ ^ 2 - a)]

lemma sq_facts (x : ℝ) (hx : 1 ≤ x) :
    0 < Real.sqrt x ∧ Real.sqrt x ^ 2 = x ∧ 1 ≤ Real.sqrt x ∧ Real.sqrt x ≤ x := by
  refine ⟨Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith), Real.one_le_sqrt.2 hx, ?_⟩
  rw [Real.sqrt_le_left (by linarith)]
  have := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ x)
  rw [mul_one] at this; rw [sq]; exact this

end RBPalg

open MeasureTheory ProbabilityTheory Set Filter Topology RGGThreshold

namespace RBPfin

lemma finish (Ch K₁ : ℝ) (hCh : 0 ≤ Ch) (hK₁ : 0 ≤ K₁) (m : ℕ) (hm3 : 3 ≤ m)
    (lg n d p z ℓ L T u c ρ ε D b : ℝ) (A : Set ℝ)
    (hlg : 1 ≤ lg) (hn : 1 ≤ n) (hnd : n ≤ d)
    (hm : d / 2 ≤ m) (hmd : (m : ℝ) ≤ d) (hp : 1 / n ≤ p) (hD : p / 2 ≤ D)
    (hz0 : 0 ≤ z) (hz : z ≤ 3 * lg) (hℓ : |ℓ| ≤ z + 1)
    (hLℓ : |L - ℓ| ≤ |T - z|)
    (hLT : |L - ℓ - ℓ * (z - ℓ) * (z - T)| ≤ 10 * (1 + z + |T|) ^ 3 * (T - z) ^ 2)
    (hu : u = Real.sqrt d * c) (hc : |c| ≤ ε) (hε : ε = 10 * Real.sqrt (n * lg) / d)
    (hTu : |T - (z - u)| ≤ K₁ * lg ^ 3 * n / d) (hδ : |T - z| ≤ 1 / 4)
    (he : Ch / m ≤ D / 2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρm : |ρ / Real.sqrt m - 1 / Real.sqrt d| ≤ 4 * ε / Real.sqrt d)
    (hρ2 : |ρ ^ 2 / m - 1 / d| ≤ 2 * ε / d)
    (hb0 : 0 < b) (hb1 : b < 1)
    (htail : 2 * Real.exp (-(((m : ℝ) - 1) * b ^ 2 / 2)) / (Real.sqrt ((m : ℝ) - 1) * b) ≤ 2 / d ^ 20)
    (hPD : |(sphMarg m).real A - D| ≤ Ch / m)
    (hI1 : |(∫ x in A, x ∂(sphMarg m)) - D * L / Real.sqrt m| ≤ Ch / m / Real.sqrt m)
    (hI2 : |(∫ x in A, x ^ 2 ∂(sphMarg m)) - D * (1 + T * L) / m| ≤ Ch / m / m)
    (hI4 : |(∫ x in A, x ^ 4 ∂(sphMarg m)) - D * (3 + (T ^ 3 + 3 * T) * L) / m ^ 2| ≤
      Ch / m / m ^ 2) :
    sphMarg m A ≠ 0 ∧
    |(∫ x, RBPcond.gt ρ b x ∂(cond (sphMarg m) A)) - (ℓ / Real.sqrt d + ℓ * (z - ℓ) * c)| ≤
        2000000 * (1 + Ch + K₁ + K₁ ^ 2) * lg ^ 9 * n / (d * Real.sqrt d) ∧
    |(∫ x, RBPcond.gt ρ b x ^ 2 ∂(cond (sphMarg m) A)) - (1 + z * ℓ) / d| ≤
        2000000 * (1 + Ch + K₁ + K₁ ^ 2) * lg ^ 9 * Real.sqrt n / (d * Real.sqrt d) ∧
    (∫ x, RBPcond.gt ρ b x ^ 4 ∂(cond (sphMarg m) A)) ≤
        2000000 * (1 + Ch + K₁ + K₁ ^ 2) * lg ^ 9 / d ^ 2 := by
  obtain ⟨hprob, -, hμ1, -⟩ := rbc_sph_moments m (by omega)
  have hn0 : 0 < n := by linarith
  have hD0 : 0 < D := by
    have : 0 < 1 / n := by positivity
    linarith
  have hP : D / 2 ≤ (sphMarg m).real A := by have := (abs_le.1 hPD).1; linarith
  have hP0 : 0 < (sphMarg m).real A := by linarith
  have hne : sphMarg m A ≠ 0 := by
    intro h; rw [measureReal_def, h, ENNReal.toReal_zero] at hP0; exact lt_irrefl _ hP0
  have c1 := RBPcond.cond_int (sphMarg m) A (RBPcond.gt ρ b)
  have c2 := RBPcond.cond_int (sphMarg m) A (fun x => RBPcond.gt ρ b x ^ 2)
  have c4 := RBPcond.cond_int (sphMarg m) A (fun x => RBPcond.gt ρ b x ^ 4)
  have t1 := RBPcond.trunc1 (sphMarg m) hμ1 A ρ b hρ0 hρ1
  have t2 := RBPcond.trunc2 (sphMarg m) hμ1 A ρ b hρ0 hρ1
  have t4 := RBPcond.trunc4 (sphMarg m) hμ1 A ρ b hρ0 hρ1
  have htb := (rbc_sph_tail m hm3 b hb0 hb1).trans htail
  have htb0 : 0 ≤ (sphMarg m).real {t | b ≤ |t|} := measureReal_nonneg
  have hcore := RGGThreshold.rbp_core lg n d m p z ℓ L T u c (Real.sqrt d) (Real.sqrt m) (Real.sqrt n) ρ ε
    K₁ Ch D ((sphMarg m).real A) (∫ x in A, x ∂(sphMarg m)) (∫ x in A, x ^ 2 ∂(sphMarg m))
    (∫ x in A, x ^ 4 ∂(sphMarg m)) (∫ x in A, RBPcond.gt ρ b x ∂(sphMarg m))
    (∫ x in A, RBPcond.gt ρ b x ^ 2 ∂(sphMarg m)) (∫ x in A, RBPcond.gt ρ b x ^ 4 ∂(sphMarg m))
    ((sphMarg m).real {t | b ≤ |t|}) hlg hn hnd rfl rfl rfl hm hmd hp hD hz0 hz hℓ hLℓ hLT hu hc
    hε hTu hK₁ hδ hCh he hPD hI1 hI2 hI4 hρ0 hρ1 hρm hρ2 htb0 htb t1 t2 t4
  rw [c1, c2, c4, inv_mul_eq_div, inv_mul_eq_div, inv_mul_eq_div]
  exact ⟨hne, hcore⟩

end RBPfin

open MeasureTheory ProbabilityTheory Set Filter Topology RGGThreshold

namespace RBPcoord

lemma pdf_eq (x : ℝ) : gaussPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [gaussPDF, gaussianPDFReal_def]

lemma pdf_pos (x : ℝ) : 0 < gaussPDF x := gaussianPDFReal_pos _ _ _ one_ne_zero
lemma integrable_pow_pdf (k : ℕ) : Integrable (fun x => x ^ k * gaussPDF x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (k : ℝ))
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have h2 := h.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [pdf_eq, Real.rpow_natCast, show (-(1 / 2 : ℝ)) * x ^ 2 = -x ^ 2 / 2 by ring]
  ring

lemma integrable_pdf : Integrable gaussPDF :=
  (integrable_pow_pdf 0).congr (Eventually.of_forall fun x => by simp)

lemma cdf_eq_integral (t : ℝ) : gaussCDF t = ∫ x in Iic t, gaussPDF x := by
  rw [gaussCDF, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal]
  · rfl
  · exact setIntegral_nonneg measurableSet_Iic fun x _ => (pdf_pos x).le

lemma cdf_pos (t : ℝ) : 0 < gaussCDF t := by
  rw [cdf_eq_integral, integral_pos_iff_support_of_nonneg (fun x => (pdf_pos x).le)
    integrable_pdf.integrableOn]
  have : Function.support gaussPDF = univ := by
    ext x; simp [(pdf_pos x).ne']
  rw [this, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Iic]
  exact ENNReal.zero_lt_top


lemma pdf_even (x : ℝ) : gaussPDF (-x) = gaussPDF x := by rw [pdf_eq, pdf_eq, neg_sq]

lemma meas_firstCoord (k : ℕ) : Measurable (firstCoord : RGGDetect.Sph k → ℝ) := by
  unfold firstCoord
  by_cases h : 0 < k
  · simp only [dif_pos h]
    exact ((continuous_apply _).comp (PiLp.continuous_ofLp 2 _ |>.comp continuous_subtype_val)).measurable
  · simp only [dif_neg h]; exact measurable_const

lemma ev (K : ℝ) (hK : 0 < K) : ∃ X : ℝ, ∀ x ≥ X, K * Real.log x ^ 8 ≤ x := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 8)).bound (c := 1 / K) (by positivity)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 h
  refine ⟨max X 0, fun x hx => ?_⟩
  have h1 := hX x (le_of_max_le_left hx)
  have hx0 : 0 ≤ x := le_of_max_le_right hx
  simp only [Real.norm_eq_abs, id] at h1
  rw [abs_of_nonneg hx0] at h1
  have h8 : Real.log x ^ 8 ≤ 1 / K * x := (le_abs_self _).trans h1
  calc K * Real.log x ^ 8 ≤ K * (1 / K * x) := mul_le_mul_of_nonneg_left h8 hK.le
    _ = x := by field_simp

lemma exp_le_two (x : ℝ) (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2) (by norm_num) (by norm_num)
  have : Real.exp x ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hx
  norm_num at h
  linarith

lemma sph_prob (d : ℕ) (τ : ℝ) (hd : 0 < d) :
    (RGGDetect.unifSphere d).real {y | Real.sqrt d * τ ≤ Real.sqrt d * firstCoord y} =
      (sphMarg d).real (Ici τ) := by
  have hsk : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  unfold sphMarg
  rw [map_measureReal_apply (meas_firstCoord d) measurableSet_Ici]
  congr 1
  ext y
  simp only [mem_preimage, mem_Ici, mem_setOf_eq]
  exact mul_le_mul_iff_right₀ hsk

lemma sqrt_le_self' (x : ℝ) (hx : 1 ≤ x) : Real.sqrt x ≤ x :=
  (RBPalg.sq_facts x hx).2.2.2

end RBPcoord

set_option maxHeartbeats 1000000 in
open RBPcoord in
theorem solution : ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, 1 / (n : ℝ) ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, (n : ℝ) ^ 2 ≤ d → ∀ τ : ℝ, (sphMarg d).real (Set.Ici τ) = p →
    ∀ v : ℕ, v < n → ∀ ρ ρv c : ℝ, 0 < ρ → ρ ≤ 1 → 0 < ρv →
    |ρ ^ 2 - (1 - (v : ℝ) / d)| ≤ 10 * Real.sqrt (n * Real.log n) / d →
    |ρv ^ 2 - (1 - (v : ℝ) / d)| ≤ 10 * Real.sqrt (n * Real.log n) / d →
    |c| ≤ 10 * Real.sqrt (n * Real.log n) / d →
    ∀ (E : Prop) (ℓ : ℝ), (E → ℓ = aCoef p / p) → (¬ E → ℓ = -(aCoef p / (1 - p))) →
    sphMarg (d - v) {x | τ ≤ c + x * ρ * ρv ↔ E} ≠ 0 ∧
    |(∫ x, (if |x * ρ| ≤ 10 * Real.sqrt (Real.log d / d) then x * ρ else 0)
        ∂(ProbabilityTheory.cond (sphMarg (d - v)) {x | τ ≤ c + x * ρ * ρv ↔ E})) -
      (ℓ / Real.sqrt d + ℓ * (zp p - ℓ) * c)| ≤ C * Real.log n ^ B * n / (d * Real.sqrt d) ∧
    |(∫ x, (if |x * ρ| ≤ 10 * Real.sqrt (Real.log d / d) then x * ρ else 0) ^ 2
        ∂(ProbabilityTheory.cond (sphMarg (d - v)) {x | τ ≤ c + x * ρ * ρv ↔ E})) -
      (1 + zp p * ℓ) / d| ≤ C * Real.log n ^ B * Real.sqrt n / (d * Real.sqrt d) ∧
    (∫ x, (if |x * ρ| ≤ 10 * Real.sqrt (Real.log d / d) then x * ρ else 0) ^ 4
        ∂(ProbabilityTheory.cond (sphMarg (d - v)) {x | τ ≤ c + x * ρ * ρv ↔ E})) ≤
      C * Real.log n ^ B / (d : ℝ) ^ 2 := by
  obtain ⟨Ch, hCh0, hCh⟩ := rbp_sph_half
  obtain ⟨Cc, hCc⟩ := rbf_cpkle
  obtain ⟨K₁, hK₁⟩ : ∃ K, K = 1220 + 8 * |Cc| := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  obtain ⟨X0, hX0⟩ := ev (100000 + 20 * K₁ + 8 * Ch) (by positivity)
  refine ⟨2000000 * (1 + Ch + K₁ + K₁ ^ 2), 9, ⌈max X0 10⌉₊, by positivity, ?_⟩
  intro n hN p hp hp3 d hnd τ hτ v hv ρ ρv c hρ hρ1 hρv h1 h2 hc E ℓ hℓE hℓN
  -- n facts
  have hnX : max X0 10 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hn10 : (10 : ℝ) ≤ n := (le_max_right _ _).trans hnX
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨lg, hlg⟩ : ∃ lg, lg = Real.log n := ⟨_, rfl⟩
  rw [← hlg] at h1 h2 hc ⊢
  have hlg1 : 1 ≤ lg := by
    rw [hlg, Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9; linarith
  have hS : (100000 + 20 * K₁ + 8 * Ch) * lg ^ 8 ≤ n := by
    rw [hlg]; exact hX0 n ((le_max_left _ _).trans hnX)
  have hl8 : lg ≤ lg ^ 8 := le_self_pow₀ hlg1 (by norm_num)
  have hl3 : lg ^ 3 ≤ lg ^ 8 := pow_le_pow_right₀ hlg1 (by norm_num)
  have hl4 : lg ^ 4 ≤ lg ^ 8 := pow_le_pow_right₀ hlg1 (by norm_num)
  have hl1 : 1 ≤ lg ^ 8 := one_le_pow₀ hlg1
  have hl38 : 0 ≤ lg ^ 8 := by positivity
  have s1 : 100000 * lg ^ 8 ≤ n := by
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 20 * K₁ + 8 * Ch) hl38; linarith
  have s2 : 20 * K₁ * lg ^ 4 ≤ n := by
    have h := mul_le_mul_of_nonneg_left hl4 (by positivity : (0 : ℝ) ≤ 20 * K₁)
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 100000 + 8 * Ch) hl38; linarith
  have s3 : 8 * Ch ≤ n := by
    have h := mul_le_mul_of_nonneg_left hl1 (by positivity : (0 : ℝ) ≤ 8 * Ch)
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 100000 + 20 * K₁) hl38; linarith
  -- d facts
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hnn : (n : ℝ) ^ 2 = n * n := by ring
  have hdn : (n : ℝ) ≤ d := by
    have := mul_le_mul_of_nonneg_right hn1 hn0.le; linarith
  have hd2n : 2 * (n : ℝ) ≤ d := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ n) hn0.le; linarith
  have hd100 : (100 : ℝ) ≤ d := by
    have := mul_le_mul hn10 hn10 (by norm_num) hn0.le; linarith
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨ld, hld⟩ : ∃ ld, ld = Real.log d := ⟨_, rfl⟩
  have hld1 : 1 ≤ ld := by
    rw [hld, Real.le_log_iff_exp_le hd0]
    have := Real.exp_one_lt_d9; linarith
  have hSd : (100000 + 20 * K₁ + 8 * Ch) * ld ^ 8 ≤ d := by
    rw [hld]; exact hX0 d (((le_max_left _ _).trans hnX).trans hdn)
  have s4 : 200 * ld ≤ d := by
    have h8 : ld ≤ ld ^ 8 := le_self_pow₀ hld1 (by norm_num)
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 20 * K₁ + 8 * Ch) (by positivity : (0 : ℝ) ≤ ld ^ 8)
    have h9 : (0 : ℝ) ≤ ld ^ 8 := by positivity
    linarith
  have hvR : (v : ℝ) < n := by exact_mod_cast hv
  have hvd3 : v + 3 ≤ d := by
    have : (v : ℝ) + 3 ≤ d := by linarith
    exact_mod_cast this
  have hvd : v ≤ d := by omega
  have hm3 : 3 ≤ d - v := by omega
  have hmR : ((d - v : ℕ) : ℝ) = (d : ℝ) - v := Nat.cast_sub hvd
  have hm : (d : ℝ) / 2 ≤ ((d - v : ℕ) : ℝ) := by rw [hmR]; linarith
  have hmd : ((d - v : ℕ) : ℝ) ≤ d := by rw [hmR]; linarith [(Nat.cast_nonneg v : (0 : ℝ) ≤ v)]
  have hm0 : (0 : ℝ) < ((d - v : ℕ) : ℝ) := by linarith
  -- p, z facts
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  obtain ⟨hz14, hzu, haC, hlamm, hlamp⟩ := rbf52_zp p hp0 hp3
  have hpinv : 1 / p ≤ n := (one_div_le hp0 hn0).2 hp
  have hlp0 : 0 ≤ Real.log (1 / p) := Real.log_nonneg (by rw [le_div_iff₀ hp0]; linarith)
  have hlp : Real.log (1 / p) ≤ lg := by rw [hlg]; exact Real.log_le_log (by positivity) hpinv
  have hz3 : zp p ≤ 3 * lg := by
    have h1' : Real.sqrt (2 * Real.log (1 / p)) ≤ Real.sqrt (2 * lg) :=
      Real.sqrt_le_sqrt (by linarith)
    have h2' : Real.sqrt (2 * lg) ≤ 2 * lg := sqrt_le_self' _ (by linarith)
    linarith
  have hz0 : 0 ≤ zp p := by linarith
  have hapos : 0 < aCoef p := pdf_pos _
  have hΦm : gaussCDF (-zp p) = p := by
    unfold millsLam at hlamm
    rw [pdf_even] at hlamm
    have hc0 := cdf_pos (-zp p)
    rw [div_eq_div_iff hc0.ne' hp0.ne'] at hlamm
    have : gaussPDF (zp p) * p = gaussPDF (zp p) * gaussCDF (-zp p) := by
      rw [hlamm]; rfl
    exact (mul_left_cancel₀ (pdf_pos _).ne' this).symm
  have hΦp : gaussCDF (zp p) = 1 - p := by
    unfold millsLam at hlamp
    have hc0 := cdf_pos (zp p)
    rw [div_eq_div_iff hc0.ne' (by linarith)] at hlamp
    have : gaussPDF (zp p) * (1 - p) = gaussPDF (zp p) * gaussCDF (zp p) := by
      rw [hlamp]; rfl
    exact (mul_left_cancel₀ (pdf_pos _).ne' this).symm
  have hap : aCoef p / p ≤ zp p + 1 := by rw [div_le_iff₀ hp0]; exact haC
  have hℓb : |ℓ| ≤ zp p + 1 := by
    by_cases hE : E
    · rw [hℓE hE, abs_of_pos (by positivity)]; exact hap
    · rw [hℓN hE, abs_neg, abs_of_pos (div_pos hapos (by linarith))]
      exact (div_le_div_of_nonneg_left hapos.le hp0 (by linarith)).trans hap
  -- τ vs z
  have hs : |Real.sqrt d * τ - zp p| ≤ Cc * (1 + Real.log (1 / p)) ^ 3 / d :=
    hCc d (by omega) p hp0 hp3 _ (by rw [sph_prob d τ (by omega)]; exact hτ)
  have hs' : |Real.sqrt d * τ - zp p| ≤ 8 * |Cc| * lg ^ 3 / d := by
    refine hs.trans ?_
    apply div_le_div_of_nonneg_right _ hd0.le
    have h3 : (1 + Real.log (1 / p)) ^ 3 ≤ (2 * lg) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    calc Cc * (1 + Real.log (1 / p)) ^ 3 ≤ |Cc| * (1 + Real.log (1 / p)) ^ 3 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Cc| * (2 * lg) ^ 3 := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = 8 * |Cc| * lg ^ 3 := by ring
  -- ε and geometry
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 10 * Real.sqrt (n * lg) / d := ⟨_, rfl⟩
  rw [← hε] at h1 h2 hc
  have hnl : 1 ≤ (n : ℝ) * lg := one_le_mul_of_one_le_of_one_le hn1 hlg1
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hεl : ε ≤ 10 * lg * n / d := by
    rw [hε]; apply div_le_div_of_nonneg_right _ hd0.le
    have := sqrt_le_self' _ hnl; linarith
  have hnd' : (n : ℝ) / d ≤ 1 / n := by rw [div_le_div_iff₀ hd0 hn0]; linarith
  have hε100 : ε ≤ 1 / 100 := by
    have h3 : 10 * lg * n / d ≤ 10 * lg * (1 / n) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hnd' (by positivity)
    have h4 : 10 * lg * (1 / n) ≤ 1 / 100 := by
      rw [mul_one_div, div_le_iff₀ hn0]; linarith
    linarith
  have hmd' : ((d - v : ℕ) : ℝ) / d = 1 - (v : ℝ) / d := by rw [hmR]; field_simp
  obtain ⟨hκ, hρm, hρ2⟩ := RBPalg.geo d ((d - v : ℕ) : ℝ) ε ρ ρv hd0 hm hmd hε0 hε100 hρ hρv
    (by rw [hmd']; exact h1) (by rw [hmd']; exact h2)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (τ - c) / (ρ * ρv) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = Real.sqrt ((d - v : ℕ) : ℝ) * θ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Real.sqrt d * c := ⟨_, rfl⟩
  have hsd0 : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hd0
  have hsd2 : Real.sqrt (d : ℝ) ^ 2 = d := Real.sq_sqrt hd0.le
  have hpp : 0 < ρ * ρv := mul_pos hρ hρv
  have hTeq : T - (zp p - u) = (Real.sqrt ((d - v : ℕ) : ℝ) / (Real.sqrt d * (ρ * ρv)) - 1) *
      (Real.sqrt d * τ - u) + (Real.sqrt d * τ - zp p) := by
    rw [hT, hθ, hu]; field_simp; ring
  have hu2 : u ^ 2 ≤ 100 * lg / n := by
    have hc2 : c ^ 2 ≤ ε ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    have hε2 : ε ^ 2 = 100 * (n * lg) / d ^ 2 := by
      rw [hε, div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hu, mul_pow, hsd2]
    calc (d : ℝ) * c ^ 2 ≤ d * ε ^ 2 := mul_le_mul_of_nonneg_left hc2 hd0.le
      _ = 100 * lg * (n / d) := by rw [hε2]; field_simp
      _ ≤ 100 * lg * (1 / n) := mul_le_mul_of_nonneg_left hnd' (by positivity)
      _ = 100 * lg / n := by ring
  have hu1 : |u| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    exact hu2.trans (by rw [div_le_one hn0]; linarith)
  have hCcK : 8 * |Cc| * lg ^ 3 ≤ n := by
    have h3 : lg ^ 3 ≤ lg ^ 4 := pow_le_pow_right₀ hlg1 (by norm_num)
    have h4 : 8 * |Cc| ≤ 20 * K₁ := by rw [hK₁]; linarith [abs_nonneg Cc]
    have := mul_le_mul h4 h3 (by positivity) (by positivity)
    linarith
  have hsz1 : |Real.sqrt d * τ - zp p| ≤ 1 :=
    hs'.trans (by rw [div_le_one hd0]; linarith)
  have hsu : |Real.sqrt d * τ - u| ≤ 5 * lg := by
    have e : Real.sqrt d * τ - u = (Real.sqrt d * τ - zp p) + (zp p - u) := by ring
    rw [e]
    have : |zp p - u| ≤ zp p + |u| := by
      have := abs_sub (zp p) u; rw [abs_of_nonneg hz0] at this; exact this
    have := abs_add_le (Real.sqrt d * τ - zp p) (zp p - u)
    linarith
  have hκ' : |Real.sqrt ((d - v : ℕ) : ℝ) / (Real.sqrt d * (ρ * ρv)) - 1| ≤ 244 * lg * n / d := by
    refine hκ.trans ?_
    have e : ((d : ℝ) - ((d - v : ℕ) : ℝ)) / d = (v : ℝ) / d := by rw [hmR]; ring
    rw [e]
    have h3 : (v : ℝ) / d ≤ lg * n / d := by
      apply div_le_div_of_nonneg_right _ hd0.le
      have := mul_le_mul_of_nonneg_right hlg1 hn0.le; linarith
    have e2 : 244 * lg * n / d = 4 * (lg * n / d + 6 * (10 * lg * n / d)) := by ring
    rw [e2]; gcongr
  have hTu : |T - (zp p - u)| ≤ K₁ * lg ^ 3 * n / d := by
    rw [hTeq]
    have h3 : |(Real.sqrt ((d - v : ℕ) : ℝ) / (Real.sqrt d * (ρ * ρv)) - 1) *
        (Real.sqrt d * τ - u)| ≤ (244 * lg * n / d) * (5 * lg) := by
      rw [abs_mul]; exact mul_le_mul hκ' hsu (abs_nonneg _) (by positivity)
    have h4 := abs_add_le ((Real.sqrt ((d - v : ℕ) : ℝ) / (Real.sqrt d * (ρ * ρv)) - 1) *
        (Real.sqrt d * τ - u)) (Real.sqrt d * τ - zp p)
    have h5 : (244 * lg * n / d) * (5 * lg) ≤ 1220 * lg ^ 3 * n / d := by
      have : lg ^ 2 ≤ lg ^ 3 := pow_le_pow_right₀ hlg1 (by norm_num)
      rw [show (244 * lg * n / d) * (5 * lg) = 1220 * lg ^ 2 * n / d by ring]
      gcongr
    have h6 : 8 * |Cc| * lg ^ 3 / d ≤ 8 * |Cc| * lg ^ 3 * n / d := by
      apply div_le_div_of_nonneg_right _ hd0.le
      exact le_mul_of_one_le_right (by positivity) hn1
    have e : K₁ * lg ^ 3 * n / d = 1220 * lg ^ 3 * n / d + 8 * |Cc| * lg ^ 3 * n / d := by
      rw [hK₁]; ring
    linarith
  have hE1 : 5 * lg * (K₁ * lg ^ 3 * n / d) ≤ 1 / 4 := by
    have e : 5 * lg * (K₁ * lg ^ 3 * n / d) = 5 * K₁ * lg ^ 4 * (n / d) := by ring
    rw [e]
    calc 5 * K₁ * lg ^ 4 * (n / d) ≤ 5 * K₁ * lg ^ 4 * (1 / n) :=
          mul_le_mul_of_nonneg_left hnd' (by positivity)
      _ ≤ 1 / 4 := by rw [mul_one_div, div_le_iff₀ hn0]; linarith
  have hU : 5 * lg * |u| ≤ 1 / 4 := by
    by_contra hcon
    push Not at hcon
    have h3 : (1 / 4 : ℝ) ^ 2 < (5 * lg * |u|) ^ 2 := pow_lt_pow_left₀ hcon (by norm_num) two_ne_zero
    have h4 : (5 * lg * |u|) ^ 2 = 25 * lg ^ 2 * u ^ 2 := by rw [mul_pow, sq_abs]; ring
    have h5 : 25 * lg ^ 2 * u ^ 2 ≤ 25 * lg ^ 2 * (100 * lg / n) :=
      mul_le_mul_of_nonneg_left hu2 (by positivity)
    have h6 : 25 * lg ^ 2 * (100 * lg / n) ≤ 1 / 16 := by
      rw [show 25 * lg ^ 2 * (100 * lg / n) = 2500 * lg ^ 3 / n by ring, div_le_iff₀ hn0]
      linarith
    linarith
  have hTz : |T - zp p| ≤ |u| + K₁ * lg ^ 3 * n / d := by
    have : T - zp p = (T - (zp p - u)) - u := by ring
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  have hδ5 : 5 * lg * |T - zp p| ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hTz (by positivity : (0 : ℝ) ≤ 5 * lg)
    linarith
  have hδ : |T - zp p| ≤ 1 / 4 := by
    have h3 : 5 * |T - zp p| ≤ 5 * lg * |T - zp p| := by
      have := mul_le_mul_of_nonneg_right hlg1 (abs_nonneg (T - zp p)); linarith
    linarith
  have he : Ch / ((d - v : ℕ) : ℝ) ≤ p / 4 := by
    have h3 : Ch / ((d - v : ℕ) : ℝ) ≤ Ch / (d / 2) :=
      div_le_div_of_nonneg_left hCh0.le (by positivity) hm
    have h4 : Ch / ((d : ℝ) / 2) ≤ 2 * Ch / n ^ 2 := by
      rw [div_div_eq_mul_div, mul_comm]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hnd
    have h5 : 2 * Ch / (n : ℝ) ^ 2 ≤ 1 / (4 * n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right s3 hn0.le; linarith
    have h6 : 1 / (4 * (n : ℝ)) ≤ p / 4 := by
      rw [show 1 / (4 * (n : ℝ)) = (1 / n) / 4 by field_simp]; linarith
    linarith
  -- truncation level
  obtain ⟨b, hb⟩ : ∃ b, b = 10 * Real.sqrt (ld / d) := ⟨_, rfl⟩
  have hb2 : b ^ 2 = 100 * ld / d := by
    rw [hb, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hb0 : 0 < b := by rw [hb]; exact mul_pos (by norm_num) (Real.sqrt_pos.2 (by positivity))
  have hb1 : b < 1 := by
    have h3 : b ^ 2 < 1 := by rw [hb2, div_lt_one hd0]; linarith
    by_contra hcon; push Not at hcon
    have := one_le_pow₀ (n := 2) hcon; linarith
  have htail : 2 * Real.exp (-((((d - v : ℕ) : ℝ) - 1) * b ^ 2 / 2)) /
      (Real.sqrt (((d - v : ℕ) : ℝ) - 1) * b) ≤ 2 / (d : ℝ) ^ 20 := by
    have hm1 : 2 * (d : ℝ) / 5 ≤ ((d - v : ℕ) : ℝ) - 1 := by linarith
    have hmb : 40 * ld ≤ (((d - v : ℕ) : ℝ) - 1) * b ^ 2 := by
      rw [hb2]
      calc 40 * ld = (2 * (d : ℝ) / 5) * (100 * ld / d) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hm1 (by positivity)
    have hY : 1 ≤ Real.sqrt (((d - v : ℕ) : ℝ) - 1) * b := by
      by_contra hcon; push Not at hcon
      have h0 : 0 ≤ Real.sqrt (((d - v : ℕ) : ℝ) - 1) * b := by positivity
      have h3 : (Real.sqrt (((d - v : ℕ) : ℝ) - 1) * b) ^ 2 < 1 := pow_lt_one₀ h0 hcon two_ne_zero
      rw [mul_pow, Real.sq_sqrt (by linarith)] at h3
      linarith
    have hexp : Real.exp (-((((d - v : ℕ) : ℝ) - 1) * b ^ 2 / 2)) ≤ 1 / (d : ℝ) ^ 20 := by
      have h3 : Real.exp (-((((d - v : ℕ) : ℝ) - 1) * b ^ 2 / 2)) ≤ Real.exp (-(20 * ld)) :=
        Real.exp_le_exp.2 (by linarith)
      have h4 : Real.exp (20 * ld) = (d : ℝ) ^ 20 := by
        rw [show (20 : ℝ) * ld = ((20 : ℕ) : ℝ) * ld by norm_num, Real.exp_nat_mul, hld,
          Real.exp_log hd0]
      rw [Real.exp_neg (20 * ld), h4] at h3
      rwa [one_div]
    calc 2 * Real.exp (-((((d - v : ℕ) : ℝ) - 1) * b ^ 2 / 2)) /
          (Real.sqrt (((d - v : ℕ) : ℝ) - 1) * b)
        ≤ 2 * Real.exp (-((((d - v : ℕ) : ℝ) - 1) * b ^ 2 / 2)) :=
          div_le_self (by positivity) hY
      _ ≤ 2 * (1 / (d : ℝ) ^ 20) := by linarith
      _ = 2 / (d : ℝ) ^ 20 := by ring
  rw [← hld, ← hb]
  by_cases hE : E
  · -- edge case
    have hA : {x : ℝ | τ ≤ c + x * ρ * ρv ↔ E} = Ici θ := by
      ext x
      simp only [mem_ofPred_eq, mem_Ici, iff_true_intro hE, iff_true]
      rw [hθ, div_le_iff₀ hpp]
      constructor <;> intro h <;> linarith
    have hℓv : ℓ = millsLam (-zp p) := by rw [hℓE hE, hlamm]
    have hLℓ : |millsLam (-T) - ℓ| ≤ |T - zp p| := by
      rw [hℓv]
      have := rbf52_lam_lip (-T) (-zp p)
      rwa [show -T - -zp p = -(T - zp p) by ring, abs_neg] at this
    have hLT : |millsLam (-T) - ℓ - ℓ * (zp p - ℓ) * (zp p - T)| ≤
        10 * (1 + zp p + |T|) ^ 3 * (T - zp p) ^ 2 := by
      obtain ⟨-, -, h3⟩ := rbt_flam (-zp p) (-T)
      rw [hℓv]
      rw [abs_neg (zp p), abs_of_nonneg hz0, abs_neg T, show (-T - -zp p) ^ 2 = (T - zp p) ^ 2 by ring]
        at h3
      have e4 : millsLam (-T) - millsLam (-zp p) - millsLam (-zp p) * (zp p - millsLam (-zp p)) * (zp p - T)
          = millsLam (-T) - millsLam (-zp p) +
            millsLam (-zp p) * (millsLam (-zp p) + -zp p) * (-T - -zp p) := by ring
      rw [e4]; exact h3
    have hLb : |millsLam (-T)| ≤ zp p + 2 := by
      have := abs_sub_abs_le_abs_sub (millsLam (-T)) ℓ; linarith
    have hD : p / 2 ≤ gaussCDF (-T) := by
      have h := (lemma_4_1 (-T) (T - zp p)).1
      rw [show -T + (T - zp p) = -zp p by ring, hΦm] at h
      have hx : millsLam (-T) * (T - zp p) ≤ 1 / 2 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        have h3 : |millsLam (-T)| * |T - zp p| ≤ (zp p + 2) * |T - zp p| :=
          mul_le_mul_of_nonneg_right hLb (abs_nonneg _)
        have h4 : (zp p + 2) * |T - zp p| ≤ 5 * lg * |T - zp p| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        linarith
      have h5 := exp_le_two _ hx
      have h6 := cdf_pos (-T)
      have h7 : gaussCDF (-T) * Real.exp (millsLam (-T) * (T - zp p)) ≤ gaussCDF (-T) * 2 :=
        mul_le_mul_of_nonneg_left h5 h6.le
      linarith
    obtain ⟨a1, a2, a3, a4, -, -, -, -⟩ := hCh (d - v) hm3 θ T hT
    have hDL : gaussCDF (-T) * millsLam (-T) = gaussPDF T := by
      unfold millsLam; rw [pdf_even]; field_simp [(cdf_pos (-T)).ne']
    have hfin := RBPfin.finish Ch K₁ hCh0.le hK₁0 (d - v) hm3 lg n d p (zp p) ℓ (millsLam (-T)) T u c
      ρ ε (gaussCDF (-T)) b (Ici θ) hlg1 hn1 hdn hm hmd hp hD hz0 hz3 hℓb hLℓ hLT hu hc hε hTu hδ
      (he.trans (by linarith)) hρ.le hρ1 hρm hρ2 hb0 hb1 htail a1
      (by rw [hDL, div_div]; exact a2)
      (by
        rw [show gaussCDF (-T) * (1 + T * millsLam (-T)) = gaussCDF (-T) + T * gaussPDF T by
          rw [← hDL]; ring, div_div, ← sq]; exact a3)
      (by
        rw [show gaussCDF (-T) * (3 + (T ^ 3 + 3 * T) * millsLam (-T)) =
          3 * gaussCDF (-T) + (T ^ 3 + 3 * T) * gaussPDF T by rw [← hDL]; ring, div_div,
          ← pow_succ']; exact a4)
    rw [hA]; exact hfin
  · -- non-edge case
    have hA : {x : ℝ | τ ≤ c + x * ρ * ρv ↔ E} = Iio θ := by
      ext x
      simp only [mem_ofPred_eq, mem_Iio, iff_false_intro hE, iff_false, not_le]
      rw [hθ, lt_div_iff₀ hpp]
      constructor <;> intro h <;> linarith
    have hℓv : ℓ = -millsLam (zp p) := by rw [hℓN hE, hlamp]
    have hLℓ : |-millsLam T - ℓ| ≤ |T - zp p| := by
      rw [hℓv, show -millsLam T - -millsLam (zp p) = -(millsLam T - millsLam (zp p)) by ring, abs_neg]
      exact rbf52_lam_lip T (zp p)
    have hLT : |-millsLam T - ℓ - ℓ * (zp p - ℓ) * (zp p - T)| ≤
        10 * (1 + zp p + |T|) ^ 3 * (T - zp p) ^ 2 := by
      obtain ⟨-, -, h3⟩ := rbt_flam (zp p) T
      rw [hℓv]
      rw [abs_of_nonneg hz0] at h3
      have e4 : -millsLam T - -millsLam (zp p) - -millsLam (zp p) * (zp p - -millsLam (zp p)) * (zp p - T)
          = -(millsLam T - millsLam (zp p) +
            millsLam (zp p) * (millsLam (zp p) + zp p) * (T - zp p)) := by ring
      rw [e4, abs_neg]; exact h3
    have hLb : |millsLam T| ≤ zp p + 2 := by
      have := abs_sub_abs_le_abs_sub (-millsLam T) ℓ; rw [abs_neg] at this; linarith
    have hD : p / 2 ≤ gaussCDF T := by
      have h := (lemma_4_1 T (zp p - T)).1
      rw [show T + (zp p - T) = zp p by ring, hΦp] at h
      have hx : millsLam T * (zp p - T) ≤ 1 / 2 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_sub_comm]
        have h3 : |millsLam T| * |T - zp p| ≤ (zp p + 2) * |T - zp p| :=
          mul_le_mul_of_nonneg_right hLb (abs_nonneg _)
        have h4 : (zp p + 2) * |T - zp p| ≤ 5 * lg * |T - zp p| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        linarith
      have h5 := exp_le_two _ hx
      have h6 := cdf_pos T
      have h7 : gaussCDF T * Real.exp (millsLam T * (zp p - T)) ≤ gaussCDF T * 2 :=
        mul_le_mul_of_nonneg_left h5 h6.le
      linarith
    obtain ⟨-, -, -, -, a1, a2, a3, a4⟩ := hCh (d - v) hm3 θ T hT
    have hDL : gaussCDF T * -millsLam T = -gaussPDF T := by
      unfold millsLam; field_simp [(cdf_pos T).ne']
    have hfin := RBPfin.finish Ch K₁ hCh0.le hK₁0 (d - v) hm3 lg n d p (zp p) ℓ (-millsLam T) T u c
      ρ ε (gaussCDF T) b (Iio θ) hlg1 hn1 hdn hm hmd hp hD hz0 hz3 hℓb hLℓ hLT hu hc hε hTu hδ
      (he.trans (by linarith)) hρ.le hρ1 hρm hρ2 hb0 hb1 htail a1
      (by rw [hDL, neg_div, sub_neg_eq_add, div_div]; exact a2)
      (by
        rw [show gaussCDF T * (1 + T * -millsLam T) = gaussCDF T - T * gaussPDF T by
          rw [mul_add, mul_one, mul_left_comm, hDL]; ring, div_div, ← sq]; exact a3)
      (by
        rw [show gaussCDF T * (3 + (T ^ 3 + 3 * T) * -millsLam T) =
          3 * gaussCDF T - (T ^ 3 + 3 * T) * gaussPDF T by
            rw [mul_add, mul_left_comm, hDL]; ring, div_div, ← pow_succ']; exact a4)
    rw [hA]; exact hfin
