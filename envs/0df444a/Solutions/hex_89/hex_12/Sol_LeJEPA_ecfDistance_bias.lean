-- Prove2me | solution 1 for LeJEPA.ecfDistance_bias
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-03T21:58:10.125644+00:00
-- url     : https://prove2.me/submissions/9c1ad198-fa93-4d9e-a63f-1bcd1ae872cf

import Mathlib
import Definitions.hex_48.hex_7c.Def_LeJEPA_Basic

open MeasureTheory Matrix Filter Topology
open scoped ENNReal InnerProductSpace

open LeJEPA

namespace LeJEPAAux

open Complex in
/-- Pointwise (in `t`) bias identity for the empirical characteristic function. -/
theorem pointwise (P : Measure ℝ) [IsProbabilityMeasure P] (N : ℕ) (hN : 0 < N) (t g : ℝ) :
    ∫ z, ‖empCF z t - (g : ℂ)‖ ^ 2 ∂(Measure.pi fun _ : Fin N => P) =
      ‖charFun P t - (g : ℂ)‖ ^ 2 + (1 / (N : ℝ)) * (1 - ‖charFun P t‖ ^ 2) := by
  classical
  set π : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N => P with hπ
  set φ : ℂ := charFun P t with hφdef
  let e : ℝ → ℂ := fun x => cexp (I * (t : ℂ) * (x : ℂ))
  have he_cont : Continuous e := by fun_prop
  have he_norm : ∀ x, ‖e x‖ = 1 := by
    intro x
    have : I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * I := by push_cast; ring
    simp only [e, this, Complex.norm_exp_ofReal_mul_I]
  have he_int : ∫ x, e x ∂P = φ := by
    rw [hφdef, charFun_apply_real]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [e]; congr 1; ring
  have he_conj_int : ∫ x, (starRingEnd ℂ) (e x) ∂P = (starRingEnd ℂ) φ := by
    rw [integral_conj, he_int]
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  -- integrability helper
  have hint : ∀ F : (Fin N → ℝ) → ℂ, Continuous F → ∀ C : ℝ, (∀ z, ‖F z‖ ≤ C) → Integrable F π :=
    fun F hF C hC => Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall hC)
  let S : (Fin N → ℝ) → ℂ := fun z => ∑ j, e (z j)
  have hS_cont : Continuous S := by fun_prop
  have hS_norm : ∀ z, ‖S z‖ ≤ N := by
    intro z
    refine (norm_sum_le _ _).trans ?_
    simp [he_norm]
  -- single coordinate
  have h1 : ∀ j : Fin N, ∫ z, e (z j) ∂π = φ := by
    intro j
    have hmp := measurePreserving_eval (fun _ : Fin N => P) j
    rw [← he_int, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable he_cont.aestronglyMeasurable]
  -- two coordinates
  have h2 : ∀ j k : Fin N, ∫ z, e (z j) * (starRingEnd ℂ) (e (z k)) ∂π =
      φ * (starRingEnd ℂ) φ + if j = k then 1 - φ * (starRingEnd ℂ) φ else 0 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      have : ∀ z : Fin N → ℝ, e (z j) * (starRingEnd ℂ) (e (z j)) = 1 := by
        intro z
        rw [Complex.mul_conj', he_norm]; simp
      simp [this]
    · let F : Fin N → ℝ → ℂ := fun i =>
        if i = j then e else if i = k then fun x => (starRingEnd ℂ) (e x) else fun _ => 1
      have hprod : ∀ z : Fin N → ℝ, ∏ i, F i (z i) = e (z j) * (starRingEnd ℂ) (e (z k)) := by
        intro z
        rw [Fintype.prod_eq_mul j k hjk]
        · simp [F, Ne.symm hjk]
        · rintro i ⟨hij, hik⟩
          simp [F, hij, hik]
      have := integral_fintype_prod_eq_prod (𝕜 := ℂ) (μ := fun _ : Fin N => P) F
      simp_rw [hprod] at this
      rw [this, Fintype.prod_eq_mul j k hjk]
      · simp [F, Ne.symm hjk, he_int, he_conj_int, hjk]
      · rintro i ⟨hij, hik⟩
        simp [F, hij, hik]
  have hS_int : ∫ z, S z ∂π = N * φ := by
    simp only [S]
    rw [integral_finsetSum _ (fun j _ => hint _ (by fun_prop) 1 (fun z => (he_norm _).le))]
    simp [h1]
  have hSc_int : ∫ z, (starRingEnd ℂ) (S z) ∂π = N * (starRingEnd ℂ) φ := by
    rw [integral_conj, hS_int]; simp
  have hSS_int : ∫ z, S z * (starRingEnd ℂ) (S z) ∂π =
      (N : ℂ) ^ 2 * (φ * (starRingEnd ℂ) φ) + N * (1 - φ * (starRingEnd ℂ) φ) := by
    have hrew : ∀ z, S z * (starRingEnd ℂ) (S z) = ∑ j, ∑ k, e (z j) * (starRingEnd ℂ) (e (z k)) := by
      intro z
      simp only [S, map_sum, Finset.sum_mul_sum]
    simp_rw [hrew]
    have hjk_int : ∀ j k : Fin N, Integrable (fun z : Fin N → ℝ => e (z j) * (starRingEnd ℂ) (e (z k))) π := by
      intro j k
      refine hint _ (by fun_prop) 1 (fun z => ?_)
      rw [norm_mul, RCLike.norm_conj, he_norm, he_norm, mul_one]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hjk_int j k))]
    simp_rw [integral_finsetSum _ (fun k _ => hjk_int _ k), h2]
    simp [Finset.sum_add_distrib]
    ring
  -- complex identity
  have hC : ∫ z, (empCF z t - (g : ℂ)) * (starRingEnd ℂ) (empCF z t - (g : ℂ)) ∂π =
      (φ - g) * ((starRingEnd ℂ) φ - g) + (1 / (N : ℂ)) * (1 - φ * (starRingEnd ℂ) φ) := by
    have hrew : ∀ z : Fin N → ℝ, (empCF z t - (g : ℂ)) * (starRingEnd ℂ) (empCF z t - (g : ℂ)) =
        (1 / (N : ℂ)) ^ 2 * (S z * (starRingEnd ℂ) (S z)) - (g / N : ℂ) * (starRingEnd ℂ) (S z)
          - (g / N : ℂ) * S z + (g : ℂ) ^ 2 := by
      intro z
      have : empCF z t = (1 / (N : ℂ)) * S z := rfl
      rw [this]
      simp only [map_sub, map_mul, map_div₀, map_one, map_natCast, Complex.conj_ofReal]
      ring
    simp_rw [hrew]
    have i1 : Integrable (fun z => S z * (starRingEnd ℂ) (S z)) π := by
      refine hint _ (by fun_prop) ((N : ℝ) * N) (fun z => ?_)
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hS_norm z) (hS_norm z) (norm_nonneg _) (Nat.cast_nonneg _)
    have i2 : Integrable (fun z => (starRingEnd ℂ) (S z)) π :=
      hint _ (by fun_prop) N (fun z => by rw [RCLike.norm_conj]; exact hS_norm z)
    have i3 : Integrable S π := hint _ hS_cont N hS_norm
    have j2 : Integrable (fun z => (1 / (N : ℂ)) ^ 2 * (S z * (starRingEnd ℂ) (S z))
        - (g / N : ℂ) * (starRingEnd ℂ) (S z)) π := (i1.const_mul _).sub (i2.const_mul _)
    have j1 : Integrable (fun z => (1 / (N : ℂ)) ^ 2 * (S z * (starRingEnd ℂ) (S z))
        - (g / N : ℂ) * (starRingEnd ℂ) (S z) - (g / N : ℂ) * S z) π := j2.sub (i3.const_mul _)
    rw [integral_add j1 (integrable_const _), integral_sub j2 (i3.const_mul _),
      integral_sub (i1.const_mul _) (i2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hSS_int, hSc_int, hS_int]
    simp only [integral_const, probReal_univ, one_smul]
    field_simp
    ring
  -- back to reals
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hl : ∀ z : Fin N → ℝ, ((‖empCF z t - (g : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      (empCF z t - (g : ℂ)) * (starRingEnd ℂ) (empCF z t - (g : ℂ)) := by
    intro z; rw [Complex.mul_conj']; push_cast; rfl
  simp_rw [hl]
  rw [hC]
  push_cast
  rw [← Complex.mul_conj' φ, ← Complex.mul_conj' (φ - g)]
  simp only [map_sub, Complex.conj_ofReal]

end LeJEPAAux

theorem solution (P : Measure ℝ) [IsProbabilityMeasure P] (N : ℕ) (hN : 0 < N) (s : ℝ) (hs : 0 < s) :
    ∫ z, ecfDistance s z ∂(Measure.pi fun _ : Fin N => P) =
      cfDistance s P + (1 / (N : ℝ)) * ∫ t : ℝ, Real.exp (-(s ^ 2 * t ^ 2)) * (1 - ‖charFun P t‖ ^ 2) := by
  set π : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N => P with hπ
  let w : ℝ → ℝ := fun t => Real.exp (-(s ^ 2 * t ^ 2))
  have hw : Integrable w := by
    have := integrable_exp_neg_mul_sq (b := s ^ 2) (by positivity)
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp [w, neg_mul]
  have hw0 : ∀ t, 0 ≤ w t := fun t => (Real.exp_pos _).le
  have hG : ∀ t : ℝ, ‖stdGaussCF t‖ ≤ 1 := by
    intro t
    simp only [stdGaussCF, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by have := sq_nonneg t; linarith)
  have hE : ∀ (z : Fin N → ℝ) (t : ℝ), ‖empCF z t‖ ≤ 1 := by
    intro z t
    simp only [empCF, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_mul_eq_mul_div, one_mul, div_le_one hNpos]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j : Fin N, ‖Complex.exp (Complex.I * (t : ℂ) * (z j : ℂ))‖ = 1 := by
      intro j
      have : Complex.I * (t : ℂ) * (z j : ℂ) = ((t * z j : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    simp [this]
  have hsq4 : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a - b‖ ^ 2 ≤ 4 := by
    intro a b ha hb
    have h := norm_sub_le a b
    have h0 := norm_nonneg (a - b)
    nlinarith
  -- Fubini
  have hfub : Integrable (Function.uncurry fun (z : Fin N → ℝ) (t : ℝ) =>
      w t * ‖empCF z t - stdGaussCF t‖ ^ 2) (π.prod volume) := by
    refine Integrable.mono' ((hw.const_mul 4).comp_snd π) ?_ (Eventually.of_forall fun p => ?_)
    · apply Continuous.aestronglyMeasurable
      simp only [w, empCF, stdGaussCF]
      fun_prop
    · simp only [Function.uncurry]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw0 _),
        abs_of_nonneg (by positivity), mul_comm 4]
      exact mul_le_mul_of_nonneg_left (hsq4 _ _ (hE _ _) (hG _)) (hw0 _)
  have hcont1 : Continuous fun t : ℝ => ‖charFun P t - stdGaussCF t‖ ^ 2 := by
    have := continuous_charFun (μ := P)
    simp only [stdGaussCF]
    fun_prop
  have hcont2 : Continuous fun t : ℝ => 1 - ‖charFun P t‖ ^ 2 := by
    have := continuous_charFun (μ := P)
    fun_prop
  have hI1 : Integrable fun t : ℝ => w t * ‖charFun P t - stdGaussCF t‖ ^ 2 := by
    refine Integrable.mono' (hw.const_mul 4) ?_ (Eventually.of_forall fun t => ?_)
    · exact ((by simp only [w]; fun_prop : Continuous w).mul hcont1).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw0 _),
        abs_of_nonneg (by positivity), mul_comm 4]
      exact mul_le_mul_of_nonneg_left (hsq4 _ _ (norm_charFun_le_one t) (hG _)) (hw0 _)
  have hI2 : Integrable fun t : ℝ => w t * (1 - ‖charFun P t‖ ^ 2) := by
    refine Integrable.mono' (hw.const_mul 1) ?_ (Eventually.of_forall fun t => ?_)
    · exact ((by simp only [w]; fun_prop : Continuous w).mul hcont2).aestronglyMeasurable
    · have h1 := norm_charFun_le_one (μ := P) t
      have h0 := norm_nonneg (charFun P t)
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hw0 _)]
      rw [mul_comm 1]
      refine mul_le_mul_of_nonneg_left ?_ (hw0 _)
      rw [abs_le]; constructor <;> nlinarith
  calc ∫ z, ecfDistance s z ∂π
      = ∫ z, (∫ t, w t * ‖empCF z t - stdGaussCF t‖ ^ 2) ∂π := rfl
    _ = ∫ t, (∫ z, w t * ‖empCF z t - stdGaussCF t‖ ^ 2 ∂π) := integral_integral_swap hfub
    _ = ∫ t, (w t * ‖charFun P t - stdGaussCF t‖ ^ 2
          + (1 / (N : ℝ)) * (w t * (1 - ‖charFun P t‖ ^ 2))) := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only
        rw [integral_const_mul]
        have := LeJEPAAux.pointwise P N hN t (Real.exp (-(t ^ 2) / 2))
        simp only [stdGaussCF]
        rw [this]
        ring
    _ = cfDistance s P + (1 / (N : ℝ)) * ∫ t : ℝ, Real.exp (-(s ^ 2 * t ^ 2)) * (1 - ‖charFun P t‖ ^ 2) := by
        rw [integral_add hI1 (hI2.const_mul _), integral_const_mul]
        rfl
