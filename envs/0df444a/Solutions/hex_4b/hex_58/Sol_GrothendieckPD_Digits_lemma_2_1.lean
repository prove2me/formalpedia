-- Prove2me | solution 1 for GrothendieckPD.Digits.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T16:46:12.331307+00:00
-- url     : https://prove2.me/submissions/86ba52c7-e2d5-42e4-b0bb-74398c28c5bd

import Mathlib
import Definitions.hex_84.hex_2f.Def_GrothendieckPD_Digits_FiniteGames
import Theorems.hex_bc.hex_3c.Thm_GrothendieckLB_Supplement_grothendieck_bound_of_rounded_correlation
import Theorems.hex_05.hex_39.Thm_GrothendieckConstant_grothendieckConst_bounds
import Theorems.hex_0e.hex_40.Thm_GrothendieckPD_Digits_lemma_2_5_coeff_l1
import Theorems.hex_1a.hex_29.Thm_GrothendieckPD_Digits_lemma_2_5_coeff_integrable
import Theorems.hex_6e.hex_1a.Thm_GrothendieckPD_Digits_lemma_2_5_scheme_l1

open MeasureTheory ProbabilityTheory GrothendieckPD.Digits
open scoped BigOperators InnerProductSpace

namespace Lemma25Parseval

noncomputable abbrev gamma1 : Measure ℝ := gaussianReal 0 1

lemma integral_gamma1 (f : ℝ → ℝ) :
    ∫ x, f x ∂gamma1 = ∫ x, gaussianPDFReal 0 1 x * f x := by
  simpa [gamma1, smul_eq_mul] using
    integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) (hv := by norm_num) (f := f)

lemma gaussianPDFReal_std (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  unfold gaussianPDFReal
  simp [neg_div]

lemma derivative_hermite (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      ((n + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite n := by
  induction n with
  | zero => simp [Polynomial.hermite_zero]
  | succ n ih =>
    rw [Polynomial.hermite_succ (n + 1), ih]
    simp only [map_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.derivative_natCast, zero_mul, zero_add, ih]
    rw [Polynomial.hermite_succ n]
    push_cast; ring

lemma hasDerivAt_hermite_exp (n : ℕ) (x : ℝ) :
    HasDerivAt
      (fun y => -Polynomial.aeval y (Polynomial.hermite n) * Real.exp (-(y ^ 2 / 2)))
      (Polynomial.aeval x (Polynomial.hermite (n + 1)) * Real.exp (-(x ^ 2 / 2))) x := by
  have h1 : HasDerivAt (fun y => Polynomial.aeval y (Polynomial.hermite n))
      (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n))) x := by
    have := Polynomial.hasDerivAt_aeval (Polynomial.hermite n) x
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using this
  have h2 : HasDerivAt (fun y => Real.exp (-(y ^ 2 / 2)))
      (-x * Real.exp (-(x ^ 2 / 2))) x := by
    have hpoly : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
      have h := ((hasDerivAt_pow 2 x).div_const 2).fun_neg
      have hval : -(((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) = -x := by push_cast; ring
      rwa [hval] at h
    simpa [mul_comm] using hpoly.exp
  have hval : -(Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n))) * Real.exp (-(x ^ 2 / 2)) +
      -(Polynomial.aeval x (Polynomial.hermite n)) * (-x * Real.exp (-(x ^ 2 / 2))) =
      Polynomial.aeval x (Polynomial.hermite (n + 1)) * Real.exp (-(x ^ 2 / 2)) := by
    rw [Polynomial.hermite_succ]
    simp only [map_sub, map_mul, Polynomial.aeval_X]; ring
  rw [← hval]
  exact h1.fun_neg.fun_mul h2

lemma integrable_pow_mul_exp_neg_sq (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) := by
  have hIoi : IntegrableOn (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) (Set.Ioi 0) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq ha (s := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
    refine h.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [abs_of_pos (Set.mem_Ioi.mp hx), Real.rpow_natCast]
  have hIic : IntegrableOn (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) (Set.Iic 0) := by
    have hneg : IntegrableOn (fun x : ℝ => |-x| ^ k * Real.exp (-a * (-x) ^ 2)) (Set.Ici 0) := by
      have h1 : IntegrableOn (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) (Set.Ici 0) :=
        (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi
      refine h1.congr_fun (fun x _ => ?_) measurableSet_Ici
      simp [abs_neg]
    have hcomp := hneg.comp_neg
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by ext x; simp
    simpa [hpre] using hcomp
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

lemma integrable_poly_mul_exp (p : Polynomial ℝ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => p.eval x * Real.exp (-a * x ^ 2)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr (ae_of_all _ fun x => ?_)
    simp [Polynomial.eval_add, add_mul]
  | monomial n c =>
    have h1 : Integrable (fun x : ℝ => |x| ^ n * Real.exp (-a * x ^ 2)) :=
      integrable_pow_mul_exp_neg_sq a ha n
    refine (h1.const_mul |c|).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((Polynomial.continuous _).mul (by fun_prop)).aestronglyMeasurable
    · simp only [Polynomial.eval_monomial, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos _)]
      ring_nf; exact le_rfl

lemma integrable_hermite_exp (n : ℕ) :
    Integrable (fun x : ℝ => Polynomial.aeval x (Polynomial.hermite n) * Real.exp (-(x ^ 2 / 2))) := by
  have h := integrable_poly_mul_exp ((Polynomial.hermite n).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp [Polynomial.aeval_def, Polynomial.eval_map, div_eq_mul_inv, mul_comm]

lemma integrable_psi_mul_psi_pdf (m n : ℕ) :
    Integrable (fun x : ℝ => psi m x * psi n x * gaussianPDFReal 0 1 x) := by
  have h := (integrable_poly_mul_exp
    ((Polynomial.hermite m).map (Int.castRingHom ℝ) * (Polynomial.hermite n).map (Int.castRingHom ℝ))
    (1 / 2) (by norm_num)).const_mul
    ((Real.sqrt (m.factorial : ℝ))⁻¹ * (Real.sqrt (n.factorial : ℝ))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [psi, gaussianPDFReal_std, Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map]
  have hmap : Int.castRingHom ℝ = algebraMap ℤ ℝ := rfl
  rw [hmap]; ring_nf

lemma integral_hermite_eq_zero (n : ℕ) (hn : 1 ≤ n) :
    ∫ x, Polynomial.aeval x (Polynomial.hermite n) ∂gamma1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [integral_gamma1]
  have hint : Integrable (fun x : ℝ => -Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2))) :=
    (integrable_hermite_exp k).neg.congr (ae_of_all _ fun x => by simp [Pi.neg_apply])
  have h0 : ∫ x, Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2)) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (hasDerivAt_hermite_exp k) (integrable_hermite_exp (k + 1)) hint
  calc
    ∫ x, gaussianPDFReal 0 1 x * Polynomial.aeval x (Polynomial.hermite (k + 1))
        = (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ x, Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2)) := by
          rw [← integral_const_mul]; congr 1; ext x; rw [gaussianPDFReal_std]; ring
    _ = 0 := by rw [h0, mul_zero]

lemma integral_poly_mul_hermite_succ (p : Polynomial ℝ) (k : ℕ) :
    ∫ x, p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) ∂gamma1 =
      ∫ x, (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k) ∂gamma1 := by
  rw [integral_gamma1, integral_gamma1]
  suffices h : ∫ x, (p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) -
      (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k)) *
      Real.exp (-(x ^ 2 / 2)) = 0 by
    have h1 : Integrable (fun x => p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) *
        Real.exp (-(x ^ 2 / 2))) := by
      have := integrable_poly_mul_exp (p * (Polynomial.hermite (k + 1)).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)
      refine this.congr (ae_of_all _ fun x => ?_)
      simp [Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map, div_eq_mul_inv, mul_comm]
    have h2 : Integrable (fun x => (Polynomial.derivative p).eval x *
        Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2))) := by
      have := integrable_poly_mul_exp (Polynomial.derivative p * (Polynomial.hermite k).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)
      refine this.congr (ae_of_all _ fun x => ?_)
      simp [Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map, div_eq_mul_inv, mul_comm]
    have hsub : ∫ x, p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) *
        Real.exp (-(x ^ 2 / 2)) =
        ∫ x, (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k) *
        Real.exp (-(x ^ 2 / 2)) := by
      have h' := integral_sub h1 h2
      have h'' : ∫ x, (p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2)) -
          (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2))) = 0 := by
        simpa [sub_mul] using h
      linarith
    calc
      ∫ x, gaussianPDFReal 0 1 x * (p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)))
          = (Real.sqrt (2 * Real.pi))⁻¹ *
              ∫ x, p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2)) := by
            rw [← integral_const_mul]; congr 1; ext x; rw [gaussianPDFReal_std]; ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ x, (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2)) := by
            rw [hsub]
      _ = ∫ x, gaussianPDFReal 0 1 x * ((Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k)) := by
            rw [← integral_const_mul]; congr 1; ext x; rw [gaussianPDFReal_std]; ring
  refine integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun x => p.eval x * (-Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2)))) ?_ ?_ ?_
  · intro x
    have hA : HasDerivAt (fun y => p.eval y) ((Polynomial.derivative p).eval x) x := p.hasDerivAt x
    have hB := hasDerivAt_hermite_exp k x
    have hval : (Polynomial.derivative p).eval x *
        (-Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2))) +
        p.eval x * (Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2))) =
        (p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) -
          (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k)) *
          Real.exp (-(x ^ 2 / 2)) := by ring
    rw [← hval]
    exact hA.fun_mul hB
  · have := integrable_poly_mul_exp
      (p * (Polynomial.hermite (k + 1)).map (Int.castRingHom ℝ) -
        Polynomial.derivative p * (Polynomial.hermite k).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map,
      div_eq_mul_inv, mul_comm]
  · have := (integrable_poly_mul_exp
      (p * (Polynomial.hermite k).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)).neg
    refine this.congr (ae_of_all _ fun x => ?_)
    have hmap : Int.castRingHom ℝ = algebraMap ℤ ℝ := rfl
    simp only [Pi.neg_apply, Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map,
      hmap, neg_mul, mul_neg]
    ring_nf

lemma integral_hermite_mul_hermite (m n : ℕ) :
    ∫ x, Polynomial.aeval x (Polynomial.hermite m) *
      Polynomial.aeval x (Polynomial.hermite n) ∂gamma1 =
      if m = n then (m.factorial : ℝ) else 0 := by
  induction n generalizing m with
  | zero =>
    simp only [Polynomial.hermite_zero, map_one, mul_one]
    cases m with
    | zero => simp [Polynomial.hermite_zero, gamma1]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact integral_hermite_eq_zero (m + 1) (by omega)
  | succ n ih =>
    have hstep := integral_poly_mul_hermite_succ ((Polynomial.hermite m).map (Int.castRingHom ℝ)) n
    have hcast : ∀ (r : ℕ) (x : ℝ), ((Polynomial.hermite r).map (Int.castRingHom ℝ)).eval x =
        Polynomial.aeval x (Polynomial.hermite r) := fun r x => by
      simp [Polynomial.aeval_def, Polynomial.eval_map]
    simp_rw [hcast m] at hstep
    rw [hstep]
    cases m with
    | zero => simp [Polynomial.hermite_zero]
    | succ m =>
      have hder : Polynomial.derivative ((Polynomial.hermite (m + 1)).map (Int.castRingHom ℝ)) =
          Polynomial.C ((m + 1 : ℕ) : ℝ) * (Polynomial.hermite m).map (Int.castRingHom ℝ) := by
        rw [Polynomial.derivative_map, derivative_hermite, Polynomial.map_mul, Polynomial.map_natCast,
          Polynomial.C_eq_natCast]
      rw [hder]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, hcast m, mul_assoc]
      rw [integral_const_mul, ih m]
      by_cases hmn : m = n
      · subst hmn; simp [Nat.factorial_succ]
      · simp [hmn]

lemma integral_psi_mul_psi_pdf (m n : ℕ) :
    ∫ x, psi m x * psi n x * gaussianPDFReal 0 1 x = if m = n then 1 else 0 := by
  have h1 : ∫ x, psi m x * psi n x * gaussianPDFReal 0 1 x =
      ∫ x, psi m x * psi n x ∂gamma1 := by
    rw [integral_gamma1]; congr 1; ext x; ring
  rw [h1]
  unfold psi
  have h : (fun x => Polynomial.aeval x (Polynomial.hermite m) / Real.sqrt (m.factorial : ℝ) *
      (Polynomial.aeval x (Polynomial.hermite n) / Real.sqrt (n.factorial : ℝ))) =
      fun x => (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))⁻¹ *
        (Polynomial.aeval x (Polynomial.hermite m) * Polynomial.aeval x (Polynomial.hermite n)) := by
    ext x; ring
  rw [h, integral_const_mul, integral_hermite_mul_hermite]
  split_ifs with hmn
  · subst hmn
    rw [Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  · simp

noncomputable def psiVec {n : ℕ} (α : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, psi (α i) (x i)

noncomputable def hhat {n : ℕ} (f : (Fin n → ℝ) → ℝ) (α : Fin n → ℕ) : ℝ :=
  GrothendieckLB.gaussExp fun x => f x * psiVec α x

lemma measurable_psiVec {n : ℕ} (α : Fin n → ℕ) : Measurable (psiVec α) := by
  unfold psiVec psi
  refine Finset.measurable_prod _ fun i _ => ?_
  exact ((Polynomial.continuous_aeval _).measurable.div_const _).comp (measurable_pi_apply i)

lemma measurable_pdfProd (n : ℕ) :
    Measurable (fun x : Fin n → ℝ => ∏ i, gaussianPDFReal 0 1 (x i)) :=
  Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)

lemma pdfProd_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ ∏ i, gaussianPDFReal 0 1 (x i) :=
  Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)

lemma gaussMeasure_eq_withDensity (n : ℕ) :
    gaussMeasure n = volume.withDensity (fun x : Fin n → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  unfold gaussMeasure
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : Fin n → ℝ,
      (Set.univ.pi s).indicator (fun y => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (y i))) x =
        ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i0, hi0⟩ := hx
      have h0 : (∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i0) (Set.indicator_of_notMem hi0 _)
      rw [h0, ENNReal.ofReal_zero]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind]
  have hint_prod : Integrable (fun x : Fin n → ℝ => ∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) :=
    Integrable.fin_nat_prod (f := fun i t => (s i).indicator (gaussianPDFReal 0 1) t)
      (μ := fun _ => (volume : Measure ℝ)) fun i =>
      (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hnn_prod : 0 ≤ᵐ[volume] (fun x : Fin n → ℝ => ∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) :=
    ae_of_all _ fun x => Finset.prod_nonneg fun i _ =>
      Set.indicator_nonneg (fun t _ => gaussianPDFReal_nonneg 0 1 t) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod hnn_prod,
    integral_fin_nat_prod_volume_eq_prod (f := fun i t => (s i).indicator (gaussianPDFReal 0 1) t),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun t =>
      Set.indicator_nonneg (fun u _ => gaussianPDFReal_nonneg 0 1 u) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal ((integrable_gaussianPDFReal 0 1).indicator (hs i))
    (ae_of_all _ fun t => Set.indicator_nonneg (fun u _ => gaussianPDFReal_nonneg 0 1 u) _)]
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num), withDensity_apply _ (hs i),
    ← lintegral_indicator (hs i)]
  congr 1; ext t
  by_cases ht : t ∈ s i
  · simp [ht, gaussianPDF_def]
  · simp [ht]

lemma integral_gaussMeasure_eq_gaussExp {n : ℕ} (F : (Fin n → ℝ) → ℝ) :
    ∫ x, F x ∂gaussMeasure n = GrothendieckLB.gaussExp F := by
  rw [gaussMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_pdfProd n).ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold GrothendieckLB.gaussExp
  congr 1; ext x
  rw [ENNReal.toReal_ofReal (pdfProd_nonneg x), smul_eq_mul, mul_comm]

lemma integrable_psiVec_mul_psiVec_pdf {n : ℕ} (α β : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℝ => psiVec α x * psiVec β x * ∏ i, gaussianPDFReal 0 1 (x i)) := by
  have h : (fun x : Fin n → ℝ => psiVec α x * psiVec β x * ∏ i, gaussianPDFReal 0 1 (x i)) =
      fun x => ∏ i, (psi (α i) (x i) * psi (β i) (x i) * gaussianPDFReal 0 1 (x i)) := by
    ext x; unfold psiVec; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [h]
  exact Integrable.fin_nat_prod (fun i => integrable_psi_mul_psi_pdf (α i) (β i))

lemma gaussExp_psiVec_mul_psiVec {n : ℕ} (α β : Fin n → ℕ) :
    GrothendieckLB.gaussExp (fun x => psiVec α x * psiVec β x) = if α = β then 1 else 0 := by
  unfold GrothendieckLB.gaussExp
  have h : (fun x : Fin n → ℝ => psiVec α x * psiVec β x * ∏ i, gaussianPDFReal 0 1 (x i)) =
      fun x => ∏ i, (psi (α i) (x i) * psi (β i) (x i) * gaussianPDFReal 0 1 (x i)) := by
    ext x; unfold psiVec; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [h, integral_fin_nat_prod_volume_eq_prod
    (f := fun i t => psi (α i) t * psi (β i) t * gaussianPDFReal 0 1 t)]
  simp_rw [integral_psi_mul_psi_pdf]
  by_cases hab : α = β
  · subst hab; simp
  · rw [if_neg hab]
    have hex : ∃ i, α i ≠ β i := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

instance instIsProbGaussMeasure (n : ℕ) : IsProbabilityMeasure (gaussMeasure n) := by
  unfold gaussMeasure
  infer_instance

lemma memLp_psiVec {n : ℕ} (α : Fin n → ℕ) : MemLp (psiVec α) 2 (gaussMeasure n) := by
  rw [memLp_two_iff_integrable_sq (measurable_psiVec α).aestronglyMeasurable]
  rw [gaussMeasure_eq_withDensity,
    integrable_withDensity_iff ((measurable_pdfProd n).ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (integrable_psiVec_mul_psiVec_pdf α α).congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (pdfProd_nonneg x), sq]

lemma memLp_signFn {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : GrothendieckLB.IsSignFn f) :
    MemLp f 2 (gaussMeasure n) := by
  refine MemLp.of_bound hf.1.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  rcases hf.2 x with h | h <;> simp [h]

lemma coeff_eq_sum_hhat {n : ℕ} (m : ℕ) (f g : (Fin n → ℝ) → ℝ) :
    coeff m f g = ∑ α ∈ Finset.Nat.antidiagonalTuple n m, hhat f α * hhat g α := by
  unfold coeff GrothendieckLB.pmInner hhat psiVec psi GrothendieckLB.gaussExp
  refine Finset.sum_congr rfl fun α _ => ?_
  have hprod_sqrt : ∀ (h : (Fin n → ℝ) → ℝ),
      (∫ x, h x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)) *
        ∏ i, gaussianPDFReal 0 1 (x i)) =
      (∏ i, Real.sqrt ((α i).factorial : ℝ))⁻¹ *
        (∫ x, h x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
          ∏ i, gaussianPDFReal 0 1 (x i)) := by
    intro h
    rw [← integral_const_mul]
    congr 1; ext x; rw [Finset.prod_div_distrib]; ring
  rw [hprod_sqrt f, hprod_sqrt g]
  have hsq : (∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ)) ^ 2 = ∏ i : Fin n, ((α i).factorial : ℝ) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => Real.sq_sqrt (by positivity)
  calc
    ((∫ x, f x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
        ∏ i, gaussianPDFReal 0 1 (x i)) *
      (∫ x, g x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
        ∏ i, gaussianPDFReal 0 1 (x i))) / ∏ i, ((α i).factorial : ℝ)
        = ((∏ i, Real.sqrt ((α i).factorial : ℝ))⁻¹ *
            ∫ x, f x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
              ∏ i, gaussianPDFReal 0 1 (x i)) *
          ((∏ i, Real.sqrt ((α i).factorial : ℝ))⁻¹ *
            ∫ x, g x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
              ∏ i, gaussianPDFReal 0 1 (x i)) := by
          rw [← hsq]; ring

/-- Every 1D monomial `x^k` is a finite linear combination of `psi j x` for `j ≤ k`. -/
lemma pow_eq_sum_psi (k : ℕ) :
    ∃ c : ℕ → ℝ, ∀ x : ℝ, x ^ k = ∑ j ∈ Finset.range (k + 1), c j * psi j x := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hcoeff : ∀ r : ℕ, (Polynomial.hermite r).coeff r = 1 ∧ (Polynomial.hermite r).natDegree = r := by
      intro r
      induction r with
      | zero => simp [Polynomial.hermite_zero]
      | succ r ihr =>
        have hmon : (Polynomial.hermite r).Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff, ihr.2, ihr.1]
        have hdeg_der : (Polynomial.derivative (Polynomial.hermite r)).natDegree < r + 1 := by
          by_cases hr0 : r = 0
          · subst hr0; simp [Polynomial.hermite_zero]
          · have hlt := Polynomial.natDegree_derivative_lt (p := Polynomial.hermite r) (by omega)
            omega
        have hdeg_X : (Polynomial.X * Polynomial.hermite r).natDegree = r + 1 := by
          rw [Polynomial.natDegree_X_mul hmon.ne_zero, ihr.2]
        have hdeg : (Polynomial.hermite (r + 1)).natDegree = r + 1 := by
          rw [Polynomial.hermite_succ, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hdeg_X]
        have hlead : (Polynomial.hermite (r + 1)).coeff (r + 1) = 1 := by
          rw [Polynomial.hermite_succ, Polynomial.coeff_sub, Polynomial.coeff_X_mul, ihr.1,
            Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_der, sub_zero]
        exact ⟨hlead, hdeg⟩
    have hpow_expr : ∀ x : ℝ,
        x ^ k = Real.sqrt (k.factorial : ℝ) * psi k x -
          ∑ j ∈ Finset.range k, ((Polynomial.hermite k).coeff j : ℝ) * x ^ j := by
      intro x
      have hpsi : Real.sqrt (k.factorial : ℝ) * psi k x = Polynomial.aeval x (Polynomial.hermite k) := by
        unfold psi
        rw [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by positivity))]
      have heval : Polynomial.aeval x (Polynomial.hermite k) =
          ∑ j ∈ Finset.range (k + 1), ((Polynomial.hermite k).coeff j : ℝ) * x ^ j := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (f := algebraMap ℤ ℝ) (x := x) (n := k + 1)
          (by rw [(hcoeff k).2]; omega)]
        simp only [eq_intCast]
      rw [hpsi, heval, Finset.sum_range_succ, (hcoeff k).1]
      simp only [Int.cast_one, one_mul]
      ring
    choose d hd using fun j (hj : j < k) => ih j hj
    let c : ℕ → ℝ := fun r =>
      (if r = k then Real.sqrt (k.factorial : ℝ) else 0) -
        ∑ j ∈ (Finset.range k).attach,
          if r ≤ j.1 then ((Polynomial.hermite k).coeff j.1 : ℝ) * d j.1 (Finset.mem_range.mp j.2) r else 0
    refine ⟨c, fun x => ?_⟩
    rw [hpow_expr x]
    have hsum1 : ∑ r ∈ Finset.range (k + 1),
        (if r = k then Real.sqrt (k.factorial : ℝ) else 0) * psi r x =
        Real.sqrt (k.factorial : ℝ) * psi k x := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk; simp [hrk]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hsum2 : ∑ r ∈ Finset.range (k + 1),
        (∑ j ∈ (Finset.range k).attach,
          if r ≤ j.1 then ((Polynomial.hermite k).coeff j.1 : ℝ) * d j.1 (Finset.mem_range.mp j.2) r else 0) *
          psi r x =
        ∑ j ∈ Finset.range k, ((Polynomial.hermite k).coeff j : ℝ) * x ^ j := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [← Finset.sum_attach (Finset.range k)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjlt : j.1 < k := Finset.mem_range.mp j.2
      rw [hd j.1 hjlt x, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : j.1 + 1 ≤ k + 1))]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hle : r ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        simp [hle, mul_assoc]
      · intro r _ hrn
        have hgt : ¬ r ≤ j.1 := by simp only [Finset.mem_range] at hrn; omega
        simp [hgt]
    simp only [c, sub_mul, Finset.sum_sub_distrib, hsum1, hsum2]

lemma integrable_exp_abs_gauss1 (a : ℝ) :
    Integrable (fun t : ℝ => Real.exp (a * |t|) * gaussianPDFReal 0 1 t) := by
  have h1 : Integrable (fun t : ℝ => Real.exp (a * t) * Real.exp (-(t ^ 2 / 2))) := by
    have hbase := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    have hcomp := (hbase.comp_sub_right a).const_mul (Real.exp (a ^ 2 / 2))
    refine hcomp.congr (ae_of_all _ fun t => ?_)
    dsimp only
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have h2 : Integrable (fun t : ℝ => Real.exp (-a * t) * Real.exp (-(t ^ 2 / 2))) := by
    have hbase := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    have hcomp := (hbase.comp_sub_right (-a)).const_mul (Real.exp (a ^ 2 / 2))
    refine hcomp.congr (ae_of_all _ fun t => ?_)
    dsimp only
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  refine ((h1.add h2).const_mul (Real.sqrt (2 * Real.pi))⁻¹).mono' ?_ (ae_of_all _ fun t => ?_)
  · exact ((by fun_prop : Measurable fun t : ℝ => Real.exp (a * |t|)).mul
      (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg 0 1 t)),
      gaussianPDFReal_std]
    have hle : Real.exp (a * |t|) ≤ Real.exp (a * t) + Real.exp (-a * t) := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-a * t)]
      · rw [abs_of_nonpos ht]; have : a * (-t) = -a * t := by ring
        rw [this]; linarith [Real.exp_pos (a * t)]
    have hexp_nn : 0 ≤ Real.exp (-(t ^ 2 / 2)) := (Real.exp_pos _).le
    have hpi_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    have hmul : Real.exp (a * |t|) * Real.exp (-(t ^ 2 / 2)) ≤
        (Real.exp (a * t) + Real.exp (-a * t)) * Real.exp (-(t ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_right hle hexp_nn
    calc
      Real.exp (a * |t|) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)))
          = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (a * |t|) * Real.exp (-(t ^ 2 / 2))) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((Real.exp (a * t) + Real.exp (-a * t)) * Real.exp (-(t ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left hmul hpi_nn
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (a * t) * Real.exp (-(t ^ 2 / 2)) +
            Real.exp (-a * t) * Real.exp (-(t ^ 2 / 2))) := by ring

lemma memLp_exp_sum_abs {n : ℕ} (ξ : Fin n → ℝ) :
    MemLp (fun x : Fin n → ℝ => Real.exp (∑ i, |ξ i| * |x i|)) 2 (gaussMeasure n) := by
  have hm : Measurable (fun x : Fin n → ℝ => Real.exp (∑ i, |ξ i| * |x i|)) := by fun_prop
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable, gaussMeasure_eq_withDensity,
    integrable_withDensity_iff ((measurable_pdfProd n).ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun x : Fin n → ℝ => Real.exp (∑ i, |ξ i| * |x i|) ^ 2 *
      (ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))).toReal) =
      fun x => ∏ i, (Real.exp ((2 * |ξ i|) * |x i|) * gaussianPDFReal 0 1 (x i)) := by
    ext x
    rw [ENNReal.toReal_ofReal (pdfProd_nonneg x), sq, ← Real.exp_add, ← two_mul, Finset.mul_sum,
      Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring_nf
  rw [heq]
  exact Integrable.fin_nat_prod (fun i => integrable_exp_abs_gauss1 (2 * |ξ i|))

lemma memLp_monomial {n : ℕ} (α : Fin n → ℕ) :
    MemLp (fun x : Fin n → ℝ => ∏ i, (x i) ^ (α i)) 2 (gaussMeasure n) := by
  have hm : Measurable (fun x : Fin n → ℝ => ∏ i, (x i) ^ (α i)) := by
    refine Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable, gaussMeasure_eq_withDensity,
    integrable_withDensity_iff ((measurable_pdfProd n).ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun x : Fin n → ℝ => (∏ i, (x i) ^ (α i)) ^ 2 *
      (ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))).toReal) =
      fun x => ∏ i, (((x i) ^ (2 * α i)) * gaussianPDFReal 0 1 (x i)) := by
    ext x
    rw [ENNReal.toReal_ofReal (pdfProd_nonneg x), ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm (α i) 2]
  rw [heq]
  refine Integrable.fin_nat_prod (f := fun i t => t ^ (2 * α i) * gaussianPDFReal 0 1 t)
    (μ := fun _ => (volume : Measure ℝ)) fun i => ?_
  have h := (integrable_poly_mul_exp (Polynomial.X ^ (2 * α i)) (1 / 2) (by norm_num)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  refine h.congr (ae_of_all _ fun t => ?_)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, gaussianPDFReal_std]
  ring_nf

lemma memLp_linear_pow {n : ℕ} (ξ : Fin n → ℝ) (k : ℕ) :
    MemLp (fun x : Fin n → ℝ => (∑ i, ξ i * x i) ^ k) 2 (gaussMeasure n) := by
  have hm : Measurable (fun x : Fin n → ℝ => (∑ i, ξ i * x i) ^ k) := by fun_prop
  have hexp := memLp_exp_sum_abs ξ
  have hbound : ∀ x : Fin n → ℝ,
      ‖(∑ i, ξ i * x i) ^ k‖ ≤ (k.factorial : ℝ) * Real.exp (∑ i, |ξ i| * |x i|) := by
    intro x
    have h1 : |∑ i, ξ i * x i| ≤ ∑ i, |ξ i| * |x i| := by
      calc |∑ i, ξ i * x i| ≤ ∑ i, |ξ i * x i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |ξ i| * |x i| := Finset.sum_congr rfl fun i _ => abs_mul _ _
    have hnn : 0 ≤ ∑ i, |ξ i| * |x i| := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have h2 : (∑ i, |ξ i| * |x i|) ^ k / (k.factorial : ℝ) ≤ Real.exp (∑ i, |ξ i| * |x i|) :=
      Real.pow_div_factorial_le_exp _ hnn k
    rw [Real.norm_eq_abs, abs_pow]
    have h3 : |∑ i, ξ i * x i| ^ k ≤ (∑ i, |ξ i| * |x i|) ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) h1 k
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h4 : (∑ i, |ξ i| * |x i|) ^ k ≤ (k.factorial : ℝ) * Real.exp (∑ i, |ξ i| * |x i|) := by
      rwa [div_le_iff₀ hfac, mul_comm] at h2
    exact h3.trans h4
  refine (hexp.const_mul (k.factorial : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  exact hbound x

/-- Completeness of multivariate Hermite polynomials in `L²(gaussMeasure n)`:
any `h ∈ L²(γ_n)` orthogonal to every `psiVec α` is `0` a.e. -/
lemma ae_zero_of_ortho_psiVec {n : ℕ} {h : (Fin n → ℝ) → ℝ}
    (hh : MemLp h 2 (gaussMeasure n))
    (hortho : ∀ α : Fin n → ℕ, ∫ x, h x * psiVec α x ∂gaussMeasure n = 0) :
    h =ᵐ[gaussMeasure n] 0 := by
  have hmono : ∀ α : Fin n → ℕ, ∫ x, h x * (∏ i, (x i) ^ (α i)) ∂gaussMeasure n = 0 := by
    intro α
    choose c hc using fun i : Fin n => pow_eq_sum_psi (α i)
    have hprod : ∀ x : Fin n → ℝ,
        ∏ i, (x i) ^ (α i) =
          ∑ β : (i : Fin n) → Fin (α i + 1),
            (∏ i, c i (β i).1) * psiVec (fun i => (β i).1) x := by
      intro x
      have hc' : ∀ i : Fin n, (x i) ^ (α i) = ∑ j : Fin (α i + 1), c i j.1 * psi j.1 (x i) := by
        intro i; rw [hc i (x i), ← Fin.sum_univ_eq_sum_range (f := fun j => c i j * psi j (x i))]
      simp_rw [hc']
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      unfold psiVec
      rw [Finset.prod_mul_distrib]
    simp_rw [hprod, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun β _ => ?_
      have heq : (fun x : Fin n → ℝ => h x * ((∏ i, c i (β i).1) * psiVec (fun i => (β i).1) x)) =
          fun x => (∏ i, c i (β i).1) * (h x * psiVec (fun i => (β i).1) x) := by ext x; ring
      rw [heq, integral_const_mul, hortho (fun i => (β i).1), mul_zero]
    · intro β _
      have heq : (fun x : Fin n → ℝ => h x * ((∏ i, c i (β i).1) * psiVec (fun i => (β i).1) x)) =
          fun x => (∏ i, c i (β i).1) * (h x * psiVec (fun i => (β i).1) x) := by ext x; ring
      rw [heq]
      exact (hh.integrable_mul (memLp_psiVec (fun i => (β i).1))).const_mul _
  have hmv : ∀ P : MvPolynomial (Fin n) ℝ,
      Integrable (fun x : Fin n → ℝ => h x * MvPolynomial.eval x P) (gaussMeasure n) ∧
        ∫ x, h x * MvPolynomial.eval x P ∂gaussMeasure n = 0 := by
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial d a =>
      have heq : (fun x : Fin n → ℝ => h x * MvPolynomial.eval x (MvPolynomial.monomial d a)) =
          fun x => a * (h x * ∏ i, (x i) ^ (d i)) := by
        ext x
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        ring
      rw [heq]
      exact ⟨(hh.integrable_mul (memLp_monomial d)).const_mul a,
        by rw [integral_const_mul, hmono d, mul_zero]⟩
    | add p q hp hq =>
      have heq : (fun x : Fin n → ℝ => h x * MvPolynomial.eval x (p + q)) =
          fun x => h x * MvPolynomial.eval x p + h x * MvPolynomial.eval x q := by
        ext x; rw [map_add, mul_add]
      rw [heq]
      exact ⟨hp.1.add hq.1, by rw [integral_add hp.1 hq.1, hp.2, hq.2, add_zero]⟩
  have hlin_pow : ∀ (ξ : Fin n → ℝ) (k : ℕ),
      ∫ x, h x * (∑ i, ξ i * x i) ^ k ∂gaussMeasure n = 0 := by
    intro ξ k
    let P : MvPolynomial (Fin n) ℝ := (∑ i : Fin n, MvPolynomial.C (ξ i) * MvPolynomial.X i) ^ k
    have heval : ∀ x : Fin n → ℝ, MvPolynomial.eval x P = (∑ i, ξ i * x i) ^ k := by
      intro x; simp [P]
    simp_rw [← heval]
    exact (hmv P).2
  have hfourier : ∀ ξ : Fin n → ℝ,
      ∫ x, (h x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ∂gaussMeasure n = 0 := by
    intro ξ
    let F : ℕ → (Fin n → ℝ) → ℂ := fun N x =>
      (h x : ℂ) * ∑ k ∈ Finset.range N, (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)
    let bound : (Fin n → ℝ) → ℝ := fun x => |h x| * Real.exp (∑ i, |ξ i| * |x i|)
    have hbound_int : Integrable bound (gaussMeasure n) :=
      hh.norm.integrable_mul (memLp_exp_sum_abs ξ)
    have hF_meas : ∀ N, AEStronglyMeasurable (F N) (gaussMeasure n) := by
      intro N
      have hhC : AEStronglyMeasurable (fun x => (h x : ℂ)) (gaussMeasure n) :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable hh.aestronglyMeasurable
      have hpolyM : Measurable (fun x : Fin n → ℝ =>
          ∑ k ∈ Finset.range N, (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) := by
        refine Finset.measurable_sum _ fun k _ => ?_
        have hlinM : Measurable (fun x : Fin n → ℝ => ((∑ i, ξ i * x i : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp (by fun_prop)
        exact ((measurable_const.mul hlinM).pow_const k).div_const _
      exact hhC.mul hpolyM.aestronglyMeasurable
    have hF_le : ∀ N, ∀ᵐ x ∂gaussMeasure n, ‖F N x‖ ≤ bound x := by
      intro N
      refine ae_of_all _ fun x => ?_
      dsimp only [F, bound]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 : ‖∑ k ∈ Finset.range N, (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
          ∑ k ∈ Finset.range N, (∑ i, |ξ i| * |x i|) ^ k / (k.factorial : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_natCast]
        have habs : |∑ i, ξ i * x i| ≤ ∑ i, |ξ i| * |x i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs k) (Nat.cast_nonneg _)
      have h2 : ∑ k ∈ Finset.range N, (∑ i, |ξ i| * |x i|) ^ k / (k.factorial : ℝ) ≤
          Real.exp (∑ i, |ξ i| * |x i|) := by
        have hnn : 0 ≤ ∑ i, |ξ i| * |x i| := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        exact (Real.summable_pow_div_factorial _).sum_le_tsum (Finset.range N) (fun k _ => by positivity)
      exact h1.trans h2
    have hF_lim : ∀ᵐ x ∂gaussMeasure n, Filter.Tendsto (fun N => F N x) Filter.atTop
        (nhds ((h x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)))) := by
      refine ae_of_all _ fun x => ?_
      have hexp := (NormedSpace.expSeries_div_hasSum_exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ))).tendsto_sum_nat
      rw [← Complex.exp_eq_exp_ℂ] at hexp
      exact hexp.const_mul (h x : ℂ)
    have htend := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_le hF_lim
    have hF_zero : ∀ N, ∫ x, F N x ∂gaussMeasure n = 0 := by
      intro N
      dsimp only [F]
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum]
      · refine Finset.sum_eq_zero fun k _ => ?_
        have hrew : (fun x : Fin n → ℝ =>
            (h x : ℂ) * ((Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ^ k / (k.factorial : ℂ))) =
            fun x => (Complex.I ^ k / (k.factorial : ℂ)) * (((h x * (∑ i, ξ i * x i) ^ k : ℝ) : ℂ)) := by
          ext x; rw [mul_pow]; push_cast; ring
        have hcomm : ∫ a, ((h a * (∑ i, ξ i * a i) ^ k : ℝ) : ℂ) ∂gaussMeasure n =
            ((∫ a, h a * (∑ i, ξ i * a i) ^ k ∂gaussMeasure n : ℝ) : ℂ) :=
          Complex.ofRealCLM.integral_comp_comm (hh.integrable_mul (memLp_linear_pow ξ k))
        rw [hrew, integral_const_mul, hcomm, hlin_pow ξ k, Complex.ofReal_zero, mul_zero]
      · intro k _
        have hrew : (fun x : Fin n → ℝ =>
            (h x : ℂ) * ((Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ^ k / (k.factorial : ℂ))) =
            fun x => (Complex.I ^ k / (k.factorial : ℂ)) * (((h x * (∑ i, ξ i * x i) ^ k : ℝ) : ℂ)) := by
          ext x; rw [mul_pow]; push_cast; ring
        rw [hrew]
        exact (hh.integrable_mul (memLp_linear_pow ξ k)).ofReal.const_mul _
    simp_rw [hF_zero] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  -- Split h = h⁺ - h⁻ and apply Measure.ext_of_charFun on EuclideanSpace ℝ (Fin n)
  let hp : (Fin n → ℝ) → ℝ := fun x => max (h x) 0
  let hm : (Fin n → ℝ) → ℝ := fun x => max (-h x) 0
  have hh_int : Integrable h (gaussMeasure n) := hh.integrable one_le_two
  have hhp_int : Integrable hp (gaussMeasure n) := hh_int.pos_part
  have hhm_int : Integrable hm (gaussMeasure n) := hh_int.neg.pos_part
  let μp : Measure (Fin n → ℝ) := (gaussMeasure n).withDensity (fun x => ENNReal.ofReal (hp x))
  let μm : Measure (Fin n → ℝ) := (gaussMeasure n).withDensity (fun x => ENNReal.ofReal (hm x))
  have hμp_fin : IsFiniteMeasure μp :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hhp_int.hasFiniteIntegral
        rw [Real.enorm_eq_ofReal (le_max_right _ _)]⟩
  have hμm_fin : IsFiniteMeasure μm :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hhm_int.hasFiniteIntegral
        rw [Real.enorm_eq_ofReal (le_max_right _ _)]⟩
  let e : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.toMeasurableEquiv
  let νp : Measure (EuclideanSpace ℝ (Fin n)) := μp.map e
  let νm : Measure (EuclideanSpace ℝ (Fin n)) := μm.map e
  have hνp_fin : IsFiniteMeasure νp := Measure.isFiniteMeasure_map μp e
  have hνm_fin : IsFiniteMeasure νm := Measure.isFiniteMeasure_map μm e
  have hchar : charFun νp = charFun νm := by
    ext ξ
    rw [charFun_apply, charFun_apply]
    rw [integral_map e.measurable.aemeasurable (by fun_prop),
      integral_map e.measurable.aemeasurable (by fun_prop)]
    have hinner : ∀ x : Fin n → ℝ, ⟪e x, ξ⟫_ℝ = ∑ i, ξ i * x i := by
      intro x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ξ i * x i = ξ i * x i
      rfl
    simp_rw [hinner]
    have hp_eq : ∫ x, Complex.exp (((∑ i, ξ i * x i : ℝ) : ℂ) * Complex.I) ∂μp =
        ∫ x, (hp x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ∂gaussMeasure n := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ (hhp_int.aemeasurable.ennreal_ofReal)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      congr 1; ext x
      rw [ENNReal.toReal_ofReal (le_max_right _ _), Complex.real_smul, mul_comm _ Complex.I]
    have hm_eq : ∫ x, Complex.exp (((∑ i, ξ i * x i : ℝ) : ℂ) * Complex.I) ∂μm =
        ∫ x, (hm x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ∂gaussMeasure n := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ (hhm_int.aemeasurable.ennreal_ofReal)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      congr 1; ext x
      rw [ENNReal.toReal_ofReal (le_max_right _ _), Complex.real_smul, mul_comm _ Complex.I]
    rw [hp_eq, hm_eq]
    have hp_intC : Integrable (fun x => (hp x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ))) (gaussMeasure n) := by
      refine hhp_int.mono' ?_ (ae_of_all _ fun x => ?_)
      · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hhp_int.aestronglyMeasurable).mul
          (by fun_prop : Measurable fun x : Fin n → ℝ => Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ))).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one,
          Real.norm_of_nonneg (le_max_right _ _)]
    have hm_intC : Integrable (fun x => (hm x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ))) (gaussMeasure n) := by
      refine hhm_int.mono' ?_ (ae_of_all _ fun x => ?_)
      · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hhm_int.aestronglyMeasurable).mul
          (by fun_prop : Measurable fun x : Fin n → ℝ => Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ))).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one,
          Real.norm_of_nonneg (le_max_right _ _)]
    have hsub : (∫ x, (hp x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ∂gaussMeasure n) -
        (∫ x, (hm x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ∂gaussMeasure n) = 0 := by
      rw [← integral_sub hp_intC hm_intC]
      have hpt : (fun x : Fin n → ℝ => (hp x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) -
          (hm x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ))) =
          fun x => (h x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) := by
        ext x
        have hdiff : hp x - hm x = h x := by
          dsimp only [hp, hm]
          rcases le_total 0 (h x) with hx | hx
          · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
          · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
        rw [← sub_mul, ← Complex.ofReal_sub, hdiff]
      rw [hpt]
      exact hfourier ξ
    exact sub_eq_zero.mp hsub
  have hν_eq : νp = νm := Measure.ext_of_charFun hchar
  have hμ_eq : μp = μm := by
    have := congrArg (Measure.map e.symm) hν_eq
    simpa [νp, νm, Measure.map_map e.symm.measurable e.measurable] using this
  -- Deduce h =ᵐ 0 from μp = μm using a measurable version h' of h
  let h' : (Fin n → ℝ) → ℝ := hh.aestronglyMeasurable.mk h
  have hh'_meas : Measurable h' := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hh'_ae : h =ᵐ[gaussMeasure n] h' := hh.aestronglyMeasurable.ae_eq_mk
  let A : Set (Fin n → ℝ) := {x | 0 < h' x}
  let B : Set (Fin n → ℝ) := {x | h' x < 0}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hh'_meas
  have hB_meas : MeasurableSet B := measurableSet_lt hh'_meas measurable_const
  have hA_zero : ∫⁻ x in A, ENNReal.ofReal (hp x) ∂gaussMeasure n = 0 := by
    have hEq := congrArg (fun μ : Measure (Fin n → ℝ) => μ A) hμ_eq
    rw [withDensity_apply _ hA_meas, withDensity_apply _ hA_meas] at hEq
    rw [hEq]
    refine lintegral_eq_zero_iff' (hhm_int.aemeasurable.ennreal_ofReal.restrict) |>.mpr ?_
    filter_upwards [ae_restrict_of_ae hh'_ae, ae_restrict_mem hA_meas] with x hxeq hxA
    have hpos : 0 < h x := hxeq ▸ hxA
    simp only [hm, Pi.zero_apply, max_eq_right (by linarith : -h x ≤ 0), ENNReal.ofReal_zero]
  have hB_zero : ∫⁻ x in B, ENNReal.ofReal (hm x) ∂gaussMeasure n = 0 := by
    have hEq := congrArg (fun μ : Measure (Fin n → ℝ) => μ B) hμ_eq
    rw [withDensity_apply _ hB_meas, withDensity_apply _ hB_meas] at hEq
    rw [← hEq]
    refine lintegral_eq_zero_iff' (hhp_int.aemeasurable.ennreal_ofReal.restrict) |>.mpr ?_
    filter_upwards [ae_restrict_of_ae hh'_ae, ae_restrict_mem hB_meas] with x hxeq hxB
    have hneg : h x < 0 := hxeq ▸ hxB
    simp only [hp, Pi.zero_apply, max_eq_right (by linarith : h x ≤ 0), ENNReal.ofReal_zero]
  have hae_A : ∀ᵐ x ∂gaussMeasure n, x ∈ A → ENNReal.ofReal (hp x) = 0 :=
    (ae_restrict_iff' hA_meas).mp ((lintegral_eq_zero_iff' hhp_int.aemeasurable.ennreal_ofReal.restrict).mp hA_zero)
  have hae_B : ∀ᵐ x ∂gaussMeasure n, x ∈ B → ENNReal.ofReal (hm x) = 0 :=
    (ae_restrict_iff' hB_meas).mp ((lintegral_eq_zero_iff' hhm_int.aemeasurable.ennreal_ofReal.restrict).mp hB_zero)
  filter_upwards [hh'_ae, hae_A, hae_B] with x hxeq hA hB
  simp only [Pi.zero_apply]
  rcases lt_trichotomy (h x) 0 with hlt | heq | hgt
  · have hxB : x ∈ B := by dsimp [B]; linarith
    have h0 := ENNReal.ofReal_eq_zero.mp (hB hxB)
    dsimp only [hm] at h0
    linarith [le_max_left (-h x) 0]
  · exact heq
  · have hxA : x ∈ A := by dsimp [A]; linarith
    have h0 := ENNReal.ofReal_eq_zero.mp (hA hxA)
    dsimp only [hp] at h0
    linarith [le_max_left (h x) 0]

end Lemma25Parseval


namespace Lemma21

open Lemma25Parseval

/-! ### Part 1: Even Hermite coefficients vanish for odd schemes -/

lemma hermite_neg (k : ℕ) (x : ℝ) :
    Polynomial.aeval (-x) (Polynomial.hermite k) =
      (-1 : ℝ) ^ k * Polynomial.aeval x (Polynomial.hermite k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [Polynomial.hermite_zero]
    | 1 => simp
    | m + 2 =>
      rw [Polynomial.hermite_succ (m + 1), derivative_hermite m]
      simp only [map_sub, map_mul, Polynomial.aeval_X, map_natCast]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

lemma psi_neg (k : ℕ) (x : ℝ) : psi k (-x) = (-1 : ℝ) ^ k * psi k x := by
  unfold psi
  rw [hermite_neg, mul_div_assoc]

lemma psiVec_neg {n : ℕ} (α : Fin n → ℕ) (x : Fin n → ℝ) :
    psiVec α (-x) = (-1 : ℝ) ^ (∑ i, α i) * psiVec α x := by
  unfold psiVec
  simp only [Pi.neg_apply, psi_neg, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

lemma gaussExp_neg {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    GrothendieckLB.gaussExp (fun x => f (-x)) = GrothendieckLB.gaussExp f := by
  unfold GrothendieckLB.gaussExp
  rw [← integral_neg_eq_self (fun x : Fin n → ℝ => f (-x) * ∏ i, gaussianPDFReal 0 1 (x i))]
  congr 1; ext x
  simp [gaussianPDFReal_std]

lemma hhat_eq_zero_of_isOddAE_of_even {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsOddAE f)
    {α : Fin n → ℕ} (heven : Even (∑ i, α i)) : hhat f α = 0 := by
  have h1 : hhat f α = ∫ x, f (-x) * psiVec α (-x) ∂gaussMeasure n := by
    unfold hhat
    rw [← gaussExp_neg, ← integral_gaussMeasure_eq_gaussExp]
  have h2 : ∫ x, f (-x) * psiVec α (-x) ∂gaussMeasure n =
      ∫ x, -(f x * psiVec α x) ∂gaussMeasure n := by
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx, psiVec_neg, heven.neg_one_pow, one_mul, neg_mul]
  have h3 : hhat f α = -hhat f α := by
    calc hhat f α
        = ∫ x, -(f x * psiVec α x) ∂gaussMeasure n := h1.trans h2
      _ = -(∫ x, f x * psiVec α x ∂gaussMeasure n) := integral_neg _
      _ = -hhat f α := by rw [integral_gaussMeasure_eq_gaussExp]; rfl
  linarith

lemma coeff_even_eq_zero_of_isOddAE {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsOddAE f) (k : ℕ) :
    coeff (2 * k) f g = 0 := by
  rw [coeff_eq_sum_hhat]
  refine Finset.sum_eq_zero fun α hα => ?_
  have hsum : ∑ i, α i = 2 * k := Finset.Nat.mem_antidiagonalTuple.mp hα
  rw [hhat_eq_zero_of_isOddAE_of_even hf (hsum ▸ even_two_mul k), zero_mul]

lemma schemeCoeff_even_eq_zero {n : ℕ} (S : GrothendieckLB.MixedScheme n) (hS : IsOddScheme S)
    (k : ℕ) : schemeCoeff S (2 * k) = 0 := by
  unfold schemeCoeff
  simp [coeff_even_eq_zero_of_isOddAE (hS _).1 k]

/-! ### Part 2: 1D and n-D Mehler eigenfunction identity -/

lemma integrable_poly_gamma1 (P : Polynomial ℝ) :
    Integrable (fun y : ℝ => P.eval y) gamma1 := by
  let gNN : ℝ → NNReal := fun y => ⟨gaussianPDFReal 0 1 y, gaussianPDFReal_nonneg 0 1 y⟩
  have hEq : gamma1 = volume.withDensity (fun y => (gNN y : ENNReal)) := by
    have h1 := gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0)
    change gaussianReal 0 1 = _
    rw [h1]
    congr 1; ext y
    rw [gaussianPDF_def]
    dsimp only
    rw [ENNReal.ofReal_eq_coe_nnreal (gaussianPDFReal_nonneg 0 1 y)]
    rfl
  have hg_meas : Measurable gNN := (measurable_gaussianPDFReal 0 1).subtype_mk
  rw [hEq, integrable_withDensity_iff_integrable_smul₀ hg_meas.aemeasurable]
  have hbase := (integrable_poly_mul_exp P (1 / 2) (by norm_num)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  refine hbase.congr (ae_of_all _ fun y => ?_)
  change (Real.sqrt (2 * Real.pi))⁻¹ * (P.eval y * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) =
    gaussianPDFReal 0 1 y * P.eval y
  rw [gaussianPDFReal_std]
  have hneg : -(1 / 2 : ℝ) * y ^ 2 = -(y ^ 2 / 2) := by ring
  rw [hneg]; ring

lemma integral_hermite_linear_gamma1 (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (k : ℕ) (x : ℝ) :
    ∫ y, Polynomial.aeval (a * x + b * y) (Polynomial.hermite k) ∂gamma1 =
      a ^ k * Polynomial.aeval x (Polynomial.hermite k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      simp [Polynomial.hermite_zero, gamma1]
    | 1 =>
      simp only [Polynomial.hermite_one, Polynomial.aeval_X, pow_one]
      have hInt1 : Integrable (fun _ : ℝ => a * x) gamma1 := integrable_const _
      have hInt2 : Integrable (fun y : ℝ => b * y) gamma1 := by
        have h1 : Integrable (fun y : ℝ => y) gamma1 := by
          simpa using integrable_poly_gamma1 Polynomial.X
        exact h1.const_mul b
      rw [integral_add hInt1 hInt2, integral_const, probReal_univ, one_smul, integral_const_mul]
      have hy0 : ∫ y : ℝ, y ∂gamma1 = 0 := by simp [gamma1]
      rw [hy0, mul_zero, add_zero]
    | m + 2 =>
      let q : Polynomial ℝ :=
        ((Polynomial.hermite (m + 1)).map (Int.castRingHom ℝ)).comp
          (Polynomial.C (a * x) + Polynomial.C b * Polynomial.X)
      have hq_eval : ∀ y : ℝ, q.eval y =
          Polynomial.aeval (a * x + b * y) (Polynomial.hermite (m + 1)) := by
        intro y
        simp [q, Polynomial.eval_comp, Polynomial.aeval_def, Polynomial.eval_map]
      have hq_deriv : ∀ y : ℝ, (Polynomial.derivative q).eval y =
          b * ((m + 1 : ℕ) : ℝ) * Polynomial.aeval (a * x + b * y) (Polynomial.hermite m) := by
        intro y
        have hd : Polynomial.derivative q =
            Polynomial.derivative (Polynomial.C (a * x) + Polynomial.C b * Polynomial.X) *
              ((Polynomial.derivative ((Polynomial.hermite (m + 1)).map (Int.castRingHom ℝ))).comp
                (Polynomial.C (a * x) + Polynomial.C b * Polynomial.X)) :=
          Polynomial.derivative_comp _ _
        rw [hd, Polynomial.derivative_map, derivative_hermite, Polynomial.map_mul,
          Polynomial.map_natCast]
        have hmap : Int.castRingHom ℝ = algebraMap ℤ ℝ := rfl
        simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
          Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, zero_mul,
          Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.aeval_def, Polynomial.eval_map,
          hmap]
        ring
      have hibp : ∫ y, y * Polynomial.aeval (a * x + b * y) (Polynomial.hermite (m + 1)) ∂gamma1 =
          b * ((m + 1 : ℕ) : ℝ) *
            ∫ y, Polynomial.aeval (a * x + b * y) (Polynomial.hermite m) ∂gamma1 := by
        have h0 := integral_poly_mul_hermite_succ q 0
        simp only [Nat.zero_add, Polynomial.hermite_one, Polynomial.hermite_zero, Polynomial.aeval_X,
          map_one, mul_one] at h0
        have hL : (fun y : ℝ => y * Polynomial.aeval (a * x + b * y) (Polynomial.hermite (m + 1))) =
            fun y => q.eval y * y := by ext y; rw [hq_eval]; ring
        have hR : (fun y : ℝ => (Polynomial.derivative q).eval y) =
            fun y => (b * ((m + 1 : ℕ) : ℝ)) *
              Polynomial.aeval (a * x + b * y) (Polynomial.hermite m) := by
          ext y; exact hq_deriv y
        rw [hL, h0, hR, integral_const_mul]
      have hIntA : Integrable (fun y : ℝ =>
          (a * x) * Polynomial.aeval (a * x + b * y) (Polynomial.hermite (m + 1))) gamma1 := by
        have := (integrable_poly_gamma1 q).const_mul (a * x)
        exact this.congr (ae_of_all _ fun y => by dsimp only; rw [hq_eval])
      have hIntB : Integrable (fun y : ℝ =>
          b * (y * Polynomial.aeval (a * x + b * y) (Polynomial.hermite (m + 1)))) gamma1 := by
        have := (integrable_poly_gamma1 (Polynomial.X * q)).const_mul b
        exact this.congr (ae_of_all _ fun y => by simp [hq_eval])
      have hIntAB : Integrable (fun y : ℝ =>
          (a * x) * Polynomial.aeval (a * x + b * y) (Polynomial.hermite (m + 1)) +
            b * (y * Polynomial.aeval (a * x + b * y) (Polynomial.hermite (m + 1)))) gamma1 :=
        hIntA.add hIntB
      have hIntC : Integrable (fun y : ℝ =>
          ((m + 1 : ℕ) : ℝ) * Polynomial.aeval (a * x + b * y) (Polynomial.hermite m)) gamma1 := by
        let qm : Polynomial ℝ :=
          ((Polynomial.hermite m).map (Int.castRingHom ℝ)).comp
            (Polynomial.C (a * x) + Polynomial.C b * Polynomial.X)
        have := (integrable_poly_gamma1 qm).const_mul ((m + 1 : ℕ) : ℝ)
        exact this.congr (ae_of_all _ fun y => by
          simp [qm, Polynomial.eval_comp, Polynomial.aeval_def, Polynomial.eval_map])
      have hsplit : (fun y : ℝ => Polynomial.aeval (a * x + b * y) (Polynomial.hermite (m + 2))) =
          fun y =>
            ((a * x) * Polynomial.aeval (a * x + b * y) (Polynomial.hermite (m + 1)) +
              b * (y * Polynomial.aeval (a * x + b * y) (Polynomial.hermite (m + 1)))) -
            ((m + 1 : ℕ) : ℝ) * Polynomial.aeval (a * x + b * y) (Polynomial.hermite m) := by
        ext y
        rw [Polynomial.hermite_succ (m + 1), derivative_hermite m]
        simp only [map_sub, map_mul, Polynomial.aeval_X, map_natCast]
        ring
      rw [hsplit, integral_sub hIntAB hIntC, integral_add hIntA hIntB,
        integral_const_mul, integral_const_mul, integral_const_mul, hibp,
        ih (m + 1) (by omega), ih m (by omega)]
      rw [Polynomial.hermite_succ (m + 1), derivative_hermite m]
      simp only [map_sub, map_mul, Polynomial.aeval_X, map_natCast]
      have hb2 : b ^ 2 = 1 - a ^ 2 := by linarith
      calc
        a * x * (a ^ (m + 1) * Polynomial.aeval x (Polynomial.hermite (m + 1))) +
            b * (b * ((m + 1 : ℕ) : ℝ) * (a ^ m * Polynomial.aeval x (Polynomial.hermite m))) -
            ((m + 1 : ℕ) : ℝ) * (a ^ m * Polynomial.aeval x (Polynomial.hermite m))
            = a ^ (m + 2) * (x * Polynomial.aeval x (Polynomial.hermite (m + 1))) +
              (b ^ 2 - 1) * ((m + 1 : ℕ) : ℝ) * a ^ m * Polynomial.aeval x (Polynomial.hermite m) := by
              ring
        _ = a ^ (m + 2) * (x * Polynomial.aeval x (Polynomial.hermite (m + 1)) -
              ((m + 1 : ℕ) : ℝ) * Polynomial.aeval x (Polynomial.hermite m)) := by
              rw [hb2]; ring

lemma integral_psi_linear_gamma1 (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (k : ℕ) (x : ℝ) :
    ∫ y, psi k (a * x + b * y) ∂gamma1 = a ^ k * psi k x := by
  unfold psi
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_hermite_linear_gamma1 a b hab k x]
  ring

lemma integral_psiVec_linear_gaussMeasure {n : ℕ} (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (α : Fin n → ℕ) (x : Fin n → ℝ) :
    ∫ y : Fin n → ℝ, psiVec α (fun i => a * x i + b * y i) ∂gaussMeasure n =
      a ^ (∑ i, α i) * psiVec α x := by
  unfold psiVec gaussMeasure
  rw [integral_fin_nat_prod_eq_prod (f := fun i y => psi (α i) (a * x i + b * y))]
  simp_rw [integral_psi_linear_gamma1 a b hab, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-! ### Part 3: Gaussian pushforwards via characteristic functions -/

lemma integral_cexp_gamma1 (t : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) ∂gamma1 =
      Complex.exp (-(((t : ℂ) ^ 2) / 2)) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) t
  rw [charFun_apply_real] at h
  have hL : (fun x : ℝ => Complex.exp (Complex.I * ((t * x : ℝ) : ℂ))) =
      fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
    ext x; congr 1; push_cast; ring
  rw [hL]
  change ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 1 = _
  rw [h]
  simp

lemma integral_cexp_gaussMeasure {d : ℕ} (c : Fin d → ℝ) :
    ∫ z : Fin d → ℝ, Complex.exp (Complex.I * ((∑ i, c i * z i : ℝ) : ℂ)) ∂gaussMeasure d =
      Complex.exp (-((((∑ i, (c i) ^ 2 : ℝ) : ℂ)) / 2)) := by
  have hprod : (fun z : Fin d → ℝ => Complex.exp (Complex.I * ((∑ i, c i * z i : ℝ) : ℂ))) =
      fun z => ∏ i, Complex.exp (Complex.I * ((c i * z i : ℝ) : ℂ)) := by
    ext z
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
  rw [hprod]
  unfold gaussMeasure
  rw [integral_fin_nat_prod_eq_prod (f := fun i z => Complex.exp (Complex.I * ((c i * z : ℝ) : ℂ)))]
  simp_rw [integral_cexp_gamma1, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_neg_distrib, ← Finset.sum_div]

lemma map_linear_gamma1_prod (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    (gamma1.prod gamma1).map (fun p : ℝ × ℝ => a * p.1 + b * p.2) = gamma1 := by
  have hmeas : Measurable (fun p : ℝ × ℝ => a * p.1 + b * p.2) := by fun_prop
  have : IsFiniteMeasure ((gamma1.prod gamma1).map (fun p : ℝ × ℝ => a * p.1 + b * p.2)) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hmeas.aemeasurable (by fun_prop)]
  have hL : (fun p : ℝ × ℝ => Complex.exp ((t : ℂ) * ((a * p.1 + b * p.2 : ℝ) : ℂ) * Complex.I)) =
      fun p => Complex.exp (Complex.I * (((t * a) * p.1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((t * b) * p.2 : ℝ) : ℂ)) := by
    ext p
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hL,
    integral_prod_mul
      (f := fun x : ℝ => Complex.exp (Complex.I * (((t * a) * x : ℝ) : ℂ)))
      (g := fun y : ℝ => Complex.exp (Complex.I * (((t * b) * y : ℝ) : ℂ))),
    integral_cexp_gamma1, integral_cexp_gamma1, ← Complex.exp_add]
  have hR : ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂gamma1 =
      Complex.exp (-(((t : ℂ) ^ 2) / 2)) := by
    have hpt : (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
        fun x : ℝ => Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) := by
      ext x; congr 1; push_cast; ring
    rw [hpt, integral_cexp_gamma1]
  rw [hR]
  congr 1
  have habC : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) = 1 := by exact_mod_cast hab
  push_cast
  linear_combination -((t : ℂ) ^ 2 / 2) * habC

lemma map_linear_gaussMeasure_prod {n : ℕ} (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ((gaussMeasure n).prod (gaussMeasure n)).map
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun i => a * p.1 i + b * p.2 i) =
      gaussMeasure n := by
  let mp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => gamma1) (fun _ => gamma1)
  have hmp : (Measure.pi fun _ : Fin n => gamma1.prod gamma1).map
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)) =
      (gaussMeasure n).prod (gaussMeasure n) := mp.map_eq
  rw [← hmp, Measure.map_map (by fun_prop) (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurable]
  have hcomp : ((fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun i => a * p.1 i + b * p.2 i) ∘
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))) =
      fun p : Fin n → ℝ × ℝ => fun i => a * (p i).1 + b * (p i).2 := rfl
  rw [hcomp]
  have : ∀ _ : Fin n, IsProbabilityMeasure
      ((gamma1.prod gamma1).map (fun p : ℝ × ℝ => a * p.1 + b * p.2)) := fun _ =>
    Measure.isProbabilityMeasure_map (by fun_prop)
  rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable fun p : ℝ × ℝ => a * p.1 + b * p.2).aemeasurable)]
  simp_rw [map_linear_gamma1_prod a b hab]
  rfl

noncomputable def blockMeasure (d : ℕ) : Measure ((Fin d → ℝ) × ℝ × ℝ) :=
  (gaussMeasure d).prod (gamma1.prod gamma1)

instance instIsProbBlockMeasure (d : ℕ) : IsProbabilityMeasure (blockMeasure d) := by
  unfold blockMeasure; infer_instance

noncomputable def blockMap {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ((Fin d → ℝ) × ℝ × ℝ) → ℝ × ℝ :=
  fun p =>
    (Real.sqrt r * (∑ c : Fin d, u c * p.1 c) + Real.sqrt (1 - r) * p.2.1,
     Real.sqrt r * (∑ c : Fin d, v c * p.1 c) + Real.sqrt (1 - r) * p.2.2)

lemma measurable_blockMap {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Measurable (blockMap u v r) := by
  unfold blockMap; fun_prop

lemma map_blockMap_eq_corr2D {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (blockMeasure d).map (blockMap u v r) =
      (gamma1.prod gamma1).map (fun p : ℝ × ℝ =>
        (p.1, (r * ⟪u, v⟫_ℝ) * p.1 + Real.sqrt (1 - (r * ⟪u, v⟫_ℝ) ^ 2) * p.2)) := by
  let ρ : ℝ := r * ⟪u, v⟫_ℝ
  have hρ_abs : |ρ| ≤ 1 := by
    have hcs : |⟪u, v⟫_ℝ| ≤ 1 := by
      have h := abs_real_inner_le_norm u v
      rw [hu, hv, mul_one] at h; exact h
    rw [abs_mul, abs_of_nonneg hr0]
    nlinarith [abs_nonneg ⟪u, v⟫_ℝ]
  have h1mρ : 0 ≤ 1 - ρ ^ 2 := by
    have ⟨h1, h2⟩ := abs_le.mp hρ_abs
    nlinarith
  let e2 : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow.symm.trans
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph.toMeasurableEquiv)
  let μL : Measure (ℝ × ℝ) := (blockMeasure d).map (blockMap u v r)
  let μR : Measure (ℝ × ℝ) :=
    (gamma1.prod gamma1).map (fun p : ℝ × ℝ => (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2))
  suffices hmap : μL.map e2 = μR.map e2 by
    have := congrArg (Measure.map e2.symm) hmap
    simpa [Measure.map_map e2.symm.measurable e2.measurable] using this
  have : IsFiniteMeasure (μL.map e2) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (μR.map e2) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_apply, charFun_apply]
  rw [integral_map e2.measurable.aemeasurable (by fun_prop),
    integral_map e2.measurable.aemeasurable (by fun_prop)]
  have hinner2 : ∀ p : ℝ × ℝ, ⟪e2 p, t⟫_ℝ = t 0 * p.1 + t 1 * p.2 := by
    intro p
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [e2, dotProduct, Fin.sum_univ_two, MeasurableEquiv.finTwoArrow]
  simp_rw [hinner2]
  rw [integral_map (measurable_blockMap u v r).aemeasurable (by fun_prop),
    integral_map (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)).aemeasurable (by fun_prop)]
  let s1 : ℝ := t 0
  let s2 : ℝ := t 1
  -- Compute RHS
  have hR_rew : (fun p : ℝ × ℝ =>
      Complex.exp (((s1 * p.1 + s2 * (ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) : ℝ) : ℂ) * Complex.I)) =
      fun p => Complex.exp (Complex.I * (((s1 + s2 * ρ) * p.1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((s2 * Real.sqrt (1 - ρ ^ 2)) * p.2 : ℝ) : ℂ)) := by
    ext p; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hR_val : ∫ p : ℝ × ℝ,
      Complex.exp (((s1 * p.1 + s2 * (ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) : ℝ) : ℂ) * Complex.I)
        ∂(gamma1.prod gamma1) =
      Complex.exp (-(((s1 ^ 2 + 2 * ρ * s1 * s2 + s2 ^ 2 : ℝ) : ℂ) / 2)) := by
    rw [hR_rew,
      integral_prod_mul
        (f := fun x : ℝ => Complex.exp (Complex.I * (((s1 + s2 * ρ) * x : ℝ) : ℂ)))
        (g := fun y : ℝ => Complex.exp (Complex.I * (((s2 * Real.sqrt (1 - ρ ^ 2)) * y : ℝ) : ℂ))),
      integral_cexp_gamma1, integral_cexp_gamma1, ← Complex.exp_add]
    congr 1
    have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1mρ
    have hsqC : ((Real.sqrt (1 - ρ ^ 2) : ℂ) ^ 2) = 1 - (ρ : ℂ) ^ 2 := by exact_mod_cast hsq
    push_cast
    linear_combination -((s2 : ℂ) ^ 2 / 2) * hsqC
  -- Compute LHS
  have hL_rew : (fun p : (Fin d → ℝ) × ℝ × ℝ =>
      Complex.exp (((s1 * (blockMap u v r p).1 + s2 * (blockMap u v r p).2 : ℝ) : ℂ) * Complex.I)) =
      fun p =>
        Complex.exp (Complex.I * ((∑ c : Fin d, (Real.sqrt r * (s1 * u c + s2 * v c)) * p.1 c : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (((s1 * Real.sqrt (1 - r)) * p.2.1 : ℝ) : ℂ)) *
         Complex.exp (Complex.I * (((s2 * Real.sqrt (1 - r)) * p.2.2 : ℝ) : ℂ))) := by
    ext p
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hsum : ∑ c : Fin d, Real.sqrt r * (s1 * u c + s2 * v c) * p.1 c =
        s1 * (Real.sqrt r * ∑ c : Fin d, u c * p.1 c) +
        s2 * (Real.sqrt r * ∑ c : Fin d, v c * p.1 c) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    dsimp only [blockMap]
    rw [hsum]; push_cast; ring
  have hL_val : ∫ p : (Fin d → ℝ) × ℝ × ℝ,
      Complex.exp (((s1 * (blockMap u v r p).1 + s2 * (blockMap u v r p).2 : ℝ) : ℂ) * Complex.I)
        ∂blockMeasure d =
      Complex.exp (-(((s1 ^ 2 + 2 * ρ * s1 * s2 + s2 ^ 2 : ℝ) : ℂ) / 2)) := by
    rw [hL_rew]
    unfold blockMeasure
    rw [integral_prod_mul (f := fun z : Fin d → ℝ =>
          Complex.exp (Complex.I * ((∑ c : Fin d, (Real.sqrt r * (s1 * u c + s2 * v c)) * z c : ℝ) : ℂ)))
        (g := fun q : ℝ × ℝ =>
          Complex.exp (Complex.I * (((s1 * Real.sqrt (1 - r)) * q.1 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((s2 * Real.sqrt (1 - r)) * q.2 : ℝ) : ℂ))),
      integral_prod_mul
        (f := fun x : ℝ => Complex.exp (Complex.I * (((s1 * Real.sqrt (1 - r)) * x : ℝ) : ℂ)))
        (g := fun y : ℝ => Complex.exp (Complex.I * (((s2 * Real.sqrt (1 - r)) * y : ℝ) : ℂ))),
      integral_cexp_gaussMeasure, integral_cexp_gamma1, integral_cexp_gamma1,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hu_sq : ∑ c : Fin d, (u c) ^ 2 = 1 := by
      have h1 : ‖u‖ ^ 2 = ∑ c : Fin d, ‖u c‖ ^ 2 := EuclideanSpace.norm_sq_eq u
      rw [hu, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1.symm
    have hv_sq : ∑ c : Fin d, (v c) ^ 2 = 1 := by
      have h1 : ‖v‖ ^ 2 = ∑ c : Fin d, ‖v c‖ ^ 2 := EuclideanSpace.norm_sq_eq v
      rw [hv, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1.symm
    have huv : ∑ c : Fin d, u c * v c = ⟪u, v⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun c _ => by ring
    have hsum_sq : ∑ c : Fin d, (Real.sqrt r * (s1 * u c + s2 * v c)) ^ 2 =
        r * (s1 ^ 2 + 2 * ⟪u, v⟫_ℝ * s1 * s2 + s2 ^ 2) := by
      have hsr : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
      calc ∑ c : Fin d, (Real.sqrt r * (s1 * u c + s2 * v c)) ^ 2
          = ∑ c : Fin d, r * (s1 ^ 2 * (u c) ^ 2 + 2 * s1 * s2 * (u c * v c) + s2 ^ 2 * (v c) ^ 2) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [mul_pow, hsr]; ring
        _ = r * (s1 ^ 2 * (∑ c, (u c) ^ 2) + 2 * s1 * s2 * (∑ c, u c * v c) + s2 ^ 2 * (∑ c, (v c) ^ 2)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = r * (s1 ^ 2 + 2 * ⟪u, v⟫_ℝ * s1 * s2 + s2 ^ 2) := by
            rw [hu_sq, hv_sq, huv]; ring
    rw [hsum_sq]
    have hsr1 : Real.sqrt (1 - r) ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
    have hsr1C : ((Real.sqrt (1 - r) : ℂ) ^ 2) = 1 - (r : ℂ) := by exact_mod_cast hsr1
    have hρdef : (ρ : ℂ) = (r : ℂ) * (⟪u, v⟫_ℝ : ℂ) := by push_cast [ρ]; rfl
    push_cast
    rw [hρdef]
    linear_combination -((s1 : ℂ) ^ 2 / 2 + (s2 : ℂ) ^ 2 / 2) * hsr1C
  exact hL_val.trans hR_val.symm

/-! ### Part 4: Multivariate Mehler formula -/

noncomputable def hermiteBasis (n : ℕ) :
    HilbertBasis (Fin n → ℕ) ℝ (Lp ℝ 2 (gaussMeasure n)) := by
  let E := Lp ℝ 2 (gaussMeasure n)
  let e : (Fin n → ℕ) → E := fun α => (memLp_psiVec α).toLp (psiVec α)
  have he_ortho : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro α β
    rw [L2.inner_def]
    have hcongr : (fun x => ⟪e α x, e β x⟫_ℝ) =ᵐ[gaussMeasure n]
        fun x => psiVec α x * psiVec β x := by
      filter_upwards [(memLp_psiVec α).coeFn_toLp, (memLp_psiVec β).coeFn_toLp] with x h1 h2
      rw [h1, h2]; simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [integral_congr_ae hcongr, integral_gaussMeasure_eq_gaussExp, gaussExp_psiVec_mul_psiVec]
  have hbot : (Submodule.span ℝ (Set.range e))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro h hh
    have hortho : ∀ α : Fin n → ℕ, ∫ x, h x * psiVec α x ∂gaussMeasure n = 0 := by
      intro α
      have h0 : ⟪e α, h⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hh (e α) (Submodule.subset_span ⟨α, rfl⟩)
      rw [L2.inner_def] at h0
      have hcongr : (fun x => ⟪e α x, h x⟫_ℝ) =ᵐ[gaussMeasure n]
          fun x => h x * psiVec α x := by
        filter_upwards [(memLp_psiVec α).coeFn_toLp] with x h1
        rw [h1]; simp only [RCLike.inner_apply, conj_trivial]
      rwa [integral_congr_ae hcongr] at h0
    have hae := ae_zero_of_ortho_psiVec (Lp.memLp h) hortho
    exact Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 (gaussMeasure n)).symm)
  exact HilbertBasis.mkOfOrthogonalEqBot he_ortho hbot

lemma hermiteBasis_apply {n : ℕ} (α : Fin n → ℕ) :
    hermiteBasis n α = (memLp_psiVec α).toLp (psiVec α) := by
  unfold hermiteBasis
  simp [HilbertBasis.coe_mkOfOrthogonalEqBot]

lemma integral_abs_le_norm_L2 {n : ℕ} (v : Lp ℝ 2 (gaussMeasure n)) :
    ∫ x, |v x| ∂gaussMeasure n ≤ ‖v‖ := by
  let onesL2 : Lp ℝ 2 (gaussMeasure n) := (memLp_const (1 : ℝ)).toLp (fun _ => 1)
  have hv_abs : MemLp (fun x => |v x|) 2 (gaussMeasure n) := (Lp.memLp v).abs
  let av : Lp ℝ 2 (gaussMeasure n) := hv_abs.toLp (fun x => |v x|)
  have h1 : ‖onesL2‖ = 1 := by
    have hsq : ‖onesL2‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hc : (fun x => ⟪onesL2 x, onesL2 x⟫_ℝ) =ᵐ[gaussMeasure n] fun _ => (1 : ℝ) := by
        filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with x hx
        rw [hx]; simp [RCLike.inner_apply]
      rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]
    nlinarith [norm_nonneg onesL2]
  have hav_norm : ‖av‖ = ‖v‖ := by
    have hsq : ‖av‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hv_abs.coeFn_toLp] with x hx
      rw [hx]; simp only [RCLike.inner_apply, conj_trivial]
      rw [← sq, ← sq, sq_abs]
    nlinarith [norm_nonneg av, norm_nonneg v]
  have hinner : ∫ x, |v x| ∂gaussMeasure n = ⟪onesL2, av⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, hv_abs.coeFn_toLp] with x h1x h2x
    rw [h1x, h2x]; simp [RCLike.inner_apply]
  rw [hinner]
  calc ⟪onesL2, av⟫_ℝ ≤ ‖onesL2‖ * ‖av‖ := real_inner_le_norm onesL2 av
    _ = ‖v‖ := by rw [h1, hav_norm, one_mul]

lemma mehler_formula {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : GrothendieckLB.IsSignFn f) (hg : GrothendieckLB.IsSignFn g)
    (ρ : ℝ) (hρ : |ρ| ≤ 1) :
    ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
      f p.1 * g (fun i => ρ * p.1 i + Real.sqrt (1 - ρ ^ 2) * p.2 i)
        ∂((gaussMeasure n).prod (gaussMeasure n)) =
      ∑' m, coeff m f g * ρ ^ m := by
  let b_coeff : ℝ := Real.sqrt (1 - ρ ^ 2)
  have h1mρ : 0 ≤ 1 - ρ ^ 2 := by
    have ⟨h1, h2⟩ := abs_le.mp hρ
    nlinarith
  have hab : ρ ^ 2 + b_coeff ^ 2 = 1 := by
    dsimp [b_coeff]; rw [Real.sq_sqrt h1mρ]; ring
  let μ2 : Measure ((Fin n → ℝ) × (Fin n → ℝ)) := (gaussMeasure n).prod (gaussMeasure n)
  let φ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun p i => ρ * p.1 i + b_coeff * p.2 i
  have hφ_meas : Measurable φ := by unfold φ; fun_prop
  have hφ_map : μ2.map φ = gaussMeasure n := map_linear_gaussMeasure_prod ρ b_coeff hab
  let b := hermiteBasis n
  let gL2 : Lp ℝ 2 (gaussMeasure n) := (memLp_signFn hg).toLp g
  have hrepr : ∀ α : Fin n → ℕ, b.repr gL2 α = hhat g α := by
    intro α
    rw [b.repr_apply_apply, hermiteBasis_apply, L2.inner_def]
    have hc : (fun x => ⟪((memLp_psiVec α).toLp (psiVec α)) x, gL2 x⟫_ℝ) =ᵐ[gaussMeasure n]
        fun x => g x * psiVec α x := by
      filter_upwards [(memLp_psiVec α).coeFn_toLp, (memLp_signFn hg).coeFn_toLp] with x h1 h2
      rw [h1, h2]; simp only [RCLike.inner_apply, conj_trivial]
    rw [integral_congr_ae hc, integral_gaussMeasure_eq_gaussExp]; rfl
  have hf_abs : ∀ x, |f x| = 1 := fun x => by rcases hf.2 x with h | h <;> simp [h]
  have hI_basis : ∀ α : Fin n → ℕ,
      ∫ p, f p.1 * psiVec α (φ p) ∂μ2 = hhat f α * ρ ^ (∑ i, α i) := by
    intro α
    have hint : Integrable (fun p => f p.1 * psiVec α (φ p)) μ2 := by
      have h1 : Integrable (fun p => |psiVec α (φ p)|) μ2 := by
        have hgi : Integrable (fun z => |psiVec α z|) (gaussMeasure n) :=
          ((memLp_psiVec α).integrable one_le_two).norm
        rw [← hφ_map] at hgi
        exact (integrable_map_measure hgi.1 hφ_meas.aemeasurable).mp hgi
      refine h1.mono' ?_ (ae_of_all _ fun p => ?_)
      · exact ((hf.1.comp measurable_fst).mul ((measurable_psiVec α).comp hφ_meas)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, hf_abs, one_mul]
    rw [integral_prod _ hint]
    have hinner : ∀ x : Fin n → ℝ,
        ∫ y, f x * psiVec α (φ (x, y)) ∂gaussMeasure n =
          ρ ^ (∑ i, α i) * (f x * psiVec α x) := by
      intro x
      rw [integral_const_mul, integral_psiVec_linear_gaussMeasure ρ b_coeff hab α x]
      ring
    simp_rw [hinner, integral_const_mul, integral_gaussMeasure_eq_gaussExp]
    unfold hhat; ring
  -- Show HasSum (fun α => hhat f α * hhat g α * ρ ^ (∑ i, α i)) (∫ p, f p.1 * g (φ p) ∂μ2)
  have hsum_α : HasSum (fun α : Fin n → ℕ => hhat f α * hhat g α * ρ ^ (∑ i, α i))
      (∫ p, f p.1 * g (φ p) ∂μ2) := by
    have hrep := b.hasSum_repr gL2
    rw [HasSum] at hrep ⊢
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hnorm : Filter.Tendsto (fun s : Finset (Fin n → ℕ) =>
        ‖gL2 - ∑ α ∈ s, b.repr gL2 α • b α‖) Filter.atTop (nhds 0) := by
      have h1 := (hrep.const_sub gL2).norm
      simpa using h1
    rw [Metric.tendsto_nhds] at hnorm
    filter_upwards [hnorm ε hε] with s hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hs
    let gs : (Fin n → ℝ) → ℝ := fun z => ∑ α ∈ s, hhat g α * psiVec α z
    have hgs_ae : (∑ α ∈ s, b.repr gL2 α • b α : Lp ℝ 2 (gaussMeasure n)) =ᵐ[gaussMeasure n] gs := by
      have h1 : ∀ t : Finset (Fin n → ℕ),
          (∑ α ∈ t, b.repr gL2 α • b α : Lp ℝ 2 (gaussMeasure n)) =ᵐ[gaussMeasure n]
            fun z => ∑ α ∈ t, hhat g α * psiVec α z := by
        intro t
        classical
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero ℝ 2 (gaussMeasure n)
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha]
          have hadd := Lp.coeFn_add (b.repr gL2 a • b a) (∑ α ∈ t, b.repr gL2 α • b α)
          have hsmul := Lp.coeFn_smul (b.repr gL2 a) (b a)
          have hb := (memLp_psiVec a).coeFn_toLp
          filter_upwards [hadd, hsmul, hb, ih] with z h1z h2z h3z h4z
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_insert ha] at h1z h2z ⊢
          rw [h1z, h2z, hermiteBasis_apply, h3z, h4z, hrepr a]
      exact h1 s
    have hdiff_ae : (fun z => g z - gs z) =ᵐ[gaussMeasure n]
        fun z => (gL2 - ∑ α ∈ s, b.repr gL2 α • b α : Lp ℝ 2 (gaussMeasure n)) z := by
      filter_upwards [(memLp_signFn hg).coeFn_toLp, hgs_ae,
        Lp.coeFn_sub gL2 (∑ α ∈ s, b.repr gL2 α • b α)] with z h1z h2z h3z
      simp only [Pi.sub_apply] at h3z
      rw [h3z, h1z, h2z]
    have hI_gs : ∫ p, f p.1 * gs (φ p) ∂μ2 =
        ∑ α ∈ s, hhat f α * hhat g α * ρ ^ (∑ i, α i) := by
      have hpt : (fun p => f p.1 * gs (φ p)) =
          fun p => ∑ α ∈ s, hhat g α * (f p.1 * psiVec α (φ p)) := by
        ext p; simp only [gs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      rw [hpt, integral_finsetSum]
      · refine Finset.sum_congr rfl fun α _ => ?_
        rw [integral_const_mul, hI_basis α]; ring
      · intro α _
        have h1 : Integrable (fun p => |psiVec α (φ p)|) μ2 := by
          have hgi : Integrable (fun z => |psiVec α z|) (gaussMeasure n) :=
            ((memLp_psiVec α).integrable one_le_two).norm
          rw [← hφ_map] at hgi
          exact (integrable_map_measure hgi.1 hφ_meas.aemeasurable).mp hgi
        refine (h1.mono' ?_ (ae_of_all _ fun p => ?_)).const_mul _
        · exact ((hf.1.comp measurable_fst).mul ((measurable_psiVec α).comp hφ_meas)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, hf_abs, one_mul]
    have hI_g_int : Integrable (fun p => f p.1 * g (φ p)) μ2 := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun p => ?_)
      · exact ((hf.1.comp measurable_fst).mul (hg.1.comp hφ_meas)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, hf_abs, one_mul]
        rcases hg.2 (φ p) with h | h <;> simp [h]
    have hI_gs_int : Integrable (fun p => f p.1 * gs (φ p)) μ2 := by
      have hpt : (fun p => f p.1 * gs (φ p)) =
          fun p => ∑ α ∈ s, hhat g α * (f p.1 * psiVec α (φ p)) := by
        ext p; simp only [gs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      rw [hpt]
      refine integrable_finset_sum _ fun α _ => ?_
      have h1 : Integrable (fun p => |psiVec α (φ p)|) μ2 := by
        have hgi : Integrable (fun z => |psiVec α z|) (gaussMeasure n) :=
          ((memLp_psiVec α).integrable one_le_two).norm
        rw [← hφ_map] at hgi
        exact (integrable_map_measure hgi.1 hφ_meas.aemeasurable).mp hgi
      refine (h1.mono' ?_ (ae_of_all _ fun p => ?_)).const_mul _
      · exact ((hf.1.comp measurable_fst).mul ((measurable_psiVec α).comp hφ_meas)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, hf_abs, one_mul]
    rw [Real.dist_eq, ← hI_gs, ← integral_sub hI_gs_int hI_g_int]
    have hbound : |∫ p, (f p.1 * gs (φ p) - f p.1 * g (φ p)) ∂μ2| ≤
        ∫ p, |g (φ p) - gs (φ p)| ∂μ2 := by
      calc |∫ p, (f p.1 * gs (φ p) - f p.1 * g (φ p)) ∂μ2|
          = ‖∫ p, (f p.1 * gs (φ p) - f p.1 * g (φ p)) ∂μ2‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ p, ‖f p.1 * gs (φ p) - f p.1 * g (φ p)‖ ∂μ2 := norm_integral_le_integral_norm _
        _ = ∫ p, |g (φ p) - gs (φ p)| ∂μ2 := by
            congr 1; ext p
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, hf_abs, one_mul, abs_sub_comm]
    have hpush : ∫ p, |g (φ p) - gs (φ p)| ∂μ2 = ∫ z, |g z - gs z| ∂gaussMeasure n := by
      have hm : AEStronglyMeasurable (fun z => |g z - gs z|) (μ2.map φ) := by
        have hgs_m : Measurable gs := Finset.measurable_sum _ fun α _ =>
          measurable_const.mul (measurable_psiVec α)
        exact (hg.1.sub hgs_m).abs.aestronglyMeasurable
      rw [← hφ_map, integral_map hφ_meas.aemeasurable hm]
    have hcongr_abs : ∫ z, |g z - gs z| ∂gaussMeasure n =
        ∫ z, |(gL2 - ∑ α ∈ s, b.repr gL2 α • b α : Lp ℝ 2 (gaussMeasure n)) z| ∂gaussMeasure n := by
      refine integral_congr_ae ?_
      filter_upwards [hdiff_ae] with z hz
      rw [hz]
    calc |∫ p, (f p.1 * gs (φ p) - f p.1 * g (φ p)) ∂μ2|
        ≤ ∫ p, |g (φ p) - gs (φ p)| ∂μ2 := hbound
      _ = ∫ z, |g z - gs z| ∂gaussMeasure n := hpush
      _ = ∫ z, |(gL2 - ∑ α ∈ s, b.repr gL2 α • b α : Lp ℝ 2 (gaussMeasure n)) z| ∂gaussMeasure n :=
          hcongr_abs
      _ ≤ ‖gL2 - ∑ α ∈ s, b.repr gL2 α • b α‖ := integral_abs_le_norm_L2 _
      _ < ε := hs
  -- Group hsum_α by degree m = ∑ i, α i
  have hgroup : HasSum (fun m : ℕ => coeff m f g * ρ ^ m) (∫ p, f p.1 * g (φ p) ∂μ2) := by
    have h1 := hsum_α.tsum_fiberwise (fun α : Fin n → ℕ => ∑ i, α i)
    refine h1.congr_fun fun m => ?_
    rw [coeff_eq_sum_hhat]
    let equiv : {α // α ∈ Finset.Nat.antidiagonalTuple n m} ≃ {α : Fin n → ℕ // ∑ i, α i = m} :=
      Equiv.subtypeEquivRight fun α => Finset.Nat.mem_antidiagonalTuple
    have hts : (∑' α : {α : Fin n → ℕ // ∑ i, α i = m},
          hhat f α.1 * hhat g α.1 * ρ ^ (∑ i, α.1 i)) =
        ∑' α : {α // α ∈ Finset.Nat.antidiagonalTuple n m},
          hhat f α.1 * hhat g α.1 * ρ ^ m := by
      have h2 := (equiv.tsum_eq (fun α : {α : Fin n → ℕ // ∑ i, α i = m} =>
        hhat f α.1 * hhat g α.1 * ρ ^ (∑ i, α.1 i))).symm
      rw [h2]
      refine tsum_congr fun α => ?_
      have hdeg : ∑ i, α.1 i = m := Finset.Nat.mem_antidiagonalTuple.mp α.2
      simp only [equiv, Equiv.subtypeEquivRight_apply_coe, hdeg]
    change (∑ α ∈ Finset.Nat.antidiagonalTuple n m, hhat f α * hhat g α) * ρ ^ m =
      ∑' α : {α : Fin n → ℕ // ∑ i, α i = m}, hhat f α.1 * hhat g α.1 * ρ ^ (∑ i, α.1 i)
    rw [hts, tsum_fintype,
      Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple n m)
        (fun α => hhat f α * hhat g α * ρ ^ m),
      Finset.sum_mul]
  exact hgroup.tsum_eq.symm

/-! ### Part 5: Rounded matrix objective inequality for MixedScheme -/

lemma scheme_rounding_inequality {n : ℕ} (S : GrothendieckLB.MixedScheme n)
    (m n' d : ℕ) (A : Matrix (Fin m) (Fin n') ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (v : Fin n' → EuclideanSpace ℝ (Fin d))
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ∑ i, ∑ j, A i j * (∑' k, schemeCoeff S k * (r * ⟪u i, v j⟫_ℝ) ^ k) ≤
      GrothendieckConstant.optValue A := by
  letI := S.mΩ
  have := S.prob
  let ΩG := Fin n → ((Fin d → ℝ) × ℝ × ℝ)
  let μG : Measure ΩG := Measure.pi (fun _ : Fin n => blockMeasure d)
  have : IsProbabilityMeasure μG := by dsimp [μG]; infer_instance
  let μAll : Measure (S.Ω × ΩG) := S.μ.prod μG
  have : IsProbabilityMeasure μAll := inferInstance
  let Xf : Fin m → ΩG → (Fin n → ℝ) := fun i g a =>
    Real.sqrt r * (∑ c : Fin d, u i c * (g a).1 c) + Real.sqrt (1 - r) * (g a).2.1
  let Yf : Fin n' → ΩG → (Fin n → ℝ) := fun j g a =>
    Real.sqrt r * (∑ c : Fin d, v j c * (g a).1 c) + Real.sqrt (1 - r) * (g a).2.2
  have hXf_meas : ∀ i, Measurable (Xf i) := fun i => by
    unfold Xf; refine measurable_pi_lambda _ fun a => ?_; fun_prop
  have hYf_meas : ∀ j, Measurable (Yf j) := fun j => by
    unfold Yf; refine measurable_pi_lambda _ fun a => ?_; fun_prop
  -- Pointwise bound: for every (ω, g), ∑ i, ∑ j, A i j * F ω (Xf i g) * G ω (Yf j g) ≤ optValue A
  have hbdd_opt : BddAbove (GrothendieckConstant.optSet A) := by
    refine ⟨∑ i, ∑ j, |A i j|, ?_⟩
    rintro s ⟨x, y, hx, hy, rfl⟩
    calc ∑ i, ∑ j, A i j * x i * y j
        ≤ ∑ i, ∑ j, |A i j * x i * y j| :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_abs_self _
      _ = ∑ i, ∑ j, |A i j| := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_mul]
          have hxi : |x i| = 1 := by rcases hx i with h | h <;> simp [h]
          have hyj : |y j| = 1 := by rcases hy j with h | h <;> simp [h]
          rw [hxi, hyj, mul_one, mul_one]
  have hpt_le : ∀ p : S.Ω × ΩG,
      ∑ i, ∑ j, A i j * S.F p.1 (Xf i p.2) * S.G p.1 (Yf j p.2) ≤
        GrothendieckConstant.optValue A := by
    intro p
    refine le_csSup hbdd_opt ?_
    exact ⟨fun i => S.F p.1 (Xf i p.2), fun j => S.G p.1 (Yf j p.2),
      fun i => (S.sign_F p.1).2 _, fun j => (S.sign_G p.1).2 _, rfl⟩
  -- Measurability and integrability of each (i, j) term on μAll
  have hterm_int : ∀ i j, Integrable
      (fun p : S.Ω × ΩG => A i j * S.F p.1 (Xf i p.2) * S.G p.1 (Yf j p.2)) μAll := by
    intro i j
    refine (integrable_const |A i j|).mono' ?_ (ae_of_all _ fun p => ?_)
    · have hFm : Measurable (fun p : S.Ω × ΩG => S.F p.1 (Xf i p.2)) :=
        S.measurable_F.comp (measurable_fst.prodMk ((hXf_meas i).comp measurable_snd))
      have hGm : Measurable (fun p : S.Ω × ΩG => S.G p.1 (Yf j p.2)) :=
        S.measurable_G.comp (measurable_fst.prodMk ((hYf_meas j).comp measurable_snd))
      exact ((measurable_const.mul hFm).mul hGm).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hF : |S.F p.1 (Xf i p.2)| = 1 := by rcases (S.sign_F p.1).2 (Xf i p.2) with h | h <;> simp [h]
      have hG : |S.G p.1 (Yf j p.2)| = 1 := by rcases (S.sign_G p.1).2 (Yf j p.2) with h | h <;> simp [h]
      rw [hF, hG, mul_one, mul_one]
  -- Evaluate each (i, j) integral on μAll
  have hpair_eval : ∀ i j,
      ∫ p : S.Ω × ΩG, S.F p.1 (Xf i p.2) * S.G p.1 (Yf j p.2) ∂μAll =
        ∑' k, schemeCoeff S k * (r * ⟪u i, v j⟫_ℝ) ^ k := by
    intro i j
    let ρ : ℝ := r * ⟪u i, v j⟫_ℝ
    have hρ_lt1 : |ρ| < 1 := by
      have hcs : |⟪u i, v j⟫_ℝ| ≤ 1 := by
        have h := abs_real_inner_le_norm (u i) (v j)
        rw [hu i, hv j, mul_one] at h; exact h
      rw [abs_mul, abs_of_pos hr0]
      nlinarith [abs_nonneg ⟪u i, v j⟫_ℝ]
    have hρ_le1 : |ρ| ≤ 1 := le_of_lt hρ_lt1
    have hFG_int : Integrable (fun p : S.Ω × ΩG => S.F p.1 (Xf i p.2) * S.G p.1 (Yf j p.2)) μAll := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun p => ?_)
      · have hFm : Measurable (fun p : S.Ω × ΩG => S.F p.1 (Xf i p.2)) :=
          S.measurable_F.comp (measurable_fst.prodMk ((hXf_meas i).comp measurable_snd))
        have hGm : Measurable (fun p : S.Ω × ΩG => S.G p.1 (Yf j p.2)) :=
          S.measurable_G.comp (measurable_fst.prodMk ((hYf_meas j).comp measurable_snd))
        exact (hFm.mul hGm).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        have hF : |S.F p.1 (Xf i p.2)| = 1 := by rcases (S.sign_F p.1).2 (Xf i p.2) with h | h <;> simp [h]
        have hG : |S.G p.1 (Yf j p.2)| = 1 := by rcases (S.sign_G p.1).2 (Yf j p.2) with h | h <;> simp [h]
        rw [hF, hG, mul_one]
    rw [integral_prod _ hFG_int]
    -- Identify the pushforward of μG under g ↦ (Xf i g, Yf j g)
    have hlaw : μG.map (fun g => (Xf i g, Yf j g)) =
        ((gaussMeasure n).prod (gaussMeasure n)).map
          (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
            (p.1, fun a => ρ * p.1 a + Real.sqrt (1 - ρ ^ 2) * p.2 a)) := by
      let eArr := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
      have h1 : μG.map (fun g : ΩG => fun a : Fin n => blockMap (u i) (v j) r (g a)) =
          Measure.pi (fun _ : Fin n =>
            (gamma1.prod gamma1).map (fun p : ℝ × ℝ =>
              (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2))) := by
        have : ∀ _ : Fin n, IsProbabilityMeasure ((blockMeasure d).map (blockMap (u i) (v j) r)) :=
          fun _ => Measure.isProbabilityMeasure_map (measurable_blockMap (u i) (v j) r).aemeasurable
        rw [Measure.pi_map_pi (fun _ => (measurable_blockMap (u i) (v j) r).aemeasurable)]
        simp_rw [map_blockMap_eq_corr2D (u i) (v j) (hu i) (hv j) r (le_of_lt hr0) (le_of_lt hr1)]
        rfl
      have h2 : Measure.pi (fun _ : Fin n =>
            (gamma1.prod gamma1).map (fun p : ℝ × ℝ =>
              (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2))) =
          (Measure.pi fun _ : Fin n => gamma1.prod gamma1).map
            (fun p : Fin n → ℝ × ℝ => fun a : Fin n =>
              ((p a).1, ρ * (p a).1 + Real.sqrt (1 - ρ ^ 2) * (p a).2)) := by
        have : ∀ _ : Fin n, IsProbabilityMeasure
            ((gamma1.prod gamma1).map (fun p : ℝ × ℝ =>
              (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2))) :=
          fun _ => Measure.isProbabilityMeasure_map (by fun_prop)
        exact (Measure.pi_map_pi (fun _ =>
          (by fun_prop : Measurable fun p : ℝ × ℝ =>
            (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)).aemeasurable)).symm
      have h3 := congrArg (Measure.map eArr) (h1.trans h2)
      rw [Measure.map_map eArr.measurable (by refine measurable_pi_lambda _ fun a =>
            (measurable_blockMap (u i) (v j) r).comp (measurable_pi_apply a)),
        Measure.map_map eArr.measurable (by refine measurable_pi_lambda _ fun a => by fun_prop)] at h3
      have hmp := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
        (fun _ => gamma1) (fun _ => gamma1)).map_eq
      change _ = Measure.map _ ((Measure.pi fun _ => gamma1).prod (Measure.pi fun _ => gamma1))
      rw [← hmp, Measure.map_map (by fun_prop) eArr.measurable]
      exact h3
    -- Evaluate inner integral for each ω using hlaw + mehler_formula
    have hinner_ω : ∀ ω : S.Ω,
        ∫ g : ΩG, S.F ω (Xf i g) * S.G ω (Yf j g) ∂μG =
          ∑' k, coeff k (S.F ω) (S.G ω) * ρ ^ k := by
      intro ω
      have hm_prod : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => S.F ω p.1 * S.G ω p.2) :=
        ((S.sign_F ω).1.comp measurable_fst).mul ((S.sign_G ω).1.comp measurable_snd)
      have hstep1 : ∫ g : ΩG, S.F ω (Xf i g) * S.G ω (Yf j g) ∂μG =
          ∫ p : (Fin n → ℝ) × (Fin n → ℝ), S.F ω p.1 * S.G ω p.2 ∂(μG.map (fun g => (Xf i g, Yf j g))) := by
        rw [integral_map ((hXf_meas i).prodMk (hYf_meas j)).aemeasurable hm_prod.aestronglyMeasurable]
      rw [hstep1, hlaw,
        integral_map (by fun_prop) hm_prod.aestronglyMeasurable]
      exact mehler_formula (S.sign_F ω) (S.sign_G ω) ρ hρ_le1
    simp_rw [hinner_ω]
    -- Interchange ∫ ω and ∑' k via hasSum_integral_of_summable_integral_norm
    have hF_int : ∀ k : ℕ, Integrable (fun ω => coeff k (S.F ω) (S.G ω) * ρ ^ k) S.μ := fun k =>
      (GrothendieckPD.Digits.lemma_2_5_coeff_integrable n k S).mul_const (ρ ^ k)
    have hF_sum : Summable (fun k : ℕ => ∫ ω, ‖coeff k (S.F ω) (S.G ω) * ρ ^ k‖ ∂S.μ) := by
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
        (fun k => ?_) (summable_geometric_of_lt_one (abs_nonneg ρ) hρ_lt1)
      have hle : ∀ ω, ‖coeff k (S.F ω) (S.G ω) * ρ ^ k‖ ≤ |ρ| ^ k := by
        intro ω
        have hl1 := GrothendieckPD.Digits.lemma_2_5_coeff_l1 n (S.F ω) (S.G ω) (S.sign_F ω) (S.sign_G ω)
        have hck : |coeff k (S.F ω) (S.G ω)| ≤ 1 := by
          have h1 : |coeff k (S.F ω) (S.G ω)| ≤ ∑' m, |coeff m (S.F ω) (S.G ω)| :=
            hl1.1.le_tsum k (fun _ _ => abs_nonneg _)
          exact h1.trans hl1.2
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        nlinarith [pow_nonneg (abs_nonneg ρ) k]
      calc ∫ ω, ‖coeff k (S.F ω) (S.G ω) * ρ ^ k‖ ∂S.μ
          ≤ ∫ _ : S.Ω, |ρ| ^ k ∂S.μ :=
            integral_mono (hF_int k).norm (integrable_const _) hle
        _ = |ρ| ^ k := by rw [integral_const, probReal_univ, one_smul]
    have hhas := hasSum_integral_of_summable_integral_norm hF_int hF_sum
    have hts := hhas.tsum_eq.symm
    rw [hts]
    refine tsum_congr fun k => ?_
    rw [integral_mul_const]
    rfl
  -- Integrate the pointwise inequality over μAll
  have hint_lhs : Integrable
      (fun p : S.Ω × ΩG => ∑ i, ∑ j, A i j * S.F p.1 (Xf i p.2) * S.G p.1 (Yf j p.2)) μAll :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hterm_int i j
  have hle_int := integral_mono hint_lhs (integrable_const (GrothendieckConstant.optValue A)) hpt_le
  rw [integral_const, probReal_univ, one_smul] at hle_int
  have hlhs_eq : ∫ p : S.Ω × ΩG,
        (∑ i, ∑ j, A i j * S.F p.1 (Xf i p.2) * S.G p.1 (Yf j p.2)) ∂μAll =
      ∑ i, ∑ j, A i j * (∑' k, schemeCoeff S k * (r * ⟪u i, v j⟫_ℝ) ^ k) := by
    rw [integral_finsetSum _ fun i _ => integrable_finset_sum _ fun j _ => hterm_int i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hterm_int i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : (fun p : S.Ω × ΩG => A i j * S.F p.1 (Xf i p.2) * S.G p.1 (Yf j p.2)) =
        fun p => A i j * (S.F p.1 (Xf i p.2) * S.G p.1 (Yf j p.2)) := by ext p; ring
    rw [hmul, integral_const_mul, hpair_eval i j]
  rwa [hlhs_eq] at hle_int

lemma tsum_shift2_eq_odd (c : ℕ → ℝ) (hc : Summable (fun m => |c m|))
    (heven : ∀ k, c (2 * k) = 0) :
    (∑' k : ℕ, |c (k + 2)|) = ∑' k : ℕ, |c (2 * k + 3)| := by
  have hs : Summable (fun k : ℕ => |c (k + 2)|) :=
    hc.comp_injective (fun _ _ h => by omega)
  have h1 : Summable (fun k : ℕ => |c (2 * k + 2)|) :=
    hs.comp_injective (fun _ _ h => by omega)
  have h2 : Summable (fun k : ℕ => |c (2 * k + 1 + 2)|) :=
    hs.comp_injective (fun _ _ h => by omega)
  have hsplit := tsum_even_add_odd (f := fun k => |c (k + 2)|) h1 h2
  have hev : (∑' k : ℕ, |c (2 * k + 2)|) = 0 := by
    have h0 : ∀ k, |c (2 * k + 2)| = 0 := fun k => by
      have hk := heven (k + 1)
      have hidx : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [hidx] at hk
      simp [hk]
    simp [h0]
  rw [← hsplit, hev, zero_add]

end Lemma21

theorem solution (n : ℕ) (S : GrothendieckLB.MixedScheme n)
    (hS : GrothendieckPD.Digits.IsOddScheme S) :
    GrothendieckPD.Digits.krivineValue (GrothendieckPD.Digits.schemeCoeff S) ≤
      (GrothendieckConstant.grothendieckConst)⁻¹ := by
  have hK_pos : 0 < GrothendieckConstant.grothendieckConst := by
    have h := GrothendieckConstant.grothendieckConst_bounds.1
    have hpi : 0 < Real.pi := Real.pi_pos
    linarith
  by_cases hkv : 0 < GrothendieckPD.Digits.krivineValue (GrothendieckPD.Digits.schemeCoeff S)
  · let c : ℕ → ℝ := GrothendieckPD.Digits.schemeCoeff S
    let b : ℕ → ℝ := fun k => (Real.pi / 2) * c k
    let H : ℝ → ℝ := fun t => ∑' k, b k * t ^ k
    let γ : ℝ := (Real.pi / 2) * GrothendieckPD.Digits.krivineValue c
    have hpi2 : 0 < Real.pi / 2 := by positivity
    have hγ : 0 < γ := mul_pos hpi2 hkv
    have hscheme_l1 : Summable (fun m => |c m|) :=
      (GrothendieckPD.Digits.lemma_2_5_scheme_l1 n S).1
    have hb_abs : Summable (fun m => |b m|) := by
      have h1 := hscheme_l1.mul_left (Real.pi / 2)
      refine h1.congr fun m => ?_
      dsimp only [b]; rw [abs_mul, abs_of_pos hpi2]
    have hser : ∀ t : ℝ, |t| < 1 → HasSum (fun k => b k * t ^ k) (H t) := by
      intro t ht
      have hsum : Summable (fun k => b k * t ^ k) := by
        refine Summable.of_norm_bounded (g := fun k => |b k|) hb_abs fun k => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have ht1 : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) (le_of_lt ht)
        nlinarith [abs_nonneg (b k)]
      exact hsum.hasSum
    have heven_c : ∀ k, c (2 * k) = 0 := Lemma21.schemeCoeff_even_eq_zero S hS
    have hzero : b 0 = 0 := by
      have hc0 : c 0 = 0 := heven_c 0
      dsimp only [b]; rw [hc0, mul_zero]
    have hs : Summable (fun k : ℕ => |b (k + 2)|) :=
      hb_abs.comp_injective (fun _ _ h => by omega)
    have htail_eq : (∑' k : ℕ, |b (k + 2)|) =
        (Real.pi / 2) * (∑' k : ℕ, |c (2 * k + 3)|) := by
      have h1 : (∑' k : ℕ, |b (k + 2)|) = (Real.pi / 2) * (∑' k : ℕ, |c (k + 2)|) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k => ?_
        dsimp only [b]; rw [abs_mul, abs_of_pos hpi2]
      rw [h1, Lemma21.tsum_shift2_eq_odd c hscheme_l1 heven_c]
    have hgap : γ + ∑' k, |b (k + 2)| ≤ b 1 := by
      rw [htail_eq]
      dsimp only [γ, b, GrothendieckPD.Digits.krivineValue]
      linarith
    have hround : ∀ (m n' d : ℕ) (A : Matrix (Fin m) (Fin n') ℝ)
        (u : Fin m → EuclideanSpace ℝ (Fin d)) (v : Fin n' → EuclideanSpace ℝ (Fin d)),
        (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) → ∀ r : ℝ, 0 < r → r < 1 →
          (∑ i, ∑ j, A i j * H (r * inner ℝ (u i) (v j))) ≤
            Real.pi / 2 * GrothendieckConstant.optValue A := by
      intro m n' d A u v hu hv r hr0 hr1
      have hH_eq : ∀ t : ℝ, H t = (Real.pi / 2) * ∑' k, c k * t ^ k := by
        intro t
        dsimp only [H, b]
        rw [← tsum_mul_left]
        refine tsum_congr fun k => by ring
      simp_rw [hH_eq]
      have hfactor : (∑ i, ∑ j, A i j * (Real.pi / 2 * ∑' k, c k * (r * inner ℝ (u i) (v j)) ^ k)) =
          Real.pi / 2 * (∑ i, ∑ j, A i j * ∑' k, c k * (r * inner ℝ (u i) (v j)) ^ k) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left
        (Lemma21.scheme_rounding_inequality S m n' d A u v hu hv r hr0 hr1)
        (le_of_lt hpi2)
    have hbound := GrothendieckLB.Supplement.grothendieck_bound_of_rounded_correlation
      H b γ hγ hser hzero hs hgap hround
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hsimp : Real.pi / (2 * γ) =
        (GrothendieckPD.Digits.krivineValue c)⁻¹ := by
      dsimp only [γ]
      field_simp [hpi_ne, ne_of_gt hkv]
    rw [hsimp] at hbound
    exact (le_inv_comm₀ hK_pos hkv).mp hbound
  · have hle : GrothendieckPD.Digits.krivineValue (GrothendieckPD.Digits.schemeCoeff S) ≤ 0 :=
      le_of_not_gt hkv
    exact hle.trans (inv_nonneg.mpr (le_of_lt hK_pos))
