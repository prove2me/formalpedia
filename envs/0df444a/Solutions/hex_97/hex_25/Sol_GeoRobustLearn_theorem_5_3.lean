-- Prove2me | solution 1 for GeoRobustLearn.theorem_5_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:23:25.226506+00:00
-- url     : https://prove2.me/submissions/24550a2b-21e9-4d66-a6c5-d2ec1e271103

import Definitions.hex_c0.hex_20.Def_GeoRobustLearn_OffsetLift
import Definitions.hex_fc.hex_d2.Def_GeoRobustLearn_CertDefect
import Theorems.hex_e5.hex_4a.Thm_GeoRobustLearn_proposition_5_5
import Theorems.hex_97.hex_f1.Thm_GeoRobustLearn_proposition_5_7

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GeoRobustLearn.Dev.Calc

open GeoLipLearn.Agnostic GeoRobustLearn

theorem lift_add {d : ℕ} (x y : Space d) (a b : ℝ) : lift (x + y) (a + b) = lift x a + lift y b := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [lift, Fin.snoc]
  | cast i => simp [lift, Fin.snoc]

theorem lift_smul {d : ℕ} (t : ℝ) (x : Space d) (a : ℝ) : lift (t • x) (t * a) = t • lift x a := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [lift, Fin.snoc]
  | cast i => simp [lift, Fin.snoc]

end GeoRobustLearn.Dev.Calc
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Deriv

open GeoLipLearn.Agnostic GeoRobustLearn

instance gaussianIsGaussian (n : ℕ) : IsGaussian (gaussian n) := by
  unfold gaussian; infer_instance

instance gaussianIsProb (n : ℕ) : IsProbabilityMeasure (gaussian n) := by
  unfold gaussian; infer_instance

end GeoRobustLearn.Dev.Deriv
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Harnack

end GeoRobustLearn.Dev.Harnack
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Harnack

open GeoLipLearn.Agnostic GeoRobustLearn

end GeoRobustLearn.Dev.Harnack
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn

open GeoLipLearn.Agnostic

theorem Dev.Harnack.sigma_pos {s : ℝ} (hs : 0 < s) : 0 < sigma s := by
  unfold sigma
  apply Real.sqrt_pos.2
  have : Real.exp (-2 * s) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  linarith

theorem Dev.Harnack.rho_pos (s : ℝ) : 0 < rho s := Real.exp_pos _

end GeoRobustLearn
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.P55

open GeoLipLearn.Agnostic GeoRobustLearn

theorem measurable_certDefect {n : ℕ} (F : Space (n+1) → ℝ) : Measurable (certDefect F) := by
  have h1 : ∀ v : Space (n+1), Measurable (fun z : Space (n+1) => fderiv ℝ F z v) := fun v =>
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_fderiv ℝ F)
  unfold certDefect gradXNorm offsetDeriv
  exact measurable_const.max
    ((Finset.measurable_sum _ fun i _ => (h1 _).pow_const 2).sqrt.sub (h1 _))

end GeoRobustLearn.Dev.P55
end

section
open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Gauss

open GeoLipLearn.Agnostic GeoRobustLearn

theorem charFun_gaussian_smul {n : ℕ} (c : ℝ) (t : Space n) :
    ∫ x, cexp (inner ℝ x (c • t) * I) ∂gaussian n = cexp (-(c ^ 2 * ‖t‖ ^ 2) / 2) := by
  have := charFun_stdGaussian (E := Space n) (c • t)
  rw [charFun_apply] at this
  rw [show gaussian n = stdGaussian (Space n) from rfl, this, norm_smul, Real.norm_eq_abs]
  congr 1
  have : ((|c| : ℝ) : ℂ) ^ 2 = (c : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
  push_cast
  rw [mul_pow, this]

theorem ou_invariant (n : ℕ) (s : ℝ) (hs : 0 < s) :
    ((gaussian n).prod (gaussian n)).map (fun p : Space n × Space n => rho s • p.1 + sigma s • p.2) =
      gaussian n := by
  have hmeas : Measurable (fun p : Space n × Space n => rho s • p.1 + sigma s • p.2) := by fun_prop
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have h1 : ∀ p : Space n × Space n,
      cexp (inner ℝ (rho s • p.1 + sigma s • p.2) t * I) =
        cexp (inner ℝ p.1 (rho s • t) * I) * cexp (inner ℝ p.2 (sigma s • t) * I) := by
    intro p
    rw [← Complex.exp_add, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right]
    congr 1; push_cast; ring
  simp_rw [h1]
  rw [integral_prod_mul (fun x : Space n => cexp (inner ℝ x (rho s • t) * I))
    (fun x : Space n => cexp (inner ℝ x (sigma s • t) * I)), charFun_gaussian_smul, charFun_gaussian_smul,
    ← Complex.exp_add]
  have hρσ : rho s ^ 2 + sigma s ^ 2 = 1 := by
    have e : rho s ^ 2 = Real.exp (-2 * s) := by
      unfold rho; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : sigma s ^ 2 = 1 - Real.exp (-2 * s) := by
      unfold sigma
      apply Real.sq_sqrt
      have : Real.exp (-2 * s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
      linarith
    rw [e, e2]; ring
  rw [show gaussian n = stdGaussian (Space n) from rfl, charFun_stdGaussian]
  congr 1
  push_cast
  have : (rho s : ℂ) ^ 2 + (sigma s : ℂ) ^ 2 = 1 := by exact_mod_cast hρσ
  linear_combination (-(‖t‖:ℂ) ^ 2 / 2) * this

theorem inner_lift {d : ℕ} (x : Space d) (a : ℝ) (t : Space (d+1)) :
    inner ℝ (lift x a) t = inner ℝ x (spatial t) + a * t (Fin.last d) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_castSucc, lift, spatial, Fin.snoc]
  simp [mul_comm]

theorem norm_sq_split {d : ℕ} (t : Space (d+1)) :
    ‖t‖ ^ 2 = ‖spatial t‖ ^ 2 + (t (Fin.last d)) ^ 2 := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity), Fin.sum_univ_castSucc]
  simp [spatial]

theorem gaussian_succ (d : ℕ) :
    ((gaussian d).prod (gaussianReal 0 1)).map (fun p : Space d × ℝ => lift p.1 p.2) =
      gaussian (d+1) := by
  have hmeas : Measurable (fun p : Space d × ℝ => lift p.1 p.2) := by
    unfold lift
    have : Measurable (fun p : Space d × ℝ => (Fin.snoc (fun i : Fin d => p.1 i) p.2 : Fin (d+1) → ℝ)) := by
      refine measurable_pi_lambda _ fun j => ?_
      induction j using Fin.lastCases with
      | last => simpa [Fin.snoc] using measurable_snd
      | cast i =>
        have h : Measurable (fun x : Space d => x.ofLp i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i : Space d →L[ℝ] ℝ).continuous.measurable
        have h2 := h.comp (measurable_fst : Measurable (fun p : Space d × ℝ => p.1))
        have e : (fun p : Space d × ℝ => (Fin.snoc (fun i : Fin d => p.1 i) p.2 : Fin (d+1) → ℝ) i.castSucc)
            = ((fun x : Space d => x.ofLp i) ∘ Prod.fst) := by
          funext p; simp [Fin.snoc]
        rw [e]; exact h2
    exact (MeasurableEquiv.toLp 2 (Fin (d+1) → ℝ)).measurable.comp this
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have h1 : ∀ p : Space d × ℝ,
      cexp (inner ℝ (lift p.1 p.2) t * I) =
        cexp (inner ℝ p.1 (spatial t) * I) * cexp ((p.2 * t (Fin.last d) : ℝ) * I) := by
    intro p
    rw [← Complex.exp_add, inner_lift]
    congr 1; push_cast; ring
  simp_rw [h1]
  rw [integral_prod_mul (fun x : Space d => cexp (inner ℝ x (spatial t) * I))
    (fun a : ℝ => cexp ((a * t (Fin.last d) : ℝ) * I))]
  have e1 := charFun_gaussian_smul (n := d) 1 (spatial t)
  rw [one_smul] at e1
  have e2 := charFun_gaussianReal (μ := 0) (v := 1) (t (Fin.last d))
  rw [charFun_apply_real] at e2
  have e3 : ∫ a : ℝ, cexp (↑(a * t (Fin.last d)) * I) ∂gaussianReal 0 1 =
      cexp (-(t (Fin.last d) : ℂ) ^ 2 / 2) := by
    rw [show (fun a : ℝ => cexp (↑(a * t (Fin.last d)) * I)) = fun a : ℝ => cexp (↑(t (Fin.last d)) * ↑a * I) by
      funext a; push_cast; ring_nf] 
    rw [e2]; push_cast; ring_nf
  rw [e1, e3, show gaussian (d+1) = stdGaussian (Space (d+1)) from rfl, charFun_stdGaussian]
  have hn := norm_sq_split t
  have hnc : ((‖t‖ : ℝ) : ℂ) ^ 2 = ((‖spatial t‖ : ℝ) : ℂ) ^ 2 + ((t (Fin.last d) : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast hn
  rw [← Complex.exp_add]
  congr 1
  rw [hnc]
  push_cast
  ring

end GeoRobustLearn.Dev.Gauss
end

section
open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Gauss

open GeoLipLearn.Agnostic GeoRobustLearn

theorem rho_sq_add_sigma_sq {s : ℝ} (hs : 0 < s) : rho s ^ 2 + sigma s ^ 2 = 1 := by
  have e : rho s ^ 2 = Real.exp (-2 * s) := by
    unfold rho; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : sigma s ^ 2 = 1 - Real.exp (-2 * s) := by
    unfold sigma
    apply Real.sq_sqrt
    have : Real.exp (-2 * s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  rw [e, e2]; ring

theorem pdf_ratio {s : ℝ} (hs : 0 < s) (a t : ℝ) :
    gaussianPDF (rho s * a) (NNReal.mk (sigma s ^ 2) (sq_nonneg _)) t ≤
      ENNReal.ofReal (Real.exp (a ^ 2 / 2) / sigma s) * gaussianPDF 0 1 t := by
  have hσ : 0 < sigma s := Dev.Harnack.sigma_pos hs
  have hρσ := rho_sq_add_sigma_sq hs
  unfold gaussianPDF gaussianPDFReal
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [NNReal.coe_mk, NNReal.coe_one, mul_one]
  have h2 : Real.sqrt (2 * Real.pi * sigma s ^ 2) = sigma s * Real.sqrt (2 * Real.pi) := by
    rw [show 2 * Real.pi * sigma s ^ 2 = sigma s ^ 2 * (2 * Real.pi) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hσ.le]
  rw [h2]
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have key : Real.exp (-(t - rho s * a) ^ 2 / (2 * sigma s ^ 2)) ≤
      Real.exp (a ^ 2 / 2) * Real.exp (-(t - 0) ^ 2 / (2 * 1)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    · nlinarith [sq_nonneg (rho s * t - a), sq_nonneg (sigma s), mul_nonneg (sq_nonneg (sigma s)) (sq_nonneg (rho s * t - a))]
  calc ((sigma s * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t - rho s * a) ^ 2 / (2 * sigma s ^ 2)))
      ≤ (sigma s * Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (a ^ 2 / 2) * Real.exp (-(t - 0) ^ 2 / (2 * 1))) := by
        gcongr
    _ = _ := by field_simp

theorem lintegral_shift_scale_le {s : ℝ} (hs : 0 < s) (a : ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ b, g (rho s * a + sigma s * b) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (Real.exp (a ^ 2 / 2) / sigma s) * ∫⁻ c, g c ∂gaussianReal 0 1 := by
  have hσ : 0 < sigma s := Dev.Harnack.sigma_pos hs
  have hmap : (gaussianReal 0 1).map (fun b => rho s * a + sigma s * b) =
      gaussianReal (rho s * a) (NNReal.mk (sigma s ^ 2) (sq_nonneg _)) := by
    have e : (fun b : ℝ => rho s * a + sigma s * b) = (fun x => x + rho s * a) ∘ (fun b => sigma s * b) := by
      funext b; simp [add_comm]
    rw [e, ← Measure.map_map (measurable_add_const _) (measurable_const_mul _),
      gaussianReal_map_const_mul, gaussianReal_map_add_const]
    simp
  have hne : (NNReal.mk (sigma s ^ 2) (sq_nonneg _)) ≠ 0 := by
    intro h
    have : sigma s ^ 2 = 0 := by simpa using congrArg NNReal.toReal h
    exact hσ.ne' (pow_eq_zero_iff (two_ne_zero) |>.1 this)
  have hf : Measurable (fun b : ℝ => rho s * a + sigma s * b) := by fun_prop
  rw [← lintegral_map hg hf, hmap,
    gaussianReal_of_var_ne_zero _ hne, gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hg,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hg,
    ← lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul hg)]
  refine lintegral_mono fun t => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc]
  exact mul_le_mul_left (pdf_ratio hs a t) _

end GeoRobustLearn.Dev.Gauss
end

section
open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace GeoRobustLearn.Dev.Gauss

open GeoLipLearn.Agnostic GeoRobustLearn

theorem measurable_lift (d : ℕ) : Measurable (fun p : Space d × ℝ => lift p.1 p.2) := by
  unfold lift
  have : Measurable (fun p : Space d × ℝ => (Fin.snoc (fun i : Fin d => p.1 i) p.2 : Fin (d+1) → ℝ)) := by
    refine measurable_pi_lambda _ fun j => ?_
    induction j using Fin.lastCases with
    | last => simpa [Fin.snoc] using measurable_snd
    | cast i =>
      have h : Measurable (fun x : Space d => x.ofLp i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i : Space d →L[ℝ] ℝ).continuous.measurable
      have h2 := h.comp (measurable_fst : Measurable (fun p : Space d × ℝ => p.1))
      have e : (fun p : Space d × ℝ => (Fin.snoc (fun i : Fin d => p.1 i) p.2 : Fin (d+1) → ℝ) i.castSucc)
          = ((fun x : Space d => x.ofLp i) ∘ Prod.fst) := by
        funext p; simp [Fin.snoc]
      rw [e]; exact h2
  exact (MeasurableEquiv.toLp 2 (Fin (d+1) → ℝ)).measurable.comp this

theorem probe_lift {d : ℕ} (s : ℝ) (x z : Space d) (a b : ℝ) :
    probe s (lift x a) (lift z b) = lift (probe s x z) (rho s * a + sigma s * b) := by
  unfold probe
  rw [Dev.Calc.lift_add, Dev.Calc.lift_smul, Dev.Calc.lift_smul]

theorem measurable_probe {n : ℕ} (s : ℝ) : Measurable (fun p : Space n × Space n => probe s p.1 p.2) := by
  unfold probe; fun_prop

/-- Averaging over the starting point `x` of the noise operator applied at `(x, a)`. -/
theorem lintegral_ouE_le {d : ℕ} {s : ℝ} (hs : 0 < s) (a : ℝ) (h : Space (d+1) → ℝ≥0∞)
    (hh : Measurable h) :
    ∫⁻ x, ∫⁻ w, h (probe s (lift x a) w) ∂gaussian (d+1) ∂gaussian d ≤
      ENNReal.ofReal (Real.exp (a ^ 2 / 2) / sigma s) * ∫⁻ w, h w ∂gaussian (d+1) := by
  set κ := ENNReal.ofReal (Real.exp (a ^ 2 / 2) / sigma s) with hκ
  set H : Space d → ℝ → ℝ≥0∞ := fun y c => h (lift y c) with hH
  have hHm : Measurable (fun p : Space d × ℝ => H p.1 p.2) := hh.comp (measurable_lift d)
  set K : Space d → ℝ≥0∞ := fun y => ∫⁻ c, H y c ∂gaussianReal 0 1 with hK
  have hKm : Measurable K := hHm.lintegral_prod_right'
  have step1 : ∀ x : Space d, ∫⁻ w, h (probe s (lift x a) w) ∂gaussian (d+1) =
      ∫⁻ z, ∫⁻ b, H (probe s x z) (rho s * a + sigma s * b) ∂gaussianReal 0 1 ∂gaussian d := by
    intro x
    have hfm : Measurable (fun w : Space (d+1) => h (probe s (lift x a) w)) := by
      refine hh.comp ?_
      unfold probe
      fun_prop
    rw [← gaussian_succ d, lintegral_map hfm (measurable_lift d)]
    have hm2 : Measurable (fun p : Space d × ℝ => h (probe s (lift x a) (lift p.1 p.2))) :=
      hfm.comp (measurable_lift d)
    rw [lintegral_prod _ hm2.aemeasurable]
    simp_rw [probe_lift]
    rfl
  simp_rw [step1]
  calc ∫⁻ x, ∫⁻ z, ∫⁻ b, H (probe s x z) (rho s * a + sigma s * b) ∂gaussianReal 0 1 ∂gaussian d ∂gaussian d
      ≤ ∫⁻ x, ∫⁻ z, κ * K (probe s x z) ∂gaussian d ∂gaussian d := by
        refine lintegral_mono fun x => lintegral_mono fun z => ?_
        exact lintegral_shift_scale_le hs a (H (probe s x z)) (hHm.comp (measurable_const.prodMk measurable_id))
    _ = κ * ∫⁻ p, K (probe s p.1 p.2) ∂(gaussian d).prod (gaussian d) := by
        have hc : κ ≠ ⊤ := by simp [hκ]
        rw [← lintegral_const_mul' _ _ hc]
        exact (lintegral_prod (μ := gaussian d) (ν := gaussian d)
          (fun p : Space d × Space d => κ * K (probe s p.1 p.2))
          (((hKm.comp (measurable_probe s)).const_mul κ).aemeasurable)).symm
    _ = κ * ∫⁻ y, K y ∂gaussian d := by
        congr 1
        conv_rhs => rw [← ou_invariant d s hs]
        exact (lintegral_map hKm (measurable_probe s)).symm
    _ = κ * ∫⁻ w, h w ∂gaussian (d+1) := by
        congr 1
        rw [← gaussian_succ d, lintegral_map hh (measurable_lift d), lintegral_prod _ hHm.aemeasurable]

end GeoRobustLearn.Dev.Gauss
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GeoRobustLearn

open GeoLipLearn.Agnostic

theorem chk_theorem_5_3 (d : ℕ) (hd : 1 ≤ d) (Q : GeoLipLearn.Agnostic.Poly (d+1))
    (s : ℝ) (hs : 0 < s)
    (r α : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hdef : ∫⁻ w, ENNReal.ofReal (certDefect (evalPoly Q) w ^ 2) ∂gaussian (d+1) ≤
      ENNReal.ofReal (α * sigma s ^ 2 * Real.exp (-2 * r ^ 2 / sigma s ^ 2))) :
    (∫⁻ x, ouLin s (fun w => certDefect (evalPoly Q) w ^ 2) (lift x 0) ∂gaussian d ≤
      ENNReal.ofReal (α * Real.exp (-2 * r ^ 2 / sigma s ^ 2))) ∧
    (∀ x : Space d,
      ouLin s (fun w => certDefect (evalPoly Q) w ^ 2) (lift x 0) ≤
        ENNReal.ofReal (Real.exp (-2 * r ^ 2 / sigma s ^ 2)) →
      ∀ z : Space d, ‖z - x‖ ≤ r →
        ou s (evalPoly Q) (lift x (-r)) - r ≤ ou s (evalPoly Q) (lift z 0) ∧
        ou s (evalPoly Q) (lift z 0) ≤ ou s (evalPoly Q) (lift x r) + r) ∧
    (∀ K : ℝ, 0 ≤ K →
      ∫ x, (ou s (evalPoly Q) (lift x r) - ou s (evalPoly Q) (lift x (-r))) ∂gaussian d ≤ K * r →
      ∫⁻ x, ENNReal.ofReal (max 0
          (ou s (evalPoly Q) (lift x r) - ou s (evalPoly Q) (lift x (-r)))) ∂gaussian d ≤
        ENNReal.ofReal ((K + 4) * r)) := by
  have hσ : 0 < sigma s := Dev.Harnack.sigma_pos hs
  have hσ1 : sigma s ≤ 1 := by
    have h := Dev.Gauss.rho_sq_add_sigma_sq hs
    have := Dev.Harnack.rho_pos s
    nlinarith
  have hE : Real.exp (-2 * r ^ 2 / sigma s ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ r ^ 2 / sigma s ^ 2 := by positivity
    have e : -2 * r ^ 2 / sigma s ^ 2 = -2 * (r ^ 2 / sigma s ^ 2) := by ring
    rw [e]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have hm : Measurable (fun w => ENNReal.ofReal (certDefect (evalPoly Q) w ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((Dev.P55.measurable_certDefect _).pow_const 2)
    have h := Dev.Gauss.lintegral_ouE_le (d := d) hs 0
      (fun w => ENNReal.ofReal (certDefect (evalPoly Q) w ^ 2)) hm
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero] at h
    calc ∫⁻ x, ouLin s (fun w => certDefect (evalPoly Q) w ^ 2) (lift x 0) ∂gaussian d
        ≤ ENNReal.ofReal (1 / sigma s) * ∫⁻ w, ENNReal.ofReal (certDefect (evalPoly Q) w ^ 2) ∂gaussian (d+1) := h
      _ ≤ ENNReal.ofReal (1 / sigma s) * ENNReal.ofReal (α * sigma s ^ 2 * Real.exp (-2 * r ^ 2 / sigma s ^ 2)) := by
          gcongr
      _ = ENNReal.ofReal (1 / sigma s * (α * sigma s ^ 2 * Real.exp (-2 * r ^ 2 / sigma s ^ 2))) := by
          exact (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have : 1 / sigma s * (α * sigma s ^ 2 * Real.exp (-2 * r ^ 2 / sigma s ^ 2)) =
              (α * Real.exp (-2 * r ^ 2 / sigma s ^ 2)) * sigma s := by field_simp
          rw [this]
          have : 0 ≤ α * Real.exp (-2 * r ^ 2 / sigma s ^ 2) := by positivity
          nlinarith
  · intro x hx z hz
    exact (GeoRobustLearn.proposition_5_5 d hd Q s hs x r hr0 hx).2 z hz
  · intro K hK hW
    have h57 := GeoRobustLearn.proposition_5_7 d hd Q s hs r hr0 hr1
    have h2 := h57.2 K hK hW
    refine h2.trans ?_
    have hD : (∫⁻ w, ENNReal.ofReal (certDefect (evalPoly Q) w ^ 2) ∂gaussian (d+1)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (sigma s) := by
      calc _ ≤ (ENNReal.ofReal (α * sigma s ^ 2 * Real.exp (-2 * r ^ 2 / sigma s ^ 2))) ^ (1 / 2 : ℝ) := by
            gcongr
        _ = ENNReal.ofReal ((α * sigma s ^ 2 * Real.exp (-2 * r ^ 2 / sigma s ^ 2)) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            rw [← Real.sqrt_eq_rpow]
            apply Real.sqrt_le_iff.2
            refine ⟨hσ.le, ?_⟩
            have : 0 ≤ sigma s ^ 2 := sq_nonneg _
            have h3 : α * Real.exp (-2 * r ^ 2 / sigma s ^ 2) ≤ 1 := by
              have := Real.exp_pos (-2 * r ^ 2 / sigma s ^ 2)
              nlinarith
            nlinarith
    calc ENNReal.ofReal (K * r) + ENNReal.ofReal (4 * r / sigma s) *
          (∫⁻ w, ENNReal.ofReal (certDefect (evalPoly Q) w ^ 2) ∂gaussian (d+1)) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (K * r) + ENNReal.ofReal (4 * r / sigma s) * ENNReal.ofReal (sigma s) := by
          gcongr
      _ = ENNReal.ofReal (K * r) + ENNReal.ofReal (4 * r) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
      _ = ENNReal.ofReal ((K + 4) * r) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

end GeoRobustLearn
end

theorem solution : type_of% @GeoRobustLearn.chk_theorem_5_3 := @GeoRobustLearn.chk_theorem_5_3
