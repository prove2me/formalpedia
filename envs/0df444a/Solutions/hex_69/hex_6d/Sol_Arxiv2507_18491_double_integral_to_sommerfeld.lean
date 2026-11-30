-- Prove2me | solution 1 for Arxiv2507_18491.double_integral_to_sommerfeld
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-30T03:19:51.431276+00:00
-- url     : https://prove2.me/submissions/923448b9-0b98-4b20-96f2-28a8eafd2542

import Mathlib
import Definitions.hex_6c.hex_7d.Def_Arxiv2507_18491_Basic

open MeasureTheory Filter Topology

namespace Sol_FMM_sommerfeld
open Arxiv2507_18491

/-- The integrand of the Bessel representation. -/
noncomputable def kb (M : ℤ) (X : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (X : ℂ) * (Real.cos t : ℂ) + Complex.I * (M : ℂ) * (t : ℂ))

lemma kb_periodic (M : ℤ) (X : ℝ) : Function.Periodic (kb M X) (2 * Real.pi) := by
  intro t
  unfold kb
  rw [Real.cos_add_two_pi]
  rw [show Complex.I * (X : ℂ) * (Real.cos t : ℂ) + Complex.I * (M : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ)
      = (Complex.I * (X : ℂ) * (Real.cos t : ℂ) + Complex.I * (M : ℂ) * (t : ℂ))
        + (M : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma angular (M : ℤ) (X φ : ℝ) :
    ∫ y in Set.Ioo (-Real.pi) Real.pi,
        Complex.exp (Complex.I * (X : ℂ) * (Real.cos (y - φ) : ℂ) + Complex.I * (M : ℂ) * (y : ℂ)) =
      2 * Real.pi * (Complex.I * Complex.exp (φ * Complex.I)) ^ M * besselJ M X := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have h1 : ∀ y : ℝ, Complex.exp (Complex.I * (X : ℂ) * (Real.cos (y - φ) : ℂ)
      + Complex.I * (M : ℂ) * (y : ℂ)) = Complex.exp (Complex.I * M * φ) * kb M X (y - φ) := by
    intro y
    unfold kb
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right,
    show Real.pi - φ = (-Real.pi - φ) + 2 * Real.pi by ring,
    (kb_periodic M X).intervalIntegral_add_eq (-Real.pi - φ) 0, zero_add]
  have hB : ∫ t in (0 : ℝ)..(2 * Real.pi), kb M X t =
      2 * Real.pi * Complex.I ^ M * besselJ M X := by
    unfold besselJ
    have hI : (2 * (Real.pi : ℂ) * Complex.I ^ M) ≠ 0 := by
      have h1 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h2 : Complex.I ^ M ≠ 0 := zpow_ne_zero _ Complex.I_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero h1) h2
    rw [← mul_assoc, mul_inv_cancel₀ hI, one_mul]
    rfl
  rw [hB, mul_zpow, ← Complex.exp_int_mul]
  ring_nf

lemma krho_polar (x y : ℝ) (hx : 0 < x) : krhoOf (x * Real.cos y) (x * Real.sin y) = x := by
  unfold krhoOf
  rw [show (x * Real.cos y) ^ 2 + (x * Real.sin y) ^ 2 = x ^ 2 by
    linear_combination x ^ 2 * Real.sin_sq_add_cos_sq y]
  exact Real.sqrt_sq hx.le

lemma eia_polar (x y : ℝ) (hx : 0 < x) :
    eia (x * Real.cos y) (x * Real.sin y) = Complex.exp (y * Complex.I) := by
  unfold eia
  rw [krho_polar x y hx, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  field_simp
  push_cast
  ring

lemma polar_pt (P : ℕ → ℤ → ℂ → ℂ) (sigma : ℝ → ℂ) (s k k' : ℝ) (n nu : ℕ) (m mu kappa : ℤ)
    (r r' : ℝ × ℝ × ℝ) (rho phi : ℝ)
    (hx : r.1 - r'.1 = rho * Real.cos phi) (hy : r.2.1 - r'.2.1 = rho * Real.sin phi)
    (x y : ℝ) (hx0 : 0 < x) :
    intIIntegrand P sigma s k k' n m kappa nu mu r r' (polarCoord.symm (x, y)) =
      (calZ s k k' x r.2.2 r'.2.2 * P n m (vkz k x / k) * P nu mu (vkz k' x / k') * sigma x) *
        Complex.exp (Complex.I * ((x * rho : ℝ) : ℂ) * (Real.cos (y - phi) : ℂ)
          + Complex.I * ((m - mu + kappa : ℤ) : ℂ) * (y : ℂ)) := by
  rw [polarCoord_symm_apply]
  unfold intIIntegrand calE
  simp only []
  rw [krho_polar x y hx0, eia_polar x y hx0, ← Complex.exp_int_mul]
  have hx' : (r.1 : ℂ) - r'.1 = ((rho * Real.cos phi : ℝ) : ℂ) := by rw [← hx]; push_cast; ring
  have hy' : (r.2.1 : ℂ) - r'.2.1 = ((rho * Real.sin phi : ℝ) : ℂ) := by rw [← hy]; push_cast; ring
  rw [hx', hy']
  have e : Complex.exp (Complex.I * (((x * Real.cos y : ℝ) : ℂ) * ((rho * Real.cos phi : ℝ) : ℂ)
        + ((x * Real.sin y : ℝ) : ℂ) * ((rho * Real.sin phi : ℝ) : ℂ))) *
      Complex.exp (((m - mu + kappa : ℤ) : ℂ) * ((y : ℂ) * Complex.I)) =
      Complex.exp (Complex.I * ((x * rho : ℝ) : ℂ) * (Real.cos (y - phi) : ℂ)
          + Complex.I * ((m - mu + kappa : ℤ) : ℂ) * (y : ℂ)) := by
    rw [← Complex.exp_add, Real.cos_sub]
    congr 1
    push_cast
    ring
  rw [← e]
  ring

lemma integrableOn_polar (F : ℝ × ℝ → ℂ) (hF : Integrable F) :
    IntegrableOn (fun q : ℝ × ℝ => q.1 • F (polarCoord.symm q)) polarCoord.target := by
  have hs : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    polarCoord.symm.injOn F).1 (by
      rw [polarCoord.symm_image_target_eq_source]; exact hF.integrableOn)
  refine h.congr_fun (fun q hq => ?_) hs
  simp only [det_fderivPolarCoordSymm, abs_of_pos (show 0 < q.1 from hq.1)]

end Sol_FMM_sommerfeld

open Arxiv2507_18491 Sol_FMM_sommerfeld in
theorem solution (P : ℕ → ℤ → ℂ → ℂ) (sigma : ℝ → ℂ) (s : ℝ)
    (hs : s = 1 ∨ s = -1) (k k' : ℝ) (hk : 0 < k) (hk' : 0 < k') (n nu : ℕ) (m mu : ℤ)
    (hm : |m| ≤ n) (hmu : |mu| ≤ nu) (kappa : ℤ) (hkappa : kappa = 0 ∨ kappa = 1 ∨ kappa = 2)
    (r r' : ℝ × ℝ × ℝ) (rho phi : ℝ) (hrho : 0 ≤ rho)
    (hx : r.1 - r'.1 = rho * Real.cos phi) (hy : r.2.1 - r'.2.1 = rho * Real.sin phi)
    (hint : Integrable (intIIntegrand P sigma s k k' n m kappa nu mu r r')) :
    intI P sigma s k k' n m kappa nu mu r r' =
      (Complex.I * Complex.exp (phi * Complex.I)) ^ (m - mu + kappa) * cCoef s n m nu mu *
        intIhat P sigma s k k' n m kappa nu mu rho r.2.2 r'.2.2 := by
  unfold intI intIhat
  set F := intIIntegrand P sigma s k k' n m kappa nu mu r r'
  set M : ℤ := m - mu + kappa
  have hG := integrableOn_polar F hint
  rw [polarCoord_target] at hG
  have hA : ∫ p, F p = ∫ x in Set.Ioi 0, ∫ y in Set.Ioo (-Real.pi) Real.pi,
      (x, y).1 • F (polarCoord.symm (x, y)) := by
    rw [← integral_comp_polarCoord_symm F, polarCoord_target]
    exact setIntegral_prod _ hG
  have hB : ∀ x ∈ Set.Ioi (0 : ℝ),
      ∫ y in Set.Ioo (-Real.pi) Real.pi, (x, y).1 • F (polarCoord.symm (x, y)) =
        (2 * Real.pi * (Complex.I * Complex.exp (phi * Complex.I)) ^ M) *
          ((x : ℂ) * besselJ M (x * rho) * calZ s k k' x r.2.2 r'.2.2 *
            P n m (vkz k x / k) * P nu mu (vkz k' x / k') * sigma x) := by
    intro x hx0
    have hx0' : 0 < x := hx0
    simp only []
    have : ∀ y : ℝ, x • F (polarCoord.symm (x, y)) =
        ((x : ℂ) * (calZ s k k' x r.2.2 r'.2.2 * P n m (vkz k x / k) * P nu mu (vkz k' x / k') *
          sigma x)) *
        Complex.exp (Complex.I * ((x * rho : ℝ) : ℂ) * (Real.cos (y - phi) : ℂ)
          + Complex.I * (M : ℂ) * (y : ℂ)) := by
      intro y
      rw [Complex.real_smul, show F (polarCoord.symm (x, y)) = _ from
        polar_pt P sigma s k k' n nu m mu kappa r r' rho phi hx hy x y hx0']
      ring
    simp_rw [this]
    rw [integral_const_mul, angular]
    ring
  rw [hA, setIntegral_congr_fun measurableSet_Ioi hB, integral_const_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  simp only [mul_comm rho]
