-- Prove2me | solution 1 for FractionalTorusHeatTrace.epstein_zeta_entire_regime
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-03T11:46:02.127605+00:00
-- url     : https://prove2.me/submissions/1dae29cf-7a61-4618-912e-6550b3787831

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence
import Theorems.hex_6b.hex_58.Thm_FractionalTorusHeatTrace_epsteinZeta_summable_and_bound
import Theorems.hex_92.hex_cc.Thm_FractionalTorusHeatTrace_stableSubordinator_fourier_density_and_ray_rotation
import Theorems.hex_1a.hex_a8.Thm_FractionalTorusHeatTrace_exists_unique_stableSubordinatorMeasure
import Theorems.hex_de.hex_b3.Thm_FractionalTorusHeatTrace_fractionalHeatTrace_subordination
import Theorems.hex_bd.hex_bd.Thm_FractionalTorusHeatTrace_scale_split_dual_trace_identity
import Theorems.hex_45.hex_60.Thm_FractionalTorusHeatTrace_classicalThetaTrace_poisson_identity
import Theorems.hex_f5.hex_1c.Thm_FractionalTorusHeatTrace_shortestNonzeroLength_pos_and_le
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace FractionalTorusHeatTrace

/-- Any full-rank `ℤ`-lattice in `ℝ^d` is countable. -/
private lemma countable_of_isZLattice_7D {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L] : Countable L := by
  haveI : Module.Free ℤ L := ZLattice.module_free ℝ L
  haveI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  exact (Module.Free.chooseBasis ℤ L).equivFun.toEquiv.countable_iff.mpr inferInstance

/-- Integrability of `x ↦ exp (-x) * x^(s - 1)` on `(0, ∞)` for `s > 0`. -/
private lemma integrableOn_gamma_integrand_7D (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) volume :=
    ((Real.continuous_exp.measurable.comp measurable_neg).mul
      (measurable_id.pow_const (s - 1))).aestronglyMeasurable
  have hint_Ioc : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioc 0 1) volume := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (s - 1)) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _))]
    have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.rpow_nonneg hx0.le (s - 1)]
  have hint_Ioi : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 1) volume := by
    obtain ⟨N, hN⟩ := exists_nat_ge (s + 1)
    have hdom : IntegrableOn (fun x : ℝ => (N.factorial : ℝ) * x ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul (N.factorial : ℝ)
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have hx1 : 1 ≤ x := le_of_lt hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _))]
    have hexp_ge : x ^ N / (N.factorial : ℝ) ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg hx0.le (N + 1)
      have hterm := Finset.single_le_sum
        (f := fun i => x ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg hx0.le i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self N))
      exact hterm.trans hsum
    have hexp_le : Real.exp (-x) ≤ (N.factorial : ℝ) / x ^ N := by
      rw [Real.exp_neg]
      have hpos : 0 < x ^ N / (N.factorial : ℝ) :=
        div_pos (pow_pos hx0 N) (Nat.cast_pos.mpr (Nat.factorial_pos N))
      simpa [inv_div] using inv_anti₀ hpos hexp_ge
    calc
      Real.exp (-x) * x ^ (s - 1)
          ≤ ((N.factorial : ℝ) / x ^ N) * x ^ (s - 1) :=
            mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hx0.le _)
      _ = (N.factorial : ℝ) * (x ^ (s - 1) / x ^ (N : ℝ)) := by
            rw [Real.rpow_natCast]; ring
      _ = (N.factorial : ℝ) * x ^ (s - 1 - (N : ℝ)) := by
            rw [← Real.rpow_sub hx0]
      _ ≤ (N.factorial : ℝ) * x ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
              (Nat.cast_nonneg _)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one]
  exact hint_Ioc.union hint_Ioi

private lemma lintegral_gamma_integrand_7D (s : ℝ) (hs : 0 < s) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x) * x ^ (s - 1)) =
      ENNReal.ofReal (Real.Gamma s) := by
  rw [Real.Gamma_eq_integral hs]
  exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_gamma_integrand_7D s hs)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _))).symm

/-- Scaled Gamma integral: `∫ x in (0, ∞), exp (-c * x) * x^(s - 1) = Γ(s) * c^(-s)`. -/
private lemma integral_exp_neg_mul_rpow_7D (s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => Real.exp (-c * x) * x ^ (s - 1)) (Set.Ioi 0) volume ∧
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x) * x ^ (s - 1) = Real.Gamma s * c ^ (-s) := by
  have himg : (fun x : ℝ => c * x) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact mul_pos hc hx
    · intro hy; exact ⟨y / c, div_pos hy hc, mul_div_cancel₀ y hc.ne'⟩
  have hf' : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => c * u) c (Set.Ioi 0) x :=
    fun x _ => (((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ => c * x) (Set.Ioi (0 : ℝ)) :=
    fun _ _ _ _ h => mul_left_cancel₀ hc.ne' h
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj
    (fun y : ℝ => ENNReal.ofReal (Real.exp (-y) * y ^ (s - 1)))
  rw [himg, lintegral_gamma_integrand_7D s hs] at hjac
  have hstep :
      ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal |c| * ENNReal.ofReal (Real.exp (-(c * x)) * (c * x) ^ (s - 1)) =
      ENNReal.ofReal (c ^ s) *
        ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-c * x) * x ^ (s - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have hx0 : 0 < x := hx
    dsimp only
    rw [abs_of_pos hc, ← ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le s),
      Real.mul_rpow hc.le hx0.le, neg_mul]
    congr 1
    have hcp : c * c ^ (s - 1) = c ^ s := by
      conv_lhs => lhs; rw [← Real.rpow_one c]
      rw [← Real.rpow_add hc, show (1 : ℝ) + (s - 1) = s by ring]
    calc
      c * (Real.exp (-(c * x)) * (c ^ (s - 1) * x ^ (s - 1)))
          = (c * c ^ (s - 1)) * (Real.exp (-(c * x)) * x ^ (s - 1)) := by ring
      _ = c ^ s * (Real.exp (-(c * x)) * x ^ (s - 1)) := by rw [hcp]
  rw [hstep] at hjac
  have hlint :
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-c * x) * x ^ (s - 1)) =
      ENNReal.ofReal (Real.Gamma s * c ^ (-s)) := by
    have hmul := congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (c ^ (-s)) * z) hjac.symm
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),
      ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), mul_comm (c ^ (-s))] at hmul
    exact hmul
  have hnonneg : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ Real.exp (-c * x) * x ^ (s - 1) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-c * x) * x ^ (s - 1)) (Set.Ioi 0) volume := by
    refine ⟨((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
      (measurable_id.pow_const (s - 1))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg, hlint]
    exact ENNReal.ofReal_lt_top
  have hval : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x) * x ^ (s - 1) = Real.Gamma s * c ^ (-s) := by
    have h := ofReal_integral_eq_lintegral_ofReal hint hnonneg
    rw [hlint] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg)
      (mul_nonneg (Real.Gamma_pos_of_pos hs).le (Real.rpow_nonneg hc.le _))).mp h
  exact ⟨hint, hval⟩

/-- Euler reflection identity for all `x > 0` (including positive integers where both sides are `0`):
`Γ(1 + x) * sin(π x) / π = -(Γ(-x))⁻¹`. -/
private lemma gamma_reflection_neg_inv (x : ℝ) (hx : 0 < x) :
    Real.Gamma (1 + x) * Real.sin (Real.pi * x) / Real.pi = -(Real.Gamma (-x))⁻¹ := by
  by_cases hsin : Real.sin (Real.pi * x) = 0
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hxk : x = (k : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hk_pos : 0 < k := by
      have : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    have hk_nat : x = (k.toNat : ℝ) := by
      rw [hxk]; exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm
    rw [hsin, mul_zero, zero_div, hk_nat, Real.Gamma_neg_nat_eq_zero, inv_zero, neg_zero]
  · have href := Real.Gamma_mul_Gamma_one_sub (-x)
    rw [show (1 : ℝ) - (-x) = 1 + x by ring, mul_neg, Real.sin_neg] at href
    have hΓne : Real.Gamma (-x) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at href
      have hne : Real.pi / -Real.sin (Real.pi * x) ≠ 0 :=
        div_ne_zero Real.pi_ne_zero (neg_ne_zero.mpr hsin)
      exact hne href.symm
    have hΓ1 : Real.Gamma (1 + x) = -(Real.pi / (Real.sin (Real.pi * x) * Real.Gamma (-x))) := by
      field_simp [hsin, hΓne] at href ⊢
      linarith
    rw [hΓ1]
    field_simp [Real.pi_ne_zero, hsin, hΓne]

/-- Elementary factorial lower bound: `q^k * q! ≤ (q + k)!` for all `q, k : ℕ`. -/
private lemma pow_mul_factorial_le_factorial_add (q : ℕ) :
    ∀ k : ℕ, q ^ k * q.factorial ≤ (q + k).factorial
  | 0 => by simp
  | k + 1 => by
    have ih := pow_mul_factorial_le_factorial_add q k
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

/-- Elementary Gamma upper bound without Stirling: for `0 < a ≤ s`,
`Γ(s) ≤ (2 / a) * (Nat.floor s + 1)!`. -/
private lemma gamma_le_two_div_mul_factorial_floor_succ (a s : ℝ) (ha : 0 < a) (has : a ≤ s) :
    Real.Gamma s ≤ (2 / a) * (((Nat.floor s + 1).factorial : ℕ) : ℝ) := by
  have hs : 0 < s := lt_of_lt_of_le ha has
  let n : ℕ := Nat.floor s + 1
  have hsn : s ≤ (n : ℝ) := by
    dsimp [n]; exact_mod_cast (Nat.lt_floor_add_one s).le
  have hΓ_add : Real.Gamma (s + 1) ≤ (1 : ℝ) + (n.factorial : ℝ) := by
    have h1 : Real.Gamma (1 : ℝ) = 1 := Real.Gamma_one
    have h2 : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
    have hIs := integrableOn_gamma_integrand_7D (s + 1) (by linarith)
    have hI1 := integrableOn_gamma_integrand_7D 1 one_pos
    have hIn := integrableOn_gamma_integrand_7D ((n : ℝ) + 1) (by positivity)
    have hmono : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (s + 1 - 1) ≤
        ∫ u in Set.Ioi (0 : ℝ),
          ((Real.exp (-u) * u ^ ((1 : ℝ) - 1)) +
            (Real.exp (-u) * u ^ (((n : ℝ) + 1) - 1))) := by
      refine integral_mono_ae hIs ?_
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      · exact hI1.add hIn
      · have hu0 : 0 < u := hu
        have h1s : s + 1 - 1 = s := by ring
        have h1n : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
        dsimp only
        rw [h1s, h1n, sub_self, show u ^ (0 : ℝ) = 1 from Real.rpow_zero u, mul_one]
        by_cases hu1 : u ≤ 1
        · have hle : u ^ s ≤ 1 := Real.rpow_le_one hu0.le hu1 hs.le
          have hpos1 : 0 ≤ Real.exp (-u) * u ^ (n : ℝ) :=
            mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu0.le _)
          nlinarith [Real.exp_pos (-u)]
        · push_neg at hu1
          have hle : u ^ s ≤ u ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1.le hsn
          nlinarith [Real.exp_pos (-u)]
    calc
      Real.Gamma (s + 1)
          = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (s + 1 - 1) :=
              Real.Gamma_eq_integral (by linarith)
      _ ≤ ∫ u in Set.Ioi (0 : ℝ),
            ((Real.exp (-u) * u ^ ((1 : ℝ) - 1)) +
              (Real.exp (-u) * u ^ (((n : ℝ) + 1) - 1))) := hmono
      _ = (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ ((1 : ℝ) - 1)) +
            (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (((n : ℝ) + 1) - 1)) :=
              integral_add hI1 hIn
      _ = Real.Gamma 1 + Real.Gamma ((n : ℝ) + 1) := by
            rw [Real.Gamma_eq_integral one_pos, Real.Gamma_eq_integral (by positivity)]
      _ = 1 + (n.factorial : ℝ) := by rw [h1, h2]
  have hfac1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hΓs_eq : Real.Gamma s = Real.Gamma (s + 1) / s := by
    rw [Real.Gamma_add_one hs.ne', mul_div_cancel_left₀ _ hs.ne']
  rw [hΓs_eq]
  calc
    Real.Gamma (s + 1) / s
        ≤ Real.Gamma (s + 1) / a :=
          div_le_div_of_nonneg_left (Real.Gamma_pos_of_pos (by linarith)).le ha has
    _ ≤ (2 * (n.factorial : ℝ)) / a :=
          div_le_div_of_nonneg_right (by linarith) ha.le
    _ = (2 / a) * (n.factorial : ℝ) := by ring

/-- Unified super-exponential summability of `Γ(a₁ + (m+1)b₁) * Γ(a₂ + (m+1)b₂) / (m+1)! * R^(m+1)`
whenever `b₁ > 0`, `b₂ ≥ 0`, and `b₁ + b₂ < 1`. -/
private lemma summable_two_gamma_div_factorial_mul_pow
    (a₁ a₂ b₁ b₂ R : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 ≤ b₂) (hb_sum : b₁ + b₂ < 1) (hR : 0 ≤ R) :
    Summable (fun m : ℕ =>
      Real.Gamma (a₁ + ((m + 1 : ℕ) : ℝ) * b₁) *
        Real.Gamma (a₂ + ((m + 1 : ℕ) : ℝ) * b₂) /
        (((m + 1).factorial : ℝ)) * R ^ (m + 1)) := by
  let δ : ℝ := (1 - (b₁ + b₂)) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hb_sum)
  -- Choose `B : ℕ` with `B ≥ 1` and `2 * R ≤ B^δ`
  obtain ⟨B, hB⟩ := exists_nat_ge (max (1 : ℝ) ((max (2 * R) 1) ^ (δ⁻¹)))
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := le_trans (le_max_left _ _) hB
  have hB_pow : 2 * R ≤ (B : ℝ) ^ δ := by
    have h1 : (max (2 * R) 1) ^ (δ⁻¹) ≤ (B : ℝ) := le_trans (le_max_right _ _) hB
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 hδ.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hδ.ne', Real.rpow_one] at h2
    exact le_trans (le_max_left _ _) h2
  -- Choose threshold `M₀` so that for `m ≥ M₀`, `q ≥ B` and `m + 1 - q ≥ δ * (m + 1)`
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (max ((B : ℝ) / b₁) ((a₁ + a₂ + 2) / δ))
  rw [← summable_nat_add_iff M₀]
  have hdom : Summable (fun m : ℕ => (4 / (a₁ * a₂)) * ((1 / 2 : ℝ) ^ (m + M₀ + 1))) := by
    have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hshift := (summable_nat_add_iff (M₀ + 1)).mpr hgeom
    refine (hshift.mul_left (4 / (a₁ * a₂))).congr fun m => ?_
    rfl
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hdom
  · exact mul_nonneg (div_nonneg (mul_nonneg
      (Real.Gamma_pos_of_pos (by positivity)).le (Real.Gamma_pos_of_pos (by positivity)).le)
      (Nat.cast_nonneg _)) (pow_nonneg hR _)
  · set k : ℕ := m + M₀ + 1
    have hk_ge : (M₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : M₀ ≤ k)
    let s₁ : ℝ := a₁ + (k : ℝ) * b₁
    let s₂ : ℝ := a₂ + (k : ℝ) * b₂
    let n₁ : ℕ := Nat.floor s₁ + 1
    let n₂ : ℕ := Nat.floor s₂ + 1
    let q : ℕ := n₁ + n₂
    have hΓ₁ : Real.Gamma s₁ ≤ (2 / a₁) * (n₁.factorial : ℝ) :=
      gamma_le_two_div_mul_factorial_floor_succ a₁ s₁ ha₁ (by dsimp [s₁]; nlinarith)
    have hΓ₂ : Real.Gamma s₂ ≤ (2 / a₂) * (n₂.factorial : ℝ) :=
      gamma_le_two_div_mul_factorial_floor_succ a₂ s₂ ha₂ (by dsimp [s₂]; nlinarith)
    have hmul_fac : n₁.factorial * n₂.factorial ≤ q.factorial :=
      Nat.le_of_dvd (Nat.factorial_pos q) (Nat.factorial_mul_factorial_dvd_factorial_add n₁ n₂)
    have hq_ge_B : B ≤ q := by
      have h1 : (B : ℝ) ≤ (k : ℝ) * b₁ := by
        have hM1 : (B : ℝ) / b₁ ≤ (k : ℝ) := le_trans (le_max_left _ _) (le_trans hM₀ hk_ge)
        exact (div_le_iff₀ hb₁).mp hM1
      have h2 : s₁ < (Nat.floor s₁ : ℝ) + 1 := Nat.lt_floor_add_one s₁
      have h3 : (B : ℝ) < (q : ℝ) := by
        dsimp [q, n₁]; push_cast; dsimp [s₁] at h2; linarith [Nat.cast_nonneg (α := ℝ) n₂]
      exact_mod_cast h3.le
    have hq_le_real : (q : ℝ) ≤ (a₁ + a₂ + 2) + (k : ℝ) * (b₁ + b₂) := by
      have h1 : (Nat.floor s₁ : ℝ) ≤ s₁ := Nat.floor_le (by dsimp [s₁]; positivity)
      have h2 : (Nat.floor s₂ : ℝ) ≤ s₂ := Nat.floor_le (by dsimp [s₂]; positivity)
      dsimp [q, n₁, n₂]; push_cast; dsimp [s₁, s₂] at h1 h2; linarith
    have hgap : δ * (k : ℝ) ≤ (k : ℝ) - (q : ℝ) := by
      have hM2 : (a₁ + a₂ + 2) / δ ≤ (k : ℝ) := le_trans (le_max_right _ _) (le_trans hM₀ hk_ge)
      have hlin : a₁ + a₂ + 2 ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp hM2
      dsimp [δ] at hlin ⊢
      linarith
    have hq_le_k : q ≤ k := by
      have : (q : ℝ) ≤ (k : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact_mod_cast this
    have hkq_real : δ * (k : ℝ) ≤ ((k - q : ℕ) : ℝ) := by
      have hnat : (k - q) + q = k := Nat.sub_add_cancel hq_le_k
      have hcast : ((k - q : ℕ) : ℝ) + (q : ℝ) = (k : ℝ) := by exact_mod_cast hnat
      linarith
    have hpow_le : (2 * R) ^ k ≤ (q : ℝ) ^ (k - q) := by
      have h1 : (2 * R) ^ k ≤ ((B : ℝ) ^ δ) ^ k := pow_le_pow_left₀ (by positivity) hB_pow k
      have h2 : ((B : ℝ) ^ δ) ^ k = (B : ℝ) ^ (δ * (k : ℝ)) := by
        rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by linarith)]
      have h3 : (B : ℝ) ^ (δ * (k : ℝ)) ≤ (B : ℝ) ^ ((k - q : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hB1 hkq_real
      have h4 : (B : ℝ) ^ ((k - q : ℕ) : ℝ) ≤ (q : ℝ) ^ (k - q) := by
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (by linarith) (by exact_mod_cast hq_ge_B) (k - q)
      linarith
    have hfac_div : (q.factorial : ℝ) / (k.factorial : ℝ) * R ^ k ≤ (1 / 2 : ℝ) ^ k := by
      have hnat_ineq : q ^ (k - q) * q.factorial ≤ k.factorial := by
        have h := pow_mul_factorial_le_factorial_add q (k - q)
        rwa [Nat.add_sub_of_le hq_le_k] at h
      have hreal_ineq : (q : ℝ) ^ (k - q) * (q.factorial : ℝ) ≤ (k.factorial : ℝ) := by
        exact_mod_cast hnat_ineq
      have h2k : (2 * R) ^ k * (q.factorial : ℝ) ≤ (k.factorial : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)) hreal_ineq
      have hkpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      rw [mul_pow] at h2k
      have hdiv : (2 : ℝ) ^ k * ((q.factorial : ℝ) / (k.factorial : ℝ) * R ^ k) ≤ 1 := by
        rw [show (2 : ℝ) ^ k * ((q.factorial : ℝ) / (k.factorial : ℝ) * R ^ k) =
            ((2 : ℝ) ^ k * R ^ k * (q.factorial : ℝ)) / (k.factorial : ℝ) by ring,
          div_le_one hkpos]
        exact h2k
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      calc
        (q.factorial : ℝ) / (k.factorial : ℝ) * R ^ k
            ≤ 1 / (2 : ℝ) ^ k := (le_div_iff₀' h2pos).mpr hdiv
        _ = (1 / 2 : ℝ) ^ k := by rw [div_pow, one_pow]
    have hprod_Γ : Real.Gamma s₁ * Real.Gamma s₂ ≤ (4 / (a₁ * a₂)) * (q.factorial : ℝ) := by
      have h1 := mul_le_mul hΓ₁ hΓ₂ (Real.Gamma_pos_of_pos (by dsimp [s₂]; positivity)).le (by positivity)
      have h2 : (n₁.factorial : ℝ) * (n₂.factorial : ℝ) ≤ (q.factorial : ℝ) := by
        exact_mod_cast hmul_fac
      calc
        Real.Gamma s₁ * Real.Gamma s₂
            ≤ (2 / a₁ * (n₁.factorial : ℝ)) * (2 / a₂ * (n₂.factorial : ℝ)) := h1
        _ = (4 / (a₁ * a₂)) * ((n₁.factorial : ℝ) * (n₂.factorial : ℝ)) := by ring
        _ ≤ (4 / (a₁ * a₂)) * (q.factorial : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hstep1 : Real.Gamma s₁ * Real.Gamma s₂ / (k.factorial : ℝ) * R ^ k ≤
        (4 / (a₁ * a₂)) * ((q.factorial : ℝ) / (k.factorial : ℝ) * R ^ k) := by
      have h1 := div_le_div_of_nonneg_right hprod_Γ (Nat.cast_nonneg (α := ℝ) k.factorial)
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hR k)
      calc
        Real.Gamma s₁ * Real.Gamma s₂ / (k.factorial : ℝ) * R ^ k
            ≤ (4 / (a₁ * a₂) * (q.factorial : ℝ)) / (k.factorial : ℝ) * R ^ k := h2
        _ = (4 / (a₁ * a₂)) * ((q.factorial : ℝ) / (k.factorial : ℝ) * R ^ k) := by ring
    have hstep2 := mul_le_mul_of_nonneg_left hfac_div (by positivity : 0 ≤ 4 / (a₁ * a₂))
    have hk_eq : m + M₀ + 1 = k := rfl
    simpa [k, s₁, s₂] using le_trans hstep1 hstep2

/-- Integrability of `r ↦ exp (-u * r + r^σ)` on `(0, ∞)` for `u > 0` and `0 < σ < 1`. -/
private lemma integrableOn_exp_neg_mul_add_rpow (u σ : ℝ) (hu : 0 < u) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    IntegrableOn (fun r : ℝ => Real.exp (-u * r + r ^ σ)) (Set.Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun r : ℝ => Real.exp (-u * r + r ^ σ)) volume :=
    (Real.continuous_exp.measurable.comp
      ((measurable_const.mul measurable_id).add (measurable_id.pow_const σ))).aestronglyMeasurable
  let R₀ : ℝ := max 1 ((2 / u) ^ ((1 - σ)⁻¹))
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge1
  have hint_Ioc : IntegrableOn (fun r : ℝ => Real.exp (-u * r + r ^ σ)) (Set.Ioc 0 R₀) volume := by
    have hdom : IntegrableOn (fun _ : ℝ => Real.exp (R₀ ^ σ)) (Set.Ioc 0 R₀) volume :=
      integrableOn_const (by simp)
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hrσ : r ^ σ ≤ R₀ ^ σ := Real.rpow_le_rpow hr.1.le hr.2 hσ0.le
    nlinarith [hr.1]
  have hint_Ioi : IntegrableOn (fun r : ℝ => Real.exp (-u * r + r ^ σ)) (Set.Ioi R₀) volume := by
    have hdom_all : IntegrableOn (fun r : ℝ => Real.exp (-(u / 2) * r)) (Set.Ioi 0) volume := by
      simpa using (integral_exp_neg_mul_rpow_7D 1 (u / 2) one_pos (half_pos hu)).1
    have hdom : IntegrableOn (fun r : ℝ => Real.exp (-(u / 2) * r)) (Set.Ioi R₀) volume :=
      hdom_all.mono_set (fun r hr => lt_trans hR₀_pos hr)
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
    have hr0 : 0 < r := lt_trans hR₀_pos hr
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hpow_ge : 2 / u ≤ r ^ (1 - σ) := by
      have h1 : (2 / u) ^ ((1 - σ)⁻¹) ≤ r := le_trans (le_max_right _ _) hr.le
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 (by linarith : 0 ≤ 1 - σ)
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith), Real.rpow_one] at h2
    have hr_mul : r ^ σ * r ^ (1 - σ) = r := by
      rw [← Real.rpow_add hr0, show σ + (1 - σ) = 1 by ring, Real.rpow_one]
    have hstep : r ^ σ ≤ (u / 2) * r := by
      have h1 := mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg hr0.le σ)
      rw [hr_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (half_pos hu).le
      have h3 : (u / 2) * (r ^ σ * (2 / u)) = r ^ σ := by field_simp [hu.ne']
      linarith
    linarith
  rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := R₀) hR₀_pos.le]
  exact hint_Ioc.union hint_Ioi

/-- Pollard's exact convergent series representation of the `(α/2)`-stable subordinator density
for `0 < α < 1` and `u > 0`. -/
private lemma hasSum_pollard_density
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (μ : Measure ℝ) (hμ : IsStableSubordinatorMeasure α μ)
    (u : ℝ) (hu : 0 < u) :
    let σ : ℝ := α / 2
    let p : ℝ → ℝ := fun x =>
      (1 / Real.pi) *
        (∫ η in Set.Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ) -
            ((η ^ (α / 2) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))).re
    Summable (fun m : ℕ =>
      |((-1 : ℝ) ^ (m + 1) / (((m + 1).factorial : ℝ) *
          Real.Gamma (-(((m + 1 : ℕ) : ℝ) * σ)))) * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))|) ∧
    HasSum (fun m : ℕ =>
      ((-1 : ℝ) ^ (m + 1) / (((m + 1).factorial : ℝ) *
          Real.Gamma (-(((m + 1 : ℕ) : ℝ) * σ)))) * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)))
      (p u) := by
  dsimp only
  let σ : ℝ := α / 2
  have hσ0 : 0 < σ := half_pos hα0
  have hσ1 : σ < 1 / 2 := by dsimp [σ]; linarith
  -- 1. Absolute summability of Pollard's series at `u > 0`
  have hsum_abs : Summable (fun m : ℕ =>
      |((-1 : ℝ) ^ (m + 1) / (((m + 1).factorial : ℝ) *
          Real.Gamma (-(((m + 1 : ℕ) : ℝ) * σ)))) * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))|) := by
    have hbase := (summable_two_gamma_div_factorial_mul_pow 1 1 σ 0 (u ^ (-σ))
      one_pos one_pos hσ0 le_rfl (by linarith) (Real.rpow_nonneg hu.le _)).mul_left
      ((Real.pi * u)⁻¹)
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_) hbase
    have hmσ : 0 < ((m + 1 : ℕ) : ℝ) * σ := by positivity
    have href := gamma_reflection_neg_inv (((m + 1 : ℕ) : ℝ) * σ) hmσ
    have hinv_le : |(Real.Gamma (-(((m + 1 : ℕ) : ℝ) * σ)))⁻¹| ≤
        Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) / Real.pi := by
      rw [← abs_neg, ← href, abs_div, abs_mul,
        abs_of_pos (Real.Gamma_pos_of_pos (by linarith)), abs_of_pos Real.pi_pos]
      have hsin1 : |Real.sin (Real.pi * (((m + 1 : ℕ) : ℝ) * σ))| ≤ 1 := Real.abs_sin_le_one _
      have hmul_sin := mul_le_mul_of_nonneg_left hsin1
        (Real.Gamma_pos_of_pos (by linarith : 0 < 1 + ((m + 1 : ℕ) : ℝ) * σ)).le
      rw [mul_one] at hmul_sin
      exact div_le_div_of_nonneg_right hmul_sin Real.pi_pos.le
    have hupow : u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)) = u⁻¹ * (u ^ (-σ)) ^ (m + 1) := by
      rw [← Real.rpow_natCast (u ^ (-σ)) (m + 1), ← Real.rpow_mul hu.le,
        ← Real.rpow_neg_one u, ← Real.rpow_add hu]
      congr 1; ring
    have hΓ1 : Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * (0 : ℝ)) = 1 := by simp
    rw [hΓ1, mul_one, hupow, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by positivity : 0 < u⁻¹ * (u ^ (-σ)) ^ (m + 1)),
      div_mul_eq_div_div, div_eq_mul_inv (1 / _), one_div]
    rw [abs_inv] at hinv_le
    calc
      (((m + 1).factorial : ℝ))⁻¹ * |Real.Gamma (-(((m + 1 : ℕ) : ℝ) * σ))|⁻¹ *
          (u⁻¹ * (u ^ (-σ)) ^ (m + 1))
          ≤ (((m + 1).factorial : ℝ))⁻¹ * (Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) / Real.pi) *
              (u⁻¹ * (u ^ (-σ)) ^ (m + 1)) := by
            have h1 := mul_le_mul_of_nonneg_left hinv_le
              (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (m + 1).factorial))
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (Real.pi * u)⁻¹ * (Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) /
            ((m + 1).factorial : ℝ) * (u ^ (-σ)) ^ (m + 1)) := by
            rw [mul_inv]; ring
  have hsum : Summable (fun m : ℕ =>
      ((-1 : ℝ) ^ (m + 1) / (((m + 1).factorial : ℝ) *
          Real.Gamma (-(((m + 1 : ℕ) : ℝ) * σ)))) * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hsum_abs)
  refine ⟨hsum_abs, ?_⟩
  rw [hsum.hasSum_iff_tendsto_nat]
  -- 2. Apply 7C ray rotation at `θ = π / 2`
  have hrot := (stableSubordinator_fourier_density_and_ray_rotation α hα0 (by linarith) μ hμ).2.2.2
    u (Real.pi / 2) hu (by positivity) le_rfl (by nlinarith [Real.pi_pos])
  let ζ : ℂ := Complex.exp (-Complex.I * ((Real.pi * σ : ℝ) : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp [ζ]; rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hrot_simpl :
      (∫ η in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
          ((η ^ (α / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))) =
      ∫ r in Set.Ioi (0 : ℝ),
        ((Real.exp (-u * r) : ℝ) : ℂ) * Complex.exp (-((r ^ σ : ℝ) : ℂ) * ζ) * (-Complex.I) := by
    rw [hrot]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    have he_pi2 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
      rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
        Complex.exp_mul_I]
      simp [Complex.cos_neg, Complex.sin_neg]
    have hangle : (Real.pi / 2 + Real.pi / 2) * (α / 2) = Real.pi * σ := by dsimp [σ]; ring
    rw [he_pi2, hangle, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    dsimp [ζ, σ]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination (u : ℂ) * (r : ℂ) * hI2
  -- 3. Evaluate each term `m : ℕ` of the Taylor series of `exp (-r^σ * ζ)`
  let term : ℕ → ℝ → ℂ := fun m r =>
    ((Real.exp (-u * r) : ℝ) : ℂ) * ((-((r ^ σ : ℝ) : ℂ) * ζ) ^ m / (m.factorial : ℂ)) * (-Complex.I)
  have hterm_int : ∀ m : ℕ, IntegrableOn (term m) (Set.Ioi 0) volume := by
    intro m
    have hbase := (integral_exp_neg_mul_rpow_7D (1 + (m : ℝ) * σ) u (by positivity) hu).1
    refine (hbase.const_mul (((m.factorial : ℝ))⁻¹)).mono' ?_
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
    · dsimp [term]
      exact (((Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul
        ((((Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const σ)).neg.mul
          measurable_const).pow_const m).div_const _)).mul measurable_const).aestronglyMeasurable
    · dsimp [term]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_div, norm_pow, norm_mul, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr.le σ), hζ_norm,
        mul_one, Complex.norm_natCast]
      have hpow : (r ^ σ) ^ m = r ^ ((1 + (m : ℝ) * σ) - 1) := by
        rw [← Real.rpow_natCast (r ^ σ) m, ← Real.rpow_mul hr.le]; congr 1; ring
      rw [hpow, div_eq_mul_inv]
      ring_nf; exact le_rfl
  have hterm_zero : ((1 / Real.pi) * (∫ r in Set.Ioi (0 : ℝ), term 0 r).re) = 0 := by
    have hrew : (fun r : ℝ => term 0 r) = fun r : ℝ => (-Complex.I) * ((Real.exp (-u * r) : ℝ) : ℂ) := by
      funext r; dsimp [term]; simp; ring
    rw [hrew, integral_const_mul, integral_complex_ofReal]
    simp [Complex.mul_re]
  have hterm_succ : ∀ m : ℕ,
      (1 / Real.pi) * (∫ r in Set.Ioi (0 : ℝ), term (m + 1) r).re =
        ((-1 : ℝ) ^ (m + 1) / (((m + 1).factorial : ℝ) *
          Real.Gamma (-(((m + 1 : ℕ) : ℝ) * σ)))) * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)) := by
    intro m
    let cC : ℂ := ((-1 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ)) * ζ ^ (m + 1) * (-Complex.I)
    have hrew : ∀ r ∈ Set.Ioi (0 : ℝ), term (m + 1) r =
        cC * ((Real.exp (-u * r) * r ^ ((1 + ((m + 1 : ℕ) : ℝ) * σ) - 1) : ℝ) : ℂ) := by
      intro r hr
      dsimp [term, cC]
      have hpow : ((r ^ σ : ℝ) : ℂ) ^ (m + 1) = ((r ^ ((1 + ((m + 1 : ℕ) : ℝ) * σ) - 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, ← Real.rpow_natCast (r ^ σ) (m + 1), ← Real.rpow_mul hr.le]
        congr 2; ring
      rw [show -((r ^ σ : ℝ) : ℂ) * ζ = (-1 : ℂ) * ((r ^ σ : ℝ) : ℂ) * ζ by ring,
        mul_pow, mul_pow, hpow, Complex.ofReal_mul]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul, integral_complex_ofReal,
      (integral_exp_neg_mul_rpow_7D (1 + ((m + 1 : ℕ) : ℝ) * σ) u (by positivity) hu).2]
    have hre_cC : cC.re = (-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ) *
        Real.sin (Real.pi * (((m + 1 : ℕ) : ℝ) * σ)) := by
      dsimp [cC, ζ]
      rw [← Complex.exp_nat_mul]
      have he : Complex.exp (((m + 1 : ℕ) : ℂ) * (-Complex.I * ((Real.pi * σ : ℝ) : ℂ))) =
          (Real.cos (Real.pi * (((m + 1 : ℕ) : ℝ) * σ)) : ℂ) -
            (Real.sin (Real.pi * (((m + 1 : ℕ) : ℝ) * σ)) : ℂ) * Complex.I := by
        rw [show ((m + 1 : ℕ) : ℂ) * (-Complex.I * ((Real.pi * σ : ℝ) : ℂ)) =
              ((-(Real.pi * (((m + 1 : ℕ) : ℝ) * σ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]
        simp [Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg]
      rw [he]
      have hpre : ((-1 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ)) =
          (((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hpre]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      rw [pow_succ' (-1 : ℝ) (m + 1)]
      ring
    have hmul_re : (cC * ((Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) *
        u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)) : ℝ) : ℂ)).re =
        cC.re * (Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) *
          u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))) := by
      simp [Complex.mul_re]
    rw [hmul_re, hre_cC]
    have href := gamma_reflection_neg_inv (((m + 1 : ℕ) : ℝ) * σ) (by positivity)
    have hcomb : (1 / Real.pi) * ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ) *
        Real.sin (Real.pi * (((m + 1 : ℕ) : ℝ) * σ)) *
        Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ)) =
        (-1 : ℝ) ^ (m + 1) / (((m + 1).factorial : ℝ) *
          Real.Gamma (-(((m + 1 : ℕ) : ℝ) * σ))) := by
      have hrew1 : (1 / Real.pi) * ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ) *
          Real.sin (Real.pi * (((m + 1 : ℕ) : ℝ) * σ)) *
          Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ)) =
          ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) *
            (Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) *
              Real.sin (Real.pi * (((m + 1 : ℕ) : ℝ) * σ)) / Real.pi) := by ring
      rw [hrew1, href, pow_succ]
      ring
    calc
      (1 / Real.pi) * ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ) *
          Real.sin (Real.pi * (((m + 1 : ℕ) : ℝ) * σ)) *
          (Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))))
          = ((1 / Real.pi) * ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ) *
              Real.sin (Real.pi * (((m + 1 : ℕ) : ℝ) * σ)) *
              Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ))) *
            u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)) := by ring
      _ = ((-1 : ℝ) ^ (m + 1) / (((m + 1).factorial : ℝ) *
            Real.Gamma (-(((m + 1 : ℕ) : ℝ) * σ)))) *
          u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)) := by rw [hcomb]
  -- 4. Dominated Convergence for `∑_{k < N + 1} term k r` as `N → ∞`
  have htend_int : Tendsto (fun N : ℕ => ∫ r in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range (N + 1), term k r)
      atTop (nhds (∫ r in Set.Ioi (0 : ℝ),
        ((Real.exp (-u * r) : ℝ) : ℂ) * Complex.exp (-((r ^ σ : ℝ) : ℂ) * ζ) * (-Complex.I))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun r => Real.exp (-u * r + r ^ σ))
      (fun N => (integrable_finset_sum _ fun k _ => hterm_int k).aestronglyMeasurable)
      (integrableOn_exp_neg_mul_add_rpow u σ hu hσ0 (by linarith))
      (fun N => ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
    · have hfac : ∑ k ∈ Finset.range (N + 1), term k r =
          ((Real.exp (-u * r) : ℝ) : ℂ) *
            (∑ k ∈ Finset.range (N + 1), (-((r ^ σ : ℝ) : ℂ) * ζ) ^ k / (k.factorial : ℂ)) *
            (-Complex.I) := by
        dsimp [term]
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfac, norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hsum_le : ‖∑ k ∈ Finset.range (N + 1), (-((r ^ σ : ℝ) : ℂ) * ζ) ^ k / (k.factorial : ℂ)‖ ≤
          Real.exp (r ^ σ) := by
        calc
          ‖∑ k ∈ Finset.range (N + 1), (-((r ^ σ : ℝ) : ℂ) * ζ) ^ k / (k.factorial : ℂ)‖
              ≤ ∑ k ∈ Finset.range (N + 1), ‖(-((r ^ σ : ℝ) : ℂ) * ζ) ^ k / (k.factorial : ℂ)‖ :=
                norm_sum_le _ _
          _ = ∑ k ∈ Finset.range (N + 1), (r ^ σ) ^ k / (k.factorial : ℝ) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (Real.rpow_nonneg hr.le σ), hζ_norm, mul_one, Complex.norm_natCast]
          _ ≤ Real.exp (r ^ σ) := Real.sum_le_exp_of_nonneg (Real.rpow_nonneg hr.le σ) (N + 1)
      have hmul := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos (-u * r)).le
      rwa [← Real.exp_add] at hmul
    · have hfac : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), term k r =
          ((Real.exp (-u * r) : ℝ) : ℂ) *
            (∑ k ∈ Finset.range (N + 1), (-((r ^ σ : ℝ) : ℂ) * ζ) ^ k / (k.factorial : ℂ)) *
            (-Complex.I) := by
        intro N; dsimp [term]; rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [hfac]
      have hexp_lim : Tendsto (fun N : ℕ =>
          ∑ k ∈ Finset.range (N + 1), (-((r ^ σ : ℝ) : ℂ) * ζ) ^ k / (k.factorial : ℂ))
          atTop (nhds (Complex.exp (-((r ^ σ : ℝ) : ℂ) * ζ))) := by
        have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (-((r ^ σ : ℝ) : ℂ) * ζ)).tendsto_sum_nat
        rw [← Complex.exp_eq_exp_ℂ] at h
        exact h.comp (tendsto_add_atTop_nat 1)
      exact (hexp_lim.const_mul _).mul_const _
  have htend_re : Tendsto (fun N : ℕ =>
      (1 / Real.pi) * (∫ r in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range (N + 1), term k r).re)
      atTop (nhds ((1 / Real.pi) * (∫ η in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
          ((η ^ (α / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))).re)) := by
    have hcont : Continuous (fun z : ℂ => (1 / Real.pi) * z.re) :=
      continuous_const.mul Complex.continuous_re
    rw [hrot_simpl]
    exact hcont.continuousAt.tendsto.comp htend_int
  refine htend_re.congr fun N => ?_
  rw [integral_finset_sum _ fun k _ => hterm_int k, Finset.sum_range_succ',
    Complex.add_re, mul_add, Complex.re_sum, Finset.mul_sum, hterm_zero, add_zero]
  refine Finset.sum_congr rfl fun m _ => hterm_succ m

/-- Exact 1D spatial-$u$ `lintegral` for each lattice vector `n` (norm `r > 0`) and Pollard index `m + 1`. -/
private lemma lintegral_spatial_pollard_term
    (d : ℕ) (hd : 1 ≤ d) (α t r : ℝ) (hα : 0 < α) (ht : 0 < t) (hr : 0 < r) (m : ℕ) :
    ∫⁻ u in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
        Real.exp (-r ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * u))) *
        u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * (α / 2)))) =
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * Real.pi ^ (-(d : ℝ) / 2) *
        Real.Gamma (((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α) / 2) *
        r ^ (-((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α)) * t ^ (m + 1)) := by
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd)
  let σ : ℝ := α / 2
  let k : ℝ := ((m + 1 : ℕ) : ℝ)
  have hk_pos : 0 < k := by positivity
  let A : ℝ := r ^ 2 / (4 * t ^ ((2 : ℝ) / α))
  have hA : 0 < A := by
    have htpow : 0 < t ^ ((2 : ℝ) / α) := Real.rpow_pos_of_pos ht _
    positivity
  have himg : (fun v : ℝ => A / v) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact div_pos hA hv
    · intro hu; exact ⟨A / u, div_pos hA hu, div_div_cancel₀ hA.ne'⟩
  have hf' : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => A / x) (-(A / v ^ 2)) (Set.Ioi 0) v := by
    intro v hv
    have hv0 : 0 < v := hv
    have h1 : HasDerivWithinAt (fun x : ℝ => A / x) ((0 * v - A * 1) / v ^ 2) (Set.Ioi 0) v :=
      ((hasDerivAt_const v A).div (hasDerivAt_id v) hv0.ne').hasDerivWithinAt
    exact h1.congr_deriv (by ring)
  have hinj : Set.InjOn (fun v : ℝ => A / v) (Set.Ioi (0 : ℝ)) := by
    intro v₁ hv₁ v₂ hv₂ h
    have hv₁' : 0 < v₁ := hv₁
    have hv₂' : 0 < v₂ := hv₂
    have this := congrArg (fun z => z * v₁ * v₂) h
    dsimp at this
    field_simp at this
    exact this.symm
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj
    (fun u : ℝ => ENNReal.ofReal ((4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
      Real.exp (-r ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * u))) *
      u ^ (-(1 + k * σ))))
  rw [himg] at hjac
  rw [hjac]
  let C : ℝ := (2 : ℝ) ^ (k * α) * Real.pi ^ (-(d : ℝ) / 2) * r ^ (-((d : ℝ) + k * α)) * t ^ (m + 1)
  have hC0 : 0 ≤ C := by positivity
  have hsimpl : ∀ v ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal |-(A / v ^ 2)| *
        ENNReal.ofReal ((4 * Real.pi * t ^ ((2 : ℝ) / α) * (A / v)) ^ (-(d : ℝ) / 2) *
          Real.exp (-r ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * (A / v)))) *
          (A / v) ^ (-(1 + k * σ))) =
      ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-v) * v ^ (((d : ℝ) + k * α) / 2 - 1)) := by
    intro v hv
    have hv0 : 0 < v := hv
    rw [abs_neg, abs_of_pos (div_pos hA (pow_pos hv0 2)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC0]
    congr 1
    have htpow : 0 < t ^ ((2 : ℝ) / α) := Real.rpow_pos_of_pos ht _
    have hexp_eq : -r ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * (A / v))) = -v := by
      dsimp [A]; field_simp
    have h4πA : 4 * Real.pi * t ^ ((2 : ℝ) / α) * (A / v) = Real.pi * r ^ 2 / v := by
      dsimp [A]; field_simp
    rw [hexp_eq, h4πA]
    have h1 : (Real.pi * r ^ 2 / v) ^ (-(d : ℝ) / 2) =
        Real.pi ^ (-(d : ℝ) / 2) * r ^ (-(d : ℝ)) * v ^ ((d : ℝ) / 2) := by
      rw [Real.div_rpow (by positivity) hv0.le, Real.mul_rpow Real.pi_pos.le (sq_nonneg r),
        ← Real.rpow_two r, ← Real.rpow_mul hr.le, show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring,
        div_eq_mul_inv, ← Real.rpow_neg hv0.le, show -(-(d : ℝ) / 2) = (d : ℝ) / 2 by ring]
    have h2 : (A / v ^ 2) * (A / v) ^ (-(1 + k * σ)) =
        A ^ (-(k * σ)) * v ^ (k * σ - 1) := by
      rw [Real.div_rpow hA.le hv0.le, div_eq_mul_inv (A ^ _),
        ← Real.rpow_neg hv0.le, neg_neg]
      have hA_pow : A * A ^ (-(1 + k * σ)) = A ^ (-(k * σ)) := by
        conv_lhs => lhs; rw [← Real.rpow_one A]
        rw [← Real.rpow_add hA]; congr 1; ring
      have hv_pow : (v ^ 2)⁻¹ * v ^ (1 + k * σ) = v ^ (k * σ - 1) := by
        rw [show (v ^ 2)⁻¹ = v ^ (-2 : ℝ) by rw [Real.rpow_neg hv0.le, Real.rpow_two],
          ← Real.rpow_add hv0]
        congr 1; ring
      calc
        A / v ^ 2 * (A ^ (-(1 + k * σ)) * v ^ (1 + k * σ))
            = (A * A ^ (-(1 + k * σ))) * ((v ^ 2)⁻¹ * v ^ (1 + k * σ)) := by ring
        _ = A ^ (-(k * σ)) * v ^ (k * σ - 1) := by rw [hA_pow, hv_pow]
    have hA_val : A ^ (-(k * σ)) = (2 : ℝ) ^ (k * α) * r ^ (-(k * α)) * t ^ (m + 1) := by
      dsimp [A]
      rw [Real.div_rpow (sq_nonneg r) (by positivity),
        div_eq_mul_inv ((r ^ 2) ^ _),
        ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * t ^ ((2 : ℝ) / α)), neg_neg,
        Real.mul_rpow (by positivity) htpow.le,
        ← Real.rpow_two r, ← Real.rpow_mul hr.le,
        show (2 : ℝ) * (-(k * σ)) = -(k * α) by dsimp [σ]; ring,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) * (k * σ) = k * α by dsimp [σ]; ring,
        ← Real.rpow_mul ht.le,
        show (2 : ℝ) / α * (k * σ) = k by dsimp [σ]; field_simp [hα.ne'],
        Real.rpow_natCast]
      ring
    have hr_comb : r ^ (-(d : ℝ)) * r ^ (-(k * α)) = r ^ (-((d : ℝ) + k * α)) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    have hv_comb : v ^ ((d : ℝ) / 2) * v ^ (k * σ - 1) = v ^ (((d : ℝ) + k * α) / 2 - 1) := by
      rw [← Real.rpow_add hv]; congr 1; dsimp [σ]; ring
    rw [h1]
    calc
      A / v ^ 2 * (Real.pi ^ (-(d : ℝ) / 2) * r ^ (-(d : ℝ)) * v ^ ((d : ℝ) / 2) *
          Real.exp (-v) * (A / v) ^ (-(1 + k * σ)))
          = Real.pi ^ (-(d : ℝ) / 2) * r ^ (-(d : ℝ)) * v ^ ((d : ℝ) / 2) *
              (A / v ^ 2 * (A / v) ^ (-(1 + k * σ))) * Real.exp (-v) := by ring
      _ = Real.pi ^ (-(d : ℝ) / 2) * r ^ (-(d : ℝ)) * A ^ (-(k * σ)) *
            (Real.exp (-v) * (v ^ ((d : ℝ) / 2) * v ^ (k * σ - 1))) := by rw [h2]; ring
      _ = ((2 : ℝ) ^ (k * α) * Real.pi ^ (-(d : ℝ) / 2) * (r ^ (-(d : ℝ)) * r ^ (-(k * α))) *
            t ^ (m + 1)) * (Real.exp (-v) * v ^ (((d : ℝ) + k * α) / 2 - 1)) := by
              rw [hA_val, hv_comb]; ring
      _ = C * (Real.exp (-v) * v ^ (((d : ℝ) + k * α) / 2 - 1)) := by rw [hr_comb]
  rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hsimpl),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_gamma_integrand_7D (((d : ℝ) + k * α) / 2) (by positivity),
    ← ENNReal.ofReal_mul hC0]
  congr 1
  dsimp [C, k]
  ring

theorem epstein_zeta_entire_regime_proof
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∀ α : ℝ, 0 < α → α < 1 →
      (∀ z : ℝ, Summable (fun m : ℕ => epsteinExpansionCoeff d Λ α (m + 1) * z ^ (m + 1))) ∧
      (∀ t : ℝ, 0 < t →
        HasSum (fun m : ℕ => epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1))
          (fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t)) := by
  intro α hα0 hα1
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd)
  let σ : ℝ := α / 2
  have hσ0 : 0 < σ := half_pos hα0
  have hα2 : α < 2 := by linarith
  obtain ⟨hlpos, _⟩ := shortestNonzeroLength_pos_and_le d hd Λ
  set l : ℝ := shortestNonzeroLength Λ
  -- Nonnegativity of `torusCovolume Λ` via Poisson inversion at `s = 1`
  have hcov_nonneg : 0 ≤ torusCovolume Λ := by
    have hp1 := classicalThetaTrace_poisson_identity d hd Λ 1 one_pos
    have hth_nonneg : 0 ≤ classicalThetaTrace Λ 1 := tsum_nonneg fun _ => (Real.exp_pos _).le
    have hfac1 : 0 < (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hfac2 : 0 < 1 + dualSpatialNonzeroSum Λ 1 := by
      have hsp0 : 0 ≤ dualSpatialNonzeroSum Λ 1 := tsum_nonneg fun _ => by positivity
      linarith
    have heq : classicalThetaTrace Λ 1 =
        torusCovolume Λ * ((4 * Real.pi * 1) ^ (-(d : ℝ) / 2) * (1 + dualSpatialNonzeroSum Λ 1)) := by
      rw [hp1.2.2.2]; ring
    nlinarith [mul_pos hfac1 hfac2]
  -- Epstein zeta baseline at `s = d + α > d`
  obtain ⟨_, _, hζ_tail⟩ := epsteinZeta_summable_and_bound d hd Λ ((d : ℝ) + α) (by linarith)
  -- 1. Absolute summability for every `z : ℝ`
  have hsum_abs_all : ∀ z : ℝ,
      Summable (fun m : ℕ => |epsteinExpansionCoeff d Λ α (m + 1) * z ^ (m + 1)|) := by
    intro z
    let C : ℝ := torusCovolume Λ * Real.pi ^ (-(d : ℝ) / 2 - 1) * l ^ α * epsteinZeta Λ ((d : ℝ) + α)
    let R : ℝ := (2 : ℝ) ^ α * l ^ (-α) * |z|
    have hbase := (summable_two_gamma_div_factorial_mul_pow 1 ((d : ℝ) / 2) σ σ R
      one_pos (half_pos hd_pos) hσ0 hσ0.le (by dsimp [σ]; linarith) (by positivity)).mul_left C
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_) hbase
    unfold epsteinExpansionCoeff
    have hmα : 0 < ((m + 1 : ℕ) : ℝ) * α := by positivity
    have hζ_le : epsteinZeta Λ ((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α) ≤
        l ^ α * (l ^ (-α)) ^ (m + 1) * epsteinZeta Λ ((d : ℝ) + α) := by
      have h1 := hζ_tail ((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α) (by
        have hge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith)
      have hexp : ((d : ℝ) + α) - ((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α) =
          α + ((m + 1 : ℕ) : ℝ) * (-α) := by ring
      rw [hexp, Real.rpow_add hlpos, mul_comm ((m + 1 : ℕ) : ℝ) (-α),
        Real.rpow_mul hlpos.le, Real.rpow_natCast] at h1
      simpa [mul_assoc] using h1
    have hζ_nonneg : 0 ≤ epsteinZeta Λ ((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α) :=
      tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have href := gamma_reflection_neg_inv (((m + 1 : ℕ) : ℝ) * σ) (by positivity)
    have hinv_le : |(Real.Gamma (-(((m + 1 : ℕ) : ℝ) * α) / 2))⁻¹| ≤
        Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) / Real.pi := by
      have harg : -(((m + 1 : ℕ) : ℝ) * α) / 2 = -(((m + 1 : ℕ) : ℝ) * σ) := by dsimp [σ]; ring
      rw [harg, ← abs_neg, ← href, abs_div, abs_mul,
        abs_of_pos (Real.Gamma_pos_of_pos (by positivity)), abs_of_pos Real.pi_pos]
      have hsin1 : |Real.sin (Real.pi * (((m + 1 : ℕ) : ℝ) * σ))| ≤ 1 := Real.abs_sin_le_one _
      have hmul_sin := mul_le_mul_of_nonneg_left hsin1
        (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + ((m + 1 : ℕ) : ℝ) * σ)).le
      rw [mul_one] at hmul_sin
      exact div_le_div_of_nonneg_right hmul_sin Real.pi_pos.le
    have hΓ2_arg : ((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α) / 2 = (d : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) * σ := by
      dsimp [σ]; ring
    have h2pow : (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) = ((2 : ℝ) ^ α) ^ (m + 1) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hπ_comb : Real.pi ^ (-(d : ℝ) / 2) / Real.pi = Real.pi ^ (-(d : ℝ) / 2 - 1) := by
      conv_lhs => rhs; rw [← Real.rpow_one Real.pi]
      rw [← Real.rpow_sub Real.pi_pos]
    rw [hΓ2_arg, h2pow, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_div,
      abs_pow, abs_pow, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg hcov_nonneg,
      abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (Real.rpow_pos_of_pos two_pos α),
      abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos _),
      abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
      abs_of_nonneg hζ_nonneg]
    have h1 : Real.Gamma ((d : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) * σ) /
          |Real.Gamma (-(((m + 1 : ℕ) : ℝ) * α) / 2)| ≤
        Real.Gamma ((d : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) * σ) *
          (Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) / Real.pi) := by
      rw [div_eq_mul_inv, ← abs_inv]
      exact mul_le_mul_of_nonneg_left hinv_le (Real.Gamma_pos_of_pos (by positivity)).le
    have h2 : (Real.Gamma ((d : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) * σ) /
          |Real.Gamma (-(((m + 1 : ℕ) : ℝ) * α) / 2)|) *
          epsteinZeta Λ ((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α) ≤
        (Real.Gamma ((d : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) * σ) *
          (Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) / Real.pi)) *
          (l ^ α * (l ^ (-α)) ^ (m + 1) * epsteinZeta Λ ((d : ℝ) + α)) :=
      mul_le_mul h1 hζ_le hζ_nonneg (by positivity)
    have hpre_nonneg : 0 ≤ torusCovolume Λ *
        (1 / ((m + 1).factorial : ℝ) * (((2 : ℝ) ^ α) ^ (m + 1) * Real.pi ^ (-(d : ℝ) / 2))) :=
      mul_nonneg hcov_nonneg (by positivity)
    have h3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 hpre_nonneg) (pow_nonneg (abs_nonneg z) (m + 1))
    calc
      torusCovolume Λ * (1 / ((m + 1).factorial : ℝ) *
          (((2 : ℝ) ^ α) ^ (m + 1) * Real.pi ^ (-(d : ℝ) / 2)) *
          (Real.Gamma ((d : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) * σ) /
            |Real.Gamma (-(((m + 1 : ℕ) : ℝ) * α) / 2)|) *
          epsteinZeta Λ ((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α)) * |z| ^ (m + 1)
          = torusCovolume Λ * (1 / ((m + 1).factorial : ℝ) *
              (((2 : ℝ) ^ α) ^ (m + 1) * Real.pi ^ (-(d : ℝ) / 2))) *
              ((Real.Gamma ((d : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) * σ) /
                |Real.Gamma (-(((m + 1 : ℕ) : ℝ) * α) / 2)|) *
                epsteinZeta Λ ((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α)) * |z| ^ (m + 1) := by ring
      _ ≤ torusCovolume Λ * (1 / ((m + 1).factorial : ℝ) *
              (((2 : ℝ) ^ α) ^ (m + 1) * Real.pi ^ (-(d : ℝ) / 2))) *
              ((Real.Gamma ((d : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) * σ) *
                (Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) / Real.pi)) *
                (l ^ α * (l ^ (-α)) ^ (m + 1) * epsteinZeta Λ ((d : ℝ) + α))) * |z| ^ (m + 1) := h3
      _ = torusCovolume Λ * (Real.pi ^ (-(d : ℝ) / 2) / Real.pi) * l ^ α * epsteinZeta Λ ((d : ℝ) + α) *
            (Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) *
              Real.Gamma ((d : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) * σ) / ((m + 1).factorial : ℝ) *
              (((2 : ℝ) ^ α) ^ (m + 1) * (l ^ (-α)) ^ (m + 1) * |z| ^ (m + 1))) := by ring
      _ = C * (Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) *
            Real.Gamma ((d : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) * σ) / ((m + 1).factorial : ℝ) *
            R ^ (m + 1)) := by
            rw [hπ_comb]; dsimp [C, R]; rw [mul_pow, mul_pow]
  have hsum_all : ∀ z : ℝ,
      Summable (fun m : ℕ => epsteinExpansionCoeff d Λ α (m + 1) * z ^ (m + 1)) :=
    fun z => Summable.of_norm (by simpa [Real.norm_eq_abs] using hsum_abs_all z)
  -- 2. Exact `HasSum` identity for `t > 0`
  have hhasSum_all : ∀ t : ℝ, 0 < t →
      HasSum (fun m : ℕ => epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1))
        (fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t) := by
    intro t ht
    haveI : Countable Λ := countable_of_isZLattice_7D Λ
    rw [(hsum_all t).hasSum_iff_tendsto_nat]
    -- Obtain the unique `(α/2)`-stable subordinator measure `μ` and its Fourier density `p`
    obtain ⟨μ, hμ, _⟩ := exists_unique_stableSubordinatorMeasure α hα0 hα2
    haveI : IsProbabilityMeasure μ := hμ.isProb
    let p : ℝ → ℝ := fun u =>
      (1 / Real.pi) *
        (∫ η in Set.Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
            ((η ^ (α / 2) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))).re
    obtain ⟨hp_cont, hp_nonneg, hμ_dens, _⟩ :=
      stableSubordinator_fourier_density_and_ray_rotation α hα0 hα2 μ hμ
    -- Step A: Express `Z_{Λ,α}(t) - Weyl_{Λ,α}(t) = ∫ u in (0, ∞), K u * p u ∂volume`
    obtain ⟨_, hInt_theta, hsub⟩ :=
      fractionalHeatTrace_subordination d hd Λ α hα0 hα2 μ hμ t ht
    obtain ⟨_, _, hweyl_int, _⟩ :=
      scale_split_dual_trace_identity d hd Λ α hα0 hα2 μ hμ t ht 1 one_pos
    let W : ℝ → ℝ := fun u =>
      torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2)
    let K : ℝ → ℝ := fun u => W u * dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)
    have hW_nonneg : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ W u := fun u hu => by
      have hu0 : 0 < u := hu
      dsimp [W]
      have htpow : 0 < t ^ ((2 : ℝ) / α) := Real.rpow_pos_of_pos ht _
      exact mul_nonneg hcov_nonneg (Real.rpow_nonneg (by positivity) _)
    have hK_nonneg : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ K u := fun u hu =>
      mul_nonneg (hW_nonneg u hu) (tsum_nonneg fun _ => (Real.exp_pos _).le)
    have hpoisson_Ioi : ∀ u ∈ Set.Ioi (0 : ℝ),
        classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) = W u + K u := by
      intro u hu
      have hs : 0 < t ^ ((2 : ℝ) / α) * u := mul_pos (Real.rpow_pos_of_pos ht _) hu
      have h := (classicalThetaTrace_poisson_identity d hd Λ (t ^ ((2 : ℝ) / α) * u) hs).2.2.2
      dsimp [W, K]
      have h1 : classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) =
          torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
            (1 + dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) := by
        simpa [mul_assoc] using h
      linarith
    have hInt_W : IntegrableOn W (Set.Ioi 0) μ := by
      refine hInt_theta.mono'
        ((measurable_const.mul ((measurable_const.mul measurable_id).pow_const _)).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      rw [hpoisson_Ioi u hu, Real.norm_eq_abs, abs_of_nonneg (hW_nonneg u hu)]
      linarith [hK_nonneg u hu]
    have hInt_K_mu : IntegrableOn K (Set.Ioi 0) μ := by
      refine (hInt_theta.sub hInt_W).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      dsimp only [Pi.sub_apply]
      linarith [hpoisson_Ioi u hu]
    have hdiff_mu : fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t =
        ∫ u in Set.Ioi 0, K u ∂μ := by
      rw [hsub, ← hweyl_int, ← integral_sub hInt_theta hInt_W]
      refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      dsimp only
      linarith [hpoisson_Ioi u hu]
    -- Globally measurable version of `K` agreeing with `K` on `(0, ∞)`
    let K_meas : ℝ → ℝ := fun u =>
      W u * (∑' n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 },
        ENNReal.ofReal (Real.exp (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 /
          (4 * (t ^ ((2 : ℝ) / α) * u))))).toReal
    have hK_meas_meas : Measurable K_meas := by
      refine (measurable_const.mul ((measurable_const.mul measurable_id).pow_const _)).mul ?_
      refine ENNReal.measurable_toReal.comp (Measurable.ennreal_tsum fun n => ?_)
      exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.div (measurable_const.mul (measurable_const.mul measurable_id))))
    have hK_eq_meas : ∀ u ∈ Set.Ioi (0 : ℝ), K u = K_meas u := by
      intro u hu
      have hs : 0 < t ^ ((2 : ℝ) / α) * u := mul_pos (Real.rpow_pos_of_pos ht _) hu
      have hsum_u := (classicalThetaTrace_poisson_identity d hd Λ (t ^ ((2 : ℝ) / α) * u) hs).2.1
      dsimp [K, K_meas, dualSpatialNonzeroSum]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hsum_u,
        ENNReal.toReal_ofReal (tsum_nonneg fun _ => (Real.exp_pos _).le)]
    have hK_aesm : AEStronglyMeasurable K (volume.restrict (Set.Ioi 0)) :=
      hK_meas_meas.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (hK_eq_meas u hu).symm)
    -- Step B: Pollard coefficients `a m` and dominating function `B u = ∑' m, |a m| u^(-(1 + (m+1)σ))`
    let a : ℕ → ℝ := fun m =>
      (-1 : ℝ) ^ (m + 1) / (((m + 1).factorial : ℝ) *
        Real.Gamma (-(((m + 1 : ℕ) : ℝ) * σ)))
    let B_meas : ℝ → ℝ := fun u =>
      (∑' m : ℕ, ENNReal.ofReal (|a m| * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)))).toReal
    let B : ℝ → ℝ := fun u => ∑' m : ℕ, |a m| * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))
    have hB_meas_meas : Measurable B_meas :=
      ENNReal.measurable_toReal.comp (Measurable.ennreal_tsum fun m =>
        ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _)))
    have hB_eq_meas : ∀ u ∈ Set.Ioi (0 : ℝ), B u = B_meas u := by
      intro u hu
      have hsum_u := (hasSum_pollard_density α hα0 hα1 μ hμ u hu).1
      have hsum_u' : Summable (fun m : ℕ => |a m| * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))) := by
        refine hsum_u.congr fun m => ?_
        dsimp [a]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _)]
      dsimp [B, B_meas]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (abs_nonneg _)
            (Real.rpow_nonneg hu.le _)) hsum_u',
        ENNReal.toReal_ofReal (tsum_nonneg fun m => mul_nonneg (abs_nonneg _)
          (Real.rpow_nonneg hu.le _))]
    have hB_aesm : AEStronglyMeasurable B (volume.restrict (Set.Ioi 0)) :=
      hB_meas_meas.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (hB_eq_meas u hu).symm)
    -- Step C: Exact `lintegral` of `K u * u^(-(1 + (m+1)σ))` for each `m`
    let T_pos : ℕ → ℝ := fun m =>
      torusCovolume Λ * ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * Real.pi ^ (-(d : ℝ) / 2) *
        Real.Gamma (((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α) / 2) *
        epsteinZeta Λ ((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α) * t ^ (m + 1))
    have hT_pos_nonneg : ∀ m, 0 ≤ T_pos m := fun m => by
      dsimp [T_pos]
      have hζ0 : 0 ≤ epsteinZeta Λ ((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α) :=
        tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
      exact mul_nonneg hcov_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg Real.pi_pos.le _))
        (Real.Gamma_pos_of_pos (by positivity)).le) hζ0) (pow_nonneg ht.le _))
    have hlint_K_pow : ∀ m : ℕ,
        ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (K u * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))) =
          ENNReal.ofReal (T_pos m) := by
      intro m
      have hrew_u : ∀ u ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (K u * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))) =
          ∑' n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 },
            ENNReal.ofReal (torusCovolume Λ) *
              ENNReal.ofReal ((4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
                Real.exp (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * u))) *
                u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))) := by
        intro u hu
        have hs : 0 < t ^ ((2 : ℝ) / α) * u := mul_pos (Real.rpow_pos_of_pos ht _) hu
        have hsum_u := (classicalThetaTrace_poisson_identity d hd Λ (t ^ ((2 : ℝ) / α) * u) hs).2.1
        dsimp [K, W, dualSpatialNonzeroSum]
        rw [ENNReal.ofReal_mul (mul_nonneg (hW_nonneg u hu) (tsum_nonneg fun _ => (Real.exp_pos _).le)),
          ENNReal.ofReal_mul (hW_nonneg u hu),
          ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hsum_u,
          ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun n => ?_
        have hu0 : 0 < u := hu
        have hbase : 0 ≤ (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) :=
          Real.rpow_nonneg (by have := Real.rpow_pos_of_pos ht ((2 : ℝ) / α); positivity) _
        rw [ENNReal.ofReal_mul hcov_nonneg, mul_assoc, mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hbase]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hrew_u, lintegral_tsum]
      · have hterm_eval : ∀ n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 },
            ∫⁻ u in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (torusCovolume Λ) *
                ENNReal.ofReal ((4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
                  Real.exp (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * u))) *
                  u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))) =
            ENNReal.ofReal (torusCovolume Λ *
              ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * Real.pi ^ (-(d : ℝ) / 2) *
                Real.Gamma (((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α) / 2) *
                ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α)) *
                t ^ (m + 1))) := by
          intro n
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_spatial_pollard_term d hd α t ‖(n : EuclideanSpace ℝ (Fin d))‖ hα0 ht
              (norm_pos_iff.mpr n.2) m,
            ← ENNReal.ofReal_mul hcov_nonneg]
        simp_rw [hterm_eval]
        have hmα : 0 < ((m + 1 : ℕ) : ℝ) * α := by positivity
        have hsum_ζ_m := (epsteinZeta_summable_and_bound d hd Λ
          ((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α) (by linarith)).1
        let fac : ℝ := torusCovolume Λ * ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * Real.pi ^ (-(d : ℝ) / 2) *
          Real.Gamma (((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α) / 2) * t ^ (m + 1))
        have hsum_n : Summable (fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
            torusCovolume Λ * ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * Real.pi ^ (-(d : ℝ) / 2) *
              Real.Gamma (((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α) / 2) *
              ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α)) *
              t ^ (m + 1))) := by
          refine (hsum_ζ_m.mul_left fac).congr fun n => ?_
          dsimp [fac]; ring
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
              exact mul_nonneg hcov_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
                (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg Real.pi_pos.le _))
                (Real.Gamma_pos_of_pos (by positivity)).le)
                (Real.rpow_nonneg (norm_nonneg _) _)) (pow_nonneg ht.le _))) hsum_n]
        congr 1
        have hrew_n : (fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
            torusCovolume Λ * ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * Real.pi ^ (-(d : ℝ) / 2) *
              Real.Gamma (((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α) / 2) *
              ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α)) *
              t ^ (m + 1))) =
            fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
              fac * ‖(n.1 : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + ((m + 1 : ℕ) : ℝ) * α)) := by
          funext n; dsimp [fac]; ring
        rw [hrew_n, tsum_mul_left]
        dsimp [T_pos, fac, epsteinZeta]; ring
      · intro n
        refine (measurable_const.mul (ENNReal.measurable_ofReal.comp ?_)).aemeasurable
        exact (((measurable_const.mul measurable_id).pow_const _).mul
          (Real.continuous_exp.measurable.comp
            (measurable_const.div (measurable_const.mul (measurable_const.mul measurable_id))))).mul
          (measurable_id.pow_const _)
    have hcoeff_eq : ∀ m : ℕ, a m * T_pos m = epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1) := by
      intro m
      dsimp [a, T_pos, epsteinExpansionCoeff]
      have harg : -(((m + 1 : ℕ) : ℝ) * σ) = -(((m + 1 : ℕ) : ℝ) * α) / 2 := by dsimp [σ]; ring
      rw [harg]
      ring
    -- Integrability and value of each `m`-th term `u ↦ a m * K u * u^(-(1 + (m+1)σ))`
    have hInt_m : ∀ m : ℕ,
        IntegrableOn (fun u : ℝ => a m * (K u * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))))
          (Set.Ioi 0) volume ∧
        ∫ u in Set.Ioi (0 : ℝ), a m * (K u * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))) =
          epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1) := by
      intro m
      have hnonneg_m : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
          0 ≤ K u * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)) :=
        ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
          mul_nonneg (hK_nonneg u hu) (Real.rpow_nonneg hu.le _)
      have hInt_base : IntegrableOn (fun u : ℝ => K u * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)))
          (Set.Ioi 0) volume := by
        refine ⟨hK_aesm.mul (measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal hnonneg_m, hlint_K_pow m]
        exact ENNReal.ofReal_lt_top
      have hval_base : ∫ u in Set.Ioi (0 : ℝ), K u * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)) = T_pos m := by
        have h := ofReal_integral_eq_lintegral_ofReal hInt_base hnonneg_m
        rw [hlint_K_pow m] at h
        exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg_m) (hT_pos_nonneg m)).mp h
      refine ⟨hInt_base.const_mul (a m), ?_⟩
      rw [integral_const_mul, hval_base, hcoeff_eq m]
    -- Step D: Integrability of the dominating function `u ↦ K u * B u` on `(0, ∞)`
    have hInt_KB : IntegrableOn (fun u : ℝ => K u * B u) (Set.Ioi 0) volume := by
      have hnonneg_KB : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ K u * B u :=
        ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
          mul_nonneg (hK_nonneg u hu) (tsum_nonneg fun m =>
            mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hu.le _))
      refine ⟨hK_aesm.mul hB_aesm, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hnonneg_KB]
      have hrew_KB : ∀ u ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (K u * B u) =
          ∑' m : ℕ, ENNReal.ofReal (|a m|) *
            ENNReal.ofReal (K u * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))) := by
        intro u hu
        have hsum_u := (hasSum_pollard_density α hα0 hα1 μ hμ u hu).1
        have hsum_u' : Summable (fun m : ℕ => |a m| * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))) := by
          refine hsum_u.congr fun m => ?_
          dsimp [a]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _)]
        dsimp [B]
        rw [ENNReal.ofReal_mul (hK_nonneg u hu),
          ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (abs_nonneg _)
            (Real.rpow_nonneg hu.le _)) hsum_u',
          ← ENNReal.tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc, mul_comm (ENNReal.ofReal (K u)),
          mul_assoc, ← ENNReal.ofReal_mul (hK_nonneg u hu)]
      rw [setLIntegral_congr_fun measurableSet_Ioi hrew_KB, lintegral_tsum]
      · have hterm_B : ∀ m : ℕ,
            ∫⁻ u in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (|a m|) * ENNReal.ofReal (K u * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))) =
            ENNReal.ofReal (|epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1)|) := by
          intro m
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlint_K_pow m,
            ← ENNReal.ofReal_mul (abs_nonneg _), ← hcoeff_eq m, abs_mul,
            abs_of_nonneg (hT_pos_nonneg m)]
        simp_rw [hterm_B]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) (hsum_abs_all t)]
        exact ENNReal.ofReal_lt_top
      · intro m
        exact (AEMeasurable.mul measurable_const.aemeasurable (ENNReal.measurable_ofReal.comp_aemeasurable
          (hK_aesm.aemeasurable.mul (measurable_id.pow_const _).aemeasurable)))
    -- Step E: Identify `∫ u in (0, ∞), K u * p u ∂volume = Z_{Λ,α}(t) - Weyl_{Λ,α}(t)`
    have hdiff_vol : ∫ u in Set.Ioi (0 : ℝ), K u * p u =
        fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t := by
      have hnonneg_Kmu : ∀ᵐ u ∂(μ.restrict (Set.Ioi 0)), 0 ≤ K u :=
        ae_restrict_of_forall_mem measurableSet_Ioi hK_nonneg
      have hnonneg_Kp : ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)), 0 ≤ K u * p u :=
        ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
          mul_nonneg (hK_nonneg u hu) (hp_nonneg u)
      have hInt_Kp : IntegrableOn (fun u : ℝ => K u * p u) (Set.Ioi 0) volume := by
        refine hInt_KB.mono' (hK_aesm.mul hp_cont.aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
        have hpol := hasSum_pollard_density α hα0 hα1 μ hμ u hu
        have hp_le_B : p u ≤ B u := by
          have hp_eq : p u = ∑' m : ℕ, a m * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)) := hpol.2.tsum_eq.symm
          rw [hp_eq]
          have hsum_u' : Summable (fun m : ℕ => |a m| * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))) := by
            refine hpol.1.congr fun m => ?_
            dsimp [a]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _)]
          have hsum_raw : Summable (fun m : ℕ => a m * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))) :=
            Summable.of_norm (by
              refine hsum_u'.congr fun m => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _)])
          refine hasSum_le (fun m => ?_) hsum_raw.hasSum hsum_u'.hasSum
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hu.le _)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nonneg u hu) (hp_nonneg u))]
        exact mul_le_mul_of_nonneg_left hp_le_B (hK_nonneg u hu)
      have hlint_eq : ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (K u * p u) =
          ∫⁻ u in Set.Ioi 0, ENNReal.ofReal (K u) ∂μ := by
        have h1 : ∫⁻ u in Set.Ioi 0, ENNReal.ofReal (K u) ∂μ =
            ∫⁻ u : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (K_meas x)) u ∂μ := by
          rw [lintegral_indicator measurableSet_Ioi]
          exact setLIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [hK_eq_meas u hu]
        have hp_meas : Measurable (fun u : ℝ => ENNReal.ofReal (p u)) :=
          ENNReal.measurable_ofReal.comp hp_cont.measurable
        have hg_meas : Measurable (fun u : ℝ =>
            (Set.Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (K_meas x)) u) :=
          Measurable.indicator (ENNReal.measurable_ofReal.comp hK_meas_meas) measurableSet_Ioi
        rw [h1, hμ_dens, lintegral_withDensity_eq_lintegral_mul _ hp_meas hg_meas]
        have hrew : ((fun u : ℝ => ENNReal.ofReal (p u)) *
              (fun u : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (K_meas x)) u)) =
            (Set.Ioi (0 : ℝ)).indicator (fun u => ENNReal.ofReal (K u * p u)) := by
          funext u
          dsimp only [Pi.mul_apply]
          by_cases hu : 0 < u
          · simp only [Set.indicator, Set.mem_Ioi, if_pos hu]
            rw [← hK_eq_meas u hu, mul_comm, ← ENNReal.ofReal_mul (hK_nonneg u hu)]
          · simp only [Set.indicator, Set.mem_Ioi, if_neg hu, mul_zero]
        rw [hrew, lintegral_indicator measurableSet_Ioi]
      have hof1 := ofReal_integral_eq_lintegral_ofReal hInt_Kp hnonneg_Kp
      have hof2 := ofReal_integral_eq_lintegral_ofReal hInt_K_mu hnonneg_Kmu
      rw [hlint_eq, ← hof2] at hof1
      rw [hdiff_mu]
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg_Kp)
        (integral_nonneg_of_ae hnonneg_Kmu)).mp hof1
    -- Step F: Dominated Convergence for partial sums on `(0, ∞)`
    have htend_vol : Tendsto (fun N : ℕ =>
        ∫ u in Set.Ioi (0 : ℝ),
          ∑ m ∈ Finset.range N, a m * (K u * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))))
        atTop (nhds (∫ u in Set.Ioi (0 : ℝ), K u * p u)) := by
      refine tendsto_integral_of_dominated_convergence (fun u => K u * B u)
        (fun N => (integrable_finset_sum _ fun m _ => (hInt_m m).1).aestronglyMeasurable)
        hInt_KB
        (fun N => ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      · have hsum_u := (hasSum_pollard_density α hα0 hα1 μ hμ u hu).1
        have hsum_u' : Summable (fun m : ℕ => |a m| * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))) := by
          refine hsum_u.congr fun m => ?_
          dsimp [a]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _)]
        calc
          ‖∑ m ∈ Finset.range N, a m * (K u * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)))‖
              ≤ ∑ m ∈ Finset.range N, ‖a m * (K u * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)))‖ :=
                norm_sum_le _ _
          _ = K u * ∑ m ∈ Finset.range N, |a m| * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK_nonneg u hu),
                  abs_of_pos (Real.rpow_pos_of_pos hu _)]
                ring
          _ ≤ K u * B u := mul_le_mul_of_nonneg_left
                (hsum_u'.sum_le_tsum (Finset.range N) fun m _ =>
                  mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hu.le _))
                (hK_nonneg u hu)
      · have hpol := (hasSum_pollard_density α hα0 hα1 μ hμ u hu).2.tendsto_sum_nat
        have hrew : ∀ N : ℕ,
            ∑ m ∈ Finset.range N, a m * (K u * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))) =
            K u * ∑ m ∈ Finset.range N, a m * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)) := by
          intro N; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        simp_rw [hrew]
        exact hpol.const_mul (K u)
    rw [hdiff_vol] at htend_vol
    refine htend_vol.congr fun N => ?_
    rw [integral_finset_sum _ fun m _ => (hInt_m m).1]
    exact Finset.sum_congr rfl fun m _ => (hInt_m m).2
  exact ⟨hsum_all, hhasSum_all⟩

end FractionalTorusHeatTrace

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∀ α : ℝ, 0 < α → α < 1 →
      (∀ z : ℝ, Summable (fun m : ℕ => FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α (m + 1) * z ^ (m + 1))) ∧
      (∀ t : ℝ, 0 < t →
        HasSum (fun m : ℕ => FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1))
          (FractionalTorusHeatTrace.fractionalHeatTrace Λ α t - FractionalTorusHeatTrace.weylLeadingTerm d Λ α t)) := by
  exact FractionalTorusHeatTrace.epstein_zeta_entire_regime_proof d hd Λ
