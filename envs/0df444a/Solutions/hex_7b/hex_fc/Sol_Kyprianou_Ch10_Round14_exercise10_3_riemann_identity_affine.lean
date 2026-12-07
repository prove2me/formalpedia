-- Prove2me | solution 1 for Kyprianou.Ch10.Round14.exercise10_3_riemann_identity_affine
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T00:17:11.328897+00:00
-- url     : https://prove2.me/submissions/d182b9a6-7418-483a-9a9b-73426dbefdfa

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
-- CARD-PREAMBLE-END
namespace Kyprianou.Ch10.Round14.StreamC

open Kyprianou.Ch10.StageDExercises

/-- The cumulant of a jump-free, killing-free mechanism is affine plus quadratic:
`psi s = -(drift) * s + (variance) * s ^ 2 / 2`.  The compensated jump integral
of the cumulant vanishes identically because the jump measure is the zero
measure. -/
theorem psi_affine (T : Mechanism.Parameters) (hj : T.jumps = (0 : Measure ℝ≥0))
    (hk : T.killing = 0) (s : ℝ) (hs : 0 ≤ s) :
    Mechanism.psi T (Real.toNNReal s) =
      -(T.drift) * s + (T.gaussianVariance : ℝ) * s ^ 2 / 2 := by
  have hk' : (T.killing : ℝ) = 0 := by
    rw [hk]
    exact NNReal.coe_zero
  have hcast : (Real.toNNReal s : ℝ) = s := by
    simp [Real.toNNReal_of_nonneg hs]
  unfold Mechanism.psi
  rw [hk', hcast, hj]
  simp only [MeasureTheory.integral_zero_measure, neg_zero]
  ring

/-- The O(s^2) interface at zero, verified on the affine class: with
`rho = -(drift)` the cumulant satisfies `psi s - rho * s = (variance) * s ^ 2 / 2`,
so the second-order quotient is the constant `variance / 2`. -/
theorem psi_affine_second_order (T : Mechanism.Parameters)
    (hj : T.jumps = (0 : Measure ℝ≥0)) (hk : T.killing = 0)
    (rho : ℝ) (hrho : rho = -(T.drift)) (s : ℝ) (hs : 0 < s) :
    (Mechanism.psi T (Real.toNNReal s) - rho * s) / (s ^ 2) = (T.gaussianVariance : ℝ) / 2 := by
  have hpsi := psi_affine T hj hk s (le_of_lt hs)
  rw [hpsi, ← hrho]
  rw [div_eq_iff (ne_of_gt (sq_pos_of_pos hs))]
  ring

/-- The Lebesgue integral of a real constant over `(0, theta]` is `c * theta`. -/
theorem constant_integral_Ioc (θ : ℝ) (hθ : 0 < θ) (c : ℝ) :
    (∫ s in Set.Ioc (0 : ℝ) θ, c ∂ (volume : Measure ℝ)) = c * θ := by
  haveI : IsFiniteMeasure (Measure.restrict (volume : Measure ℝ) (Set.Ioc (0 : ℝ) θ)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  rw [MeasureTheory.integral_const]
  rw [MeasureTheory.measureReal_restrict_apply_univ, MeasureTheory.measureReal_def,
    Real.volume_Ioc]
  have hto : (ENNReal.ofReal (θ - 0)).toReal = θ := by
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_lt hθ))]
    ring
  rw [hto, smul_eq_mul]
  ring

/-- The Riemann identity of Exercise 10.3(iii)(i) on the affine class: the
integrand of the book is the constant `variance / 2` on `(0, theta]`, so the
integral is `variance * theta / 2`. -/
theorem riemann_identity_affine (T : Mechanism.Parameters)
    (hj : T.jumps = (0 : Measure ℝ≥0)) (hk : T.killing = 0)
    (rho : ℝ) (hrho : rho = -(T.drift)) (θ : ℝ) (hθ : 0 < θ) :
    (∫ s in Set.Ioc (0 : ℝ) θ,
      (Mechanism.psi T (Real.toNNReal s) - rho * s) / (s ^ 2) ∂ (volume : Measure ℝ))
      = (T.gaussianVariance : ℝ) * θ / 2 := by
  have hcongr :
      (∫ s in Set.Ioc (0 : ℝ) θ,
        (Mechanism.psi T (Real.toNNReal s) - rho * s) / (s ^ 2) ∂ (volume : Measure ℝ))
        = (∫ s in Set.Ioc (0 : ℝ) θ, (T.gaussianVariance : ℝ) / 2 ∂ (volume : Measure ℝ)) := by
    exact MeasureTheory.integral_congr_ae
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
        (fun s hs => Kyprianou.Ch10.Round14.StreamC.psi_affine_second_order T hj hk rho hrho s hs.1))
  rw [hcongr]
  rw [constant_integral_Ioc θ hθ ((T.gaussianVariance : ℝ) / 2)]
  ring

/-- The exact value of the near-zero integrand of the book's equivalence on the
affine class: for `s > 0` it is `variance / (2 * rho * (rho + variance * s / 2))`,
which is bounded as `s` tends to zero. -/
theorem near_zero_integrand_affine (T : Mechanism.Parameters)
    (hj : T.jumps = (0 : Measure ℝ≥0)) (hk : T.killing = 0)
    (rho : ℝ) (hrho : rho = -(T.drift)) (hρ : 0 < rho) (s : ℝ) (hs : 0 < s) :
    1 / (rho * s) - 1 / Mechanism.psi T (Real.toNNReal s) =
      (T.gaussianVariance : ℝ) / (2 * rho * (rho + (T.gaussianVariance : ℝ) * s / 2)) := by
  have hgv : 0 ≤ (T.gaussianVariance : ℝ) := (T.gaussianVariance).coe_nonneg
  have hgs : 0 ≤ (T.gaussianVariance : ℝ) * s := mul_nonneg hgv (le_of_lt hs)
  have hhalf : 0 ≤ (T.gaussianVariance : ℝ) * s / 2 := by linarith
  have hpos : 0 < rho + (T.gaussianVariance : ℝ) * s / 2 := by linarith
  have hpsi := psi_affine T hj hk s (le_of_lt hs)
  have hfac : rho * s + (T.gaussianVariance : ℝ) * s ^ 2 / 2
      = s * (rho + (T.gaussianVariance : ℝ) * s / 2) := by
    ring
  rw [hpsi, ← hrho, hfac]
  have hne1 : rho * s ≠ 0 := mul_ne_zero hρ.ne' hs.ne'
  have hne2 : s * (rho + (T.gaussianVariance : ℝ) * s / 2) ≠ 0 :=
    mul_ne_zero hs.ne' (ne_of_gt hpos)
  have hne3 : 2 * rho * (rho + (T.gaussianVariance : ℝ) * s / 2) ≠ 0 :=
    mul_ne_zero (by positivity) (ne_of_gt hpos)
  field_simp [hs.ne', hne1, hne2, hne3]
  ring

/-- The near-zero integrand of the book's equivalence is bounded on the affine
class by the constant `variance / (2 * rho * rho)` for positive `s`. -/
theorem near_zero_integrand_le (T : Mechanism.Parameters)
    (hj : T.jumps = (0 : Measure ℝ≥0)) (hk : T.killing = 0)
    (rho : ℝ) (hrho : rho = -(T.drift)) (hρ : 0 < rho) (s : ℝ) (hs : 0 < s) :
    1 / (rho * s) - 1 / Mechanism.psi T (Real.toNNReal s)
      ≤ (T.gaussianVariance : ℝ) / (2 * rho * rho) := by
  rw [near_zero_integrand_affine T hj hk rho hrho hρ s hs]
  have hgv : 0 ≤ (T.gaussianVariance : ℝ) := (T.gaussianVariance).coe_nonneg
  have hgs : 0 ≤ (T.gaussianVariance : ℝ) * s := mul_nonneg hgv (le_of_lt hs)
  have hhalf : 0 ≤ (T.gaussianVariance : ℝ) * s / 2 := by linarith
  have hpos : 0 < rho + (T.gaussianVariance : ℝ) * s / 2 := by linarith
  have h2rho : 0 < 2 * rho := by
    have : 0 < rho := hρ
    positivity
  have hB : 0 < 2 * rho * (rho + (T.gaussianVariance : ℝ) * s / 2) := mul_pos h2rho hpos
  have hD : 0 < 2 * rho * rho := mul_pos h2rho hρ
  rw [le_div_iff₀ hD, div_mul_eq_mul_div, div_le_iff₀ hB]
  have hmul : 0 ≤ (T.gaussianVariance : ℝ) * (2 * rho) := mul_nonneg hgv (le_of_lt h2rho)
  calc (T.gaussianVariance : ℝ) * (2 * rho * rho)
      = (T.gaussianVariance : ℝ) * (2 * rho) * rho := by ring
    _ ≤ (T.gaussianVariance : ℝ) * (2 * rho) * (rho + (T.gaussianVariance : ℝ) * s / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hmul
    _ = (T.gaussianVariance : ℝ) * (2 * rho * (rho + (T.gaussianVariance : ℝ) * s / 2)) := by ring

/-- On the jump-free affine class the x-log-x moment of the jump measure is
trivially finite, so `FiniteXLogX T` holds for every mechanism of that class. -/
theorem finite_x_log_x_affine (T : Mechanism.Parameters) (hj : T.jumps = (0 : Measure ℝ≥0)) :
    FiniteXLogX T := by
  unfold FiniteXLogX
  have hz : Measure.restrict T.jumps (Set.Ioi (1 : Time)) = (0 : Measure ℝ≥0) := by
    rw [hj]
    exact Measure.restrict_eq_zero.mpr (by simp)
  rw [hz, MeasureTheory.lintegral_zero_measure]
  exact ENNReal.zero_lt_top

/-- The machine-checkable form of the campaign finding: on the affine class the
right-hand side of the equivalence of Exercise 10.3(iii)(ii) is a near-zero
condition, so the near-zero integral is finite for every positive `epsilon`,
whatever the x-log-x moment says. -/
theorem near_zero_integral_lt_top (T : Mechanism.Parameters)
    (hj : T.jumps = (0 : Measure ℝ≥0)) (hk : T.killing = 0)
    (rho : ℝ) (hrho : rho = -(T.drift)) (hρ : 0 < rho) (ε : Time) (hε : 0 < ε) :
    (∫⁻ s in Set.Ioc (0 : ℝ) (ε : ℝ),
      ENNReal.ofReal (1 / (rho * s) - 1 / Mechanism.psi T (Real.toNNReal s))
      ∂ (volume : Measure ℝ)) < ⊤ := by
  have hglob : ∀ s : ℝ,
      ENNReal.ofReal (1 / (rho * s) - 1 / Mechanism.psi T (Real.toNNReal s))
        ≤ ENNReal.ofReal ((T.gaussianVariance : ℝ) / (2 * rho * rho)) := by
    intro s
    by_cases hspos : 0 < s
    · exact ENNReal.ofReal_mono (near_zero_integrand_le T hj hk rho hrho hρ s hspos)
    · have hsnonpos : s ≤ 0 := le_of_not_gt hspos
      have hto0 : Real.toNNReal s = 0 := Real.toNNReal_of_nonpos hsnonpos
      have hzero : Mechanism.psi T (0 : ℝ≥0) = 0 := by
        have hz := psi_affine T hj hk 0 (by norm_num)
        have hz' : Mechanism.psi T (Real.toNNReal 0) = 0 := by
          rw [hz]
          ring
        rwa [Real.toNNReal_of_nonneg (by norm_num)] at hz'
      have hpsi0 : Mechanism.psi T (Real.toNNReal s) = 0 := by
        rw [hto0]
        exact hzero
      have hne : 1 / (rho * s) - 1 / Mechanism.psi T (Real.toNNReal s) = 1 / (rho * s) := by
        rw [hpsi0, div_zero, sub_zero]
      rw [hne]
      have hrhos : rho * s ≤ 0 := by
        nlinarith [hρ, hsnonpos]
      have hC : 0 ≤ (T.gaussianVariance : ℝ) / (2 * rho * rho) := by positivity
      have hle : 1 / (rho * s) ≤ (T.gaussianVariance : ℝ) / (2 * rho * rho) := by
        by_cases hz : rho * s = 0
        · rw [hz, div_zero]
          exact hC
        · have hlt : rho * s < 0 := by
            rcases lt_or_gt_of_ne hz with h | h
            · exact h
            · exact (not_lt_of_ge hrhos h).elim
          have hneg : 1 / (rho * s) < 0 := div_neg_of_pos_of_neg (by norm_num) hlt
          linarith
      exact ENNReal.ofReal_mono hle
  have hlin :
      (∫⁻ s in Set.Ioc (0 : ℝ) (ε : ℝ),
        ENNReal.ofReal (1 / (rho * s) - 1 / Mechanism.psi T (Real.toNNReal s))
        ∂ (volume : Measure ℝ))
        ≤ ∫⁻ s in Set.Ioc (0 : ℝ) (ε : ℝ),
          ENNReal.ofReal ((T.gaussianVariance : ℝ) / (2 * rho * rho)) ∂ (volume : Measure ℝ) :=
    MeasureTheory.lintegral_mono hglob
  have hconst :
      (∫⁻ s in Set.Ioc (0 : ℝ) (ε : ℝ),
        ENNReal.ofReal ((T.gaussianVariance : ℝ) / (2 * rho * rho)) ∂ (volume : Measure ℝ))
        = ENNReal.ofReal ((T.gaussianVariance : ℝ) / (2 * rho * rho))
          * ENNReal.ofReal ((ε : ℝ) - 0) := by
    rw [MeasureTheory.lintegral_const]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  rw [hconst] at hlin
  exact lt_of_le_of_lt hlin
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

end Kyprianou.Ch10.Round14.StreamC

/-- The Riemann identity of Kyprianou (2006), Chapter 10, Exercise 10.3(iii),
proved outright on the jump-free affine class, together with the
machine-checkable form of the campaign finding that the right-hand side of the
equivalence in (ii) is a near-zero condition and therefore holds for every
mechanism of that class.

On the affine class the cumulant is `psi s = rho * s + (variance) * s ^ 2 / 2`
with `rho = -(drift)`, so `psi s - rho * s` is exactly of order `s ^ 2`: the
second-order quotient of (i) is the constant `variance / 2`, the Riemann
integral over `(0, theta]` is `variance * theta / 2`, and the jump term
vanishes because the jump measure is the zero measure.  The near-zero
integrand of (ii) is `variance / (2 * rho * (rho + variance * s / 2))`, which
is bounded for `s > 0`; hence the near-zero integral is finite for every
positive `epsilon`, independently of the x-log-x moment. -/
theorem solution
    (T : Mechanism.Parameters) (hj : T.jumps = (0 : Measure ℝ≥0)) (hk : T.killing = 0)
    (rho : ℝ) (hrho : rho = -(T.drift)) :
    (∀ (θ : Time) (hθ : 0 < θ),
      let I : ℝ :=
        ∫ s in Set.Ioc (0 : ℝ) (θ : ℝ),
          (Mechanism.psi T (Real.toNNReal s) - rho * s) / (s ^ 2) ∂ (volume : Measure ℝ)
      0 ≤ I ∧
      I = (T.gaussianVariance : ℝ) * (θ : ℝ) / 2 +
        ∫ z : Time, (z : ℝ) *
          (∫ lambda in Set.Ioc (0 : ℝ) ((θ : ℝ) * (z : ℝ)),
            (Real.exp (-lambda) - 1 + lambda) / (lambda ^ 2) ∂ (volume : Measure ℝ))
          ∂ T.jumps) ∧
    (0 < rho →
      ((∀ (ε : Time) (hε : 0 < ε),
          (∫⁻ s in Set.Ioc (0 : ℝ) (ε : ℝ),
            ENNReal.ofReal (1 / (rho * s) - 1 / Mechanism.psi T (Real.toNNReal s))
              ∂ (volume : Measure ℝ)) < ⊤) ∧
       (Kyprianou.Ch10.StageDExercises.FiniteXLogX T ↔
         ∃ ε : Time, 0 < ε ∧
           (∫⁻ s in Set.Ioc (0 : ℝ) (ε : ℝ),
             ENNReal.ofReal (1 / (rho * s) - 1 / Mechanism.psi T (Real.toNNReal s))
               ∂ (volume : Measure ℝ)) < ⊤))) := by
  constructor
  · intro θ hθ
    show 0 ≤ (∫ s in Set.Ioc (0 : ℝ) (θ : ℝ),
          (Mechanism.psi T (Real.toNNReal s) - rho * s) / (s ^ 2) ∂ (volume : Measure ℝ)) ∧
      (∫ s in Set.Ioc (0 : ℝ) (θ : ℝ),
          (Mechanism.psi T (Real.toNNReal s) - rho * s) / (s ^ 2) ∂ (volume : Measure ℝ)) =
        (T.gaussianVariance : ℝ) * (θ : ℝ) / 2 +
          ∫ z : Time, (z : ℝ) *
            (∫ lambda in Set.Ioc (0 : ℝ) ((θ : ℝ) * (z : ℝ)),
              (Real.exp (-lambda) - 1 + lambda) / (lambda ^ 2) ∂ (volume : Measure ℝ))
            ∂ T.jumps
    have hθ' : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
    constructor
    · rw [Kyprianou.Ch10.Round14.StreamC.riemann_identity_affine T hj hk rho hrho (θ : ℝ) hθ']
      have hgv : 0 ≤ (T.gaussianVariance : ℝ) := (T.gaussianVariance).coe_nonneg
      have hθ'' : (0 : ℝ) ≤ (θ : ℝ) := le_of_lt hθ'
      positivity
    · rw [Kyprianou.Ch10.Round14.StreamC.riemann_identity_affine T hj hk rho hrho (θ : ℝ) hθ']
      have hjump : (∫ z : Time, (z : ℝ) *
            (∫ lambda in Set.Ioc (0 : ℝ) ((θ : ℝ) * (z : ℝ)),
              (Real.exp (-lambda) - 1 + lambda) / (lambda ^ 2) ∂ (volume : Measure ℝ))
            ∂ T.jumps) = 0 := by
        rw [hj]
        simp
      rw [hjump]
      ring
  · intro hρ
    constructor
    · intro ε hε
      exact Kyprianou.Ch10.Round14.StreamC.near_zero_integral_lt_top T hj hk rho hrho hρ ε hε
    · constructor
      · intro hx
        refine ⟨1, by norm_num, ?_⟩
        exact Kyprianou.Ch10.Round14.StreamC.near_zero_integral_lt_top
          T hj hk rho hrho hρ 1 (by norm_num)
      · intro hex
        exact Kyprianou.Ch10.Round14.StreamC.finite_x_log_x_affine T hj
