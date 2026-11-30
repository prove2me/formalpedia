-- Prove2me | solution 1 for CompOpacity.Disclosure.mNC_antitone
-- status  : ACCEPTED   (prove)
-- author  : @tianyipeng
-- created : 2026-11-01T15:52:14.660231+00:00
-- url     : https://prove2.me/submissions/c9e3baa9-71df-4e3f-b6f0-bbd78832b8d0

import Mathlib
import Definitions.hex_39.hex_2f.Def_CompOpacity_Disclosure_Model


open MeasureTheory ProbabilityTheory

namespace COGauss

lemma pi_eq_vec (ν : Fin 2 → Measure ℝ) : Measure.pi ν = Measure.pi ![ν 0, ν 1] := by
  congr 1; funext i; fin_cases i <;> rfl

lemma mp2 (ν : Fin 2 → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving MeasurableEquiv.finTwoArrow (Measure.pi ν) ((ν 0).prod (ν 1)) := by
  rw [pi_eq_vec]; exact measurePreserving_finTwoArrow_vec _ _

/-- one-dim facts -/
lemma memLp_aff (μ : ℝ) (w : NNReal) (c u : ℝ) :
    MemLp (fun x : ℝ => c + u * x) 2 (gaussianReal μ w) :=
  (memLp_const c).add ((memLp_id_gaussianReal 2).const_mul u)

lemma int_aff (μ : ℝ) (w : NNReal) (c u : ℝ) :
    ∫ x, c + u * x ∂(gaussianReal μ w) = c + u * μ := by
  have hi : Integrable (fun x : ℝ => x) (gaussianReal μ w) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_add (integrable_const _) (hi.const_mul u), integral_const_mul]
  have := integral_id_gaussianReal (μ := μ) (v := w)
  simp [this]

lemma var_aff (μ : ℝ) (w : NNReal) (c u : ℝ) :
    Var[fun x : ℝ => c + u * x; gaussianReal μ w] = u ^ 2 * w := by
  rw [variance_const_add (by fun_prop), variance_const_mul]
  rw [show (fun x : ℝ => x) = id from rfl, variance_id_gaussianReal]

/-- pi over Fin 2 of gaussians -/
lemma memLp_pi (μ : Fin 2 → ℝ) (w : Fin 2 → NNReal) (c u0 u1 : ℝ) :
    MemLp (fun x : Fin 2 → ℝ => c + u0 * x 0 + u1 * x 1) 2
      (Measure.pi fun i => gaussianReal (μ i) (w i)) := by
  have h0 : MemLp (fun x : Fin 2 → ℝ => x 0) 2 (Measure.pi fun i => gaussianReal (μ i) (w i)) :=
    (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ 0)
  have h1 : MemLp (fun x : Fin 2 → ℝ => x 1) 2 (Measure.pi fun i => gaussianReal (μ i) (w i)) :=
    (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ 1)
  exact ((memLp_const c).add (h0.const_mul u0)).add (h1.const_mul u1)

lemma int_pi (μ : Fin 2 → ℝ) (w : Fin 2 → NNReal) (c u0 u1 : ℝ) :
    ∫ x : Fin 2 → ℝ, c + u0 * x 0 + u1 * x 1 ∂(Measure.pi fun i => gaussianReal (μ i) (w i))
      = c + u0 * μ 0 + u1 * μ 1 := by
  have hm := mp2 (fun i => gaussianReal (μ i) (w i))
  have e := hm.integral_comp' (g := fun p : ℝ × ℝ => (c + u0 * p.1) + (0 + u1 * p.2))
  have e2 : (fun x : Fin 2 → ℝ => c + u0 * x 0 + u1 * x 1)
      = fun x => (fun p : ℝ × ℝ => (c + u0 * p.1) + (0 + u1 * p.2))
          (MeasurableEquiv.finTwoArrow x) := by
    funext x; simp [MeasurableEquiv.finTwoArrow_apply]
  rw [e2, e]
  rw [integral_add ((memLp_aff _ _ c u0).integrable one_le_two |>.comp_fst _)
    ((memLp_aff _ _ 0 u1).integrable one_le_two |>.comp_snd _)]
  rw [integral_fun_fst (f := fun x => c + u0 * x), integral_fun_snd (f := fun x => 0 + u1 * x),
    int_aff, int_aff]
  simp

lemma var_pi (μ : Fin 2 → ℝ) (w : Fin 2 → NNReal) (c u0 u1 : ℝ) :
    Var[fun x : Fin 2 → ℝ => c + u0 * x 0 + u1 * x 1;
      Measure.pi fun i => gaussianReal (μ i) (w i)] = u0 ^ 2 * w 0 + u1 ^ 2 * w 1 := by
  have hm := mp2 (fun i => gaussianReal (μ i) (w i))
  have : (fun x : Fin 2 → ℝ => c + u0 * x 0 + u1 * x 1)
      = fun x => (fun p : ℝ × ℝ => (c + u0 * p.1) + (0 + u1 * p.2))
          (MeasurableEquiv.finTwoArrow x) := by
    funext x; simp [MeasurableEquiv.finTwoArrow_apply]
  rw [this, hm.variance_fun_comp (f := fun p : ℝ × ℝ => (c + u0 * p.1) + (0 + u1 * p.2)) (by fun_prop),
    variance_add_prod (memLp_aff _ _ c u0) (memLp_aff _ _ 0 u1), var_aff, var_aff]

end COGauss

namespace COGauss

/-- affine form on the model space -/
def aff (c u0 u1 v0 v1 : ℝ) (ω : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  c + u0 * ω.1 0 + u1 * ω.1 1 + v0 * ω.2 0 + v1 * ω.2 1

variable (μ1 μ2 : Fin 2 → ℝ) (w1 w2 : Fin 2 → NNReal)

noncomputable abbrev PM : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  (Measure.pi fun i => gaussianReal (μ1 i) (w1 i)).prod
    (Measure.pi fun i => gaussianReal (μ2 i) (w2 i))

lemma aff_split (c u0 u1 v0 v1 : ℝ) :
    aff c u0 u1 v0 v1 = fun ω => (fun x : Fin 2 → ℝ => c + u0 * x 0 + u1 * x 1) ω.1
      + (fun x : Fin 2 → ℝ => 0 + v0 * x 0 + v1 * x 1) ω.2 := by
  funext ω; simp [aff]; ring

lemma memLp_aff2 (c u0 u1 v0 v1 : ℝ) : MemLp (aff c u0 u1 v0 v1) 2 (PM μ1 μ2 w1 w2) := by
  rw [aff_split]
  exact ((memLp_pi μ1 w1 c u0 u1).comp_fst _).add ((memLp_pi μ2 w2 0 v0 v1).comp_snd _)

lemma int_aff2 (c u0 u1 v0 v1 : ℝ) :
    ∫ ω, aff c u0 u1 v0 v1 ω ∂(PM μ1 μ2 w1 w2) = c + u0 * μ1 0 + u1 * μ1 1 + v0 * μ2 0 + v1 * μ2 1 := by
  rw [aff_split, integral_add ((memLp_pi μ1 w1 c u0 u1).integrable one_le_two |>.comp_fst _)
    ((memLp_pi μ2 w2 0 v0 v1).integrable one_le_two |>.comp_snd _)]
  rw [integral_fun_fst (f := fun x : Fin 2 → ℝ => c + u0 * x 0 + u1 * x 1),
    integral_fun_snd (f := fun x : Fin 2 → ℝ => 0 + v0 * x 0 + v1 * x 1), int_pi, int_pi]
  simp only [probReal_univ]
  ring

lemma sq_aff2 (c u0 u1 v0 v1 : ℝ) :
    ∫ ω, aff c u0 u1 v0 v1 ω ^ 2 ∂(PM μ1 μ2 w1 w2) = (c + u0 * μ1 0 + u1 * μ1 1 + v0 * μ2 0 + v1 * μ2 1) ^ 2
      + (u0 ^ 2 * w1 0 + u1 ^ 2 * w1 1 + v0 ^ 2 * w2 0 + v1 ^ 2 * w2 1) := by
  have hv := variance_eq_sub (memLp_aff2 μ1 μ2 w1 w2 c u0 u1 v0 v1)
  have hv2 : Var[aff c u0 u1 v0 v1; PM μ1 μ2 w1 w2] = u0 ^ 2 * w1 0 + u1 ^ 2 * w1 1 + v0 ^ 2 * w2 0
      + v1 ^ 2 * w2 1 := by
    rw [aff_split, variance_add_prod (memLp_pi μ1 w1 c u0 u1) (memLp_pi μ2 w2 0 v0 v1),
      var_pi, var_pi]
    ring
  rw [hv2, int_aff2] at hv
  have : (∫ ω, aff c u0 u1 v0 v1 ω ^ 2 ∂(PM μ1 μ2 w1 w2)) = ∫ ω, (aff c u0 u1 v0 v1 ^ 2) ω ∂(PM μ1 μ2 w1 w2) := by
    rfl
  rw [this]
  linarith

lemma mul_aff2 (c u0 u1 v0 v1 c' u0' u1' v0' v1' : ℝ) :
    ∫ ω, aff c u0 u1 v0 v1 ω * aff c' u0' u1' v0' v1' ω ∂(PM μ1 μ2 w1 w2) =
      (c + u0 * μ1 0 + u1 * μ1 1 + v0 * μ2 0 + v1 * μ2 1)
        * (c' + u0' * μ1 0 + u1' * μ1 1 + v0' * μ2 0 + v1' * μ2 1)
      + (u0 * u0' * w1 0 + u1 * u1' * w1 1 + v0 * v0' * w2 0 + v1 * v1' * w2 1) := by
  have e : ∀ ω, aff c u0 u1 v0 v1 ω * aff c' u0' u1' v0' v1' ω =
      (1/4 : ℝ) * aff (c + c') (u0 + u0') (u1 + u1') (v0 + v0') (v1 + v1') ω ^ 2
      - (1/4 : ℝ) * aff (c - c') (u0 - u0') (u1 - u1') (v0 - v0') (v1 - v1') ω ^ 2 := by
    intro ω; simp only [aff]; ring
  simp_rw [e]
  rw [integral_sub ((memLp_aff2 μ1 μ2 w1 w2 _ _ _ _ _).integrable_sq.const_mul _)
    ((memLp_aff2 μ1 μ2 w1 w2 _ _ _ _ _).integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul, sq_aff2, sq_aff2]
  ring

end COGauss


open MeasureTheory ProbabilityTheory

namespace CompOpacity.Disclosure

/-- closed form of the expected payoff for any linear strategy -/
theorem fiPayoff_eq (a b q thetaBar cm : ℝ) (m : Fin 2 → ℝ) (s : LinStrat) (i : Fin 2)
    (hq : 0 < q) (hm : ∀ j, 0 ≤ m j) :
    fiPayoff a b q thetaBar cm m s i =
      (s.h i + thetaBar * (s.beta i + s.gamma i) - b * thetaBar * (s.omega i + s.lam i))
        * (thetaBar + (a - 1/2) * (s.h i + thetaBar * (s.beta i + s.gamma i)
            - b * thetaBar * (s.omega i + s.lam i)))
      + ((s.beta i + s.gamma i) * (1 + (a - 1/2) * (s.beta i + s.gamma i))
          + (a - 1/2) * b ^ 2 * (s.omega i + s.lam i) ^ 2) * q⁻¹
      + (a - 1/2) * (s.gamma i ^ 2 * (m i)⁻¹ + b ^ 2 * s.omega i ^ 2 * (m i.rev)⁻¹)
      - cm / 2 * m i ^ 2 := by
  have hq' : ((q⁻¹).toNNReal : ℝ) = q⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hq.le)
  have hm' : ∀ j, (((m j)⁻¹).toNNReal : ℝ) = (m j)⁻¹ :=
    fun j => Real.coe_toNNReal _ (inv_nonneg.2 (hm j))
  have hlaw : modelLaw q thetaBar m = COGauss.PM (fun _ => thetaBar) (fun _ => 0)
      (fun _ => (q⁻¹).toNNReal) (fun i => ((m i)⁻¹).toNNReal) := rfl
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  unfold fiPayoff
  rw [hlaw]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have e : ∀ ω : (Fin 2 → ℝ) × (Fin 2 → ℝ),
        ((ω.1 0 + a * aggK s b 0 ω.1 (ω.1 + ω.2)) * aggK s b 0 ω.1 (ω.1 + ω.2)
          - aggK s b 0 ω.1 (ω.1 + ω.2) ^ 2 / 2) =
        COGauss.aff (s.h 0) (s.beta 0 + s.gamma 0) (-b * (s.omega 0 + s.lam 0)) (s.gamma 0)
            (-b * s.omega 0) ω
          * COGauss.aff ((a - 1/2) * s.h 0) (1 + (a - 1/2) * (s.beta 0 + s.gamma 0))
            ((a - 1/2) * (-b * (s.omega 0 + s.lam 0))) ((a - 1/2) * s.gamma 0)
            ((a - 1/2) * (-b * s.omega 0)) ω := by
      intro ω; simp only [aggK, COGauss.aff, Pi.add_apply, r0, r1]; ring
    simp_rw [e]
    rw [COGauss.mul_aff2]
    simp only [hq', hm', r0, r1]
    ring
  · have e : ∀ ω : (Fin 2 → ℝ) × (Fin 2 → ℝ),
        ((ω.1 1 + a * aggK s b 1 ω.1 (ω.1 + ω.2)) * aggK s b 1 ω.1 (ω.1 + ω.2)
          - aggK s b 1 ω.1 (ω.1 + ω.2) ^ 2 / 2) =
        COGauss.aff (s.h 1) (-b * (s.omega 1 + s.lam 1)) (s.beta 1 + s.gamma 1)
            (-b * s.omega 1) (s.gamma 1) ω
          * COGauss.aff ((a - 1/2) * s.h 1) ((a - 1/2) * (-b * (s.omega 1 + s.lam 1)))
            (1 + (a - 1/2) * (s.beta 1 + s.gamma 1))
            ((a - 1/2) * (-b * s.omega 1)) ((a - 1/2) * s.gamma 1) ω := by
      intro ω; simp only [aggK, COGauss.aff, Pi.add_apply, r0, r1]; ring
    simp_rw [e]
    rw [COGauss.mul_aff2]
    simp only [hq', hm', r0, r1]
    ring

end CompOpacity.Disclosure


namespace CompOpacity.Disclosure

/-- coefficient equations of a linear equilibrium (general a b) -/
theorem linEq_coeff_eqs (a b q n thetaBar : ℝ) (m : Fin 2 → ℝ) (s : LinStrat)
    (H : IsLinEq a b q n thetaBar m s) (i : Fin 2) :
    let d := m i + n + q
    let d' := m i.rev + n + q
    let K := 1 + a * s.beta i + a * b ^ 2 * s.lam i.rev
    let K' := 1 + a * s.lam i + a * s.beta i.rev
    s.beta i = K * n / d ∧ b * s.lam i = b * K' * n / d' ∧
    s.gamma i = K * m i / d + a * s.gamma i + a * b ^ 2 * s.omega i.rev ∧
    b * s.omega i = b * K' * m i.rev / d' + a * b * s.omega i + a * b * s.gamma i.rev ∧
    s.h i = K * q * thetaBar / d - b * K' * q * thetaBar / d' + a * s.h i - a * b * s.h i.rev := by
  intro d d' K K'
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have c0 := H ![0,0] ![0,0] 0
    have c1 := H ![0,0] ![1,0] 0
    have c2 := H ![0,0] ![0,1] 0
    have c3 := H ![1,0] ![0,0] 0
    have c4 := H ![0,1] ![0,0] 0
    simp [invest, expK, postMean, r0, r1] at c0 c1 c2 c3 c4
    simp only [d, d', K, K', r0, r1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linear_combination c1 - c0
    · linear_combination c0 - c2
    · linear_combination c3 - c0
    · linear_combination c0 - c4
    · linear_combination c0
  · have c0 := H ![0,0] ![0,0] 1
    have c1 := H ![0,0] ![0,1] 1
    have c2 := H ![0,0] ![1,0] 1
    have c3 := H ![0,1] ![0,0] 1
    have c4 := H ![1,0] ![0,0] 1
    simp [invest, expK, postMean, r0, r1] at c0 c1 c2 c3 c4
    simp only [d, d', K, K', r0, r1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linear_combination c1 - c0
    · linear_combination c0 - c2
    · linear_combination c3 - c0
    · linear_combination c0 - c4
    · linear_combination c0

theorem linEq_of_coeff_eqs (a b q n thetaBar : ℝ) (m : Fin 2 → ℝ) (s : LinStrat)
    (H : ∀ i : Fin 2,
    s.beta i = (1 + a * s.beta i + a * b ^ 2 * s.lam i.rev) * n / (m i + n + q) ∧
    b * s.lam i = b * (1 + a * s.lam i + a * s.beta i.rev) * n / (m i.rev + n + q) ∧
    s.gamma i = (1 + a * s.beta i + a * b ^ 2 * s.lam i.rev) * m i / (m i + n + q)
      + a * s.gamma i + a * b ^ 2 * s.omega i.rev ∧
    b * s.omega i = b * (1 + a * s.lam i + a * s.beta i.rev) * m i.rev / (m i.rev + n + q)
      + a * b * s.omega i + a * b * s.gamma i.rev ∧
    s.h i = (1 + a * s.beta i + a * b ^ 2 * s.lam i.rev) * q * thetaBar / (m i + n + q)
      - b * (1 + a * s.lam i + a * s.beta i.rev) * q * thetaBar / (m i.rev + n + q)
      + a * s.h i - a * b * s.h i.rev) :
    IsLinEq a b q n thetaBar m s := by
  intro z x i
  obtain ⟨e1, e2, e3, e4, e5⟩ := H i
  simp only [invest, expK, postMean]
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · simp only [r0, r1] at *
    linear_combination (x 0) * e1 - (x 1) * e2 + (z 0) * e3 - (z 1) * e4 + e5
  · simp only [r0, r1] at *
    linear_combination (x 1) * e1 - (x 0) * e2 + (z 1) * e3 - (z 0) * e4 + e5

theorem linEq1_unique (a q n thetaBar : ℝ) (m : Fin 2 → ℝ) (s : LinStrat)
    (ha0 : 0 ≤ a) (ha : a < 1 / 2) (hq : 0 < q) (hn : 0 < n) (hm : ∀ j, 0 ≤ m j)
    (H : IsLinEq a 1 q n thetaBar m s) (i : Fin 2) :
    s.beta i = n / (q + m i + (1 - 2 * a) * n) ∧
    s.lam i.rev = n / (q + m i + (1 - 2 * a) * n) ∧
    s.gamma i = m i / ((1 - 2 * a) * (q + m i + (1 - 2 * a) * n)) ∧
    s.omega i.rev = m i / ((1 - 2 * a) * (q + m i + (1 - 2 * a) * n)) ∧
    s.h i = q * thetaBar / (1 - 2 * a) *
      (1 / (q + m i + (1 - 2 * a) * n) - 1 / (q + m i.rev + (1 - 2 * a) * n)) := by
  have A := linEq_coeff_eqs a 1 q n thetaBar m s H i
  have B := linEq_coeff_eqs a 1 q n thetaBar m s H i.rev
  simp only [Fin.rev_rev, one_pow, mul_one, one_mul] at A B
  obtain ⟨a1, a2, a3, a4, a5⟩ := A
  obtain ⟨b1, b2, b3, b4, b5⟩ := B
  have hd : 0 < m i + n + q := by linarith [hm i]
  have hd' : 0 < m i.rev + n + q := by linarith [hm i.rev]
  have hw : 0 < 1 - 2 * a := by linarith
  have hE : 0 < q + m i + (1 - 2 * a) * n := by nlinarith [hm i]
  have hE' : 0 < q + m i.rev + (1 - 2 * a) * n := by nlinarith [hm i.rev]
  have hE0 : q + m i + (1 - 2 * a) * n ≠ 0 := hE.ne'
  have hE0' : q + m i.rev + (1 - 2 * a) * n ≠ 0 := hE'.ne'
  have hd0 : m i + n + q ≠ 0 := hd.ne'
  have hd0' : m i.rev + n + q ≠ 0 := hd'.ne'
  have kk : ∀ t : ℝ, 0 ≤ t → (1 + 2 * a * (n / (q + t + (1 - 2 * a) * n))) / (t + n + q)
        = 1 / (q + t + (1 - 2 * a) * n) := by
    intro t ht
    have h1 : q + t + (1 - 2 * a) * n ≠ 0 := by nlinarith
    have h2 : t + n + q ≠ 0 := by linarith
    field_simp; ring
  -- beta / lambda
  have hbl : s.beta i = s.lam i.rev := by linear_combination a1 - b2
  have hbl' : s.beta i.rev = s.lam i := by linear_combination b1 - a2
  have hβ : s.beta i = n / (q + m i + (1 - 2 * a) * n) := by
    rw [eq_div_iff hE.ne']
    rw [← hbl] at a1
    field_simp at a1
    linear_combination a1
  have hβ' : s.beta i.rev = n / (q + m i.rev + (1 - 2 * a) * n) := by
    rw [eq_div_iff hE'.ne']
    rw [← hbl'] at b1
    field_simp at b1
    linear_combination b1
  -- gamma / omega
  have hgo : s.gamma i = s.omega i.rev := by
    rw [← hbl] at a3 b4
    linear_combination a3 - b4
  have hγ : s.gamma i = m i / ((1 - 2 * a) * (q + m i + (1 - 2 * a) * n)) := by
    have k1 : s.gamma i * (1 - 2 * a) = (1 + 2 * a * s.beta i) * m i / (m i + n + q) := by
      rw [← hbl, ← hgo] at a3; linear_combination a3
    rw [hβ] at k1
    have k2 := kk (m i) (hm i)
    rw [mul_div_right_comm, k2] at k1
    rw [eq_div_iff (by positivity)]
    field_simp at k1
    linear_combination k1
  have hgo' : s.gamma i.rev = s.omega i := by
    rw [← hbl'] at b3 a4
    linear_combination b3 - a4
  have hγ' : s.gamma i.rev = m i.rev / ((1 - 2 * a) * (q + m i.rev + (1 - 2 * a) * n)) := by
    have k1 : s.gamma i.rev * (1 - 2 * a) = (1 + 2 * a * s.beta i.rev) * m i.rev / (m i.rev + n + q) := by
      rw [← hbl', ← hgo'] at b3; linear_combination b3
    rw [hβ'] at k1
    have k2 := kk (m i.rev) (hm i.rev)
    rw [mul_div_right_comm, k2] at k1
    rw [eq_div_iff (by positivity)]
    field_simp at k1
    linear_combination k1
  refine ⟨hβ, hbl ▸ hβ, hγ, hgo ▸ hγ, ?_⟩
  have a5' : s.h i * (1 - a) + a * s.h i.rev = q * thetaBar *
      (1 / (q + m i + (1 - 2 * a) * n) - 1 / (q + m i.rev + (1 - 2 * a) * n)) := by
    rw [← hbl, ← hbl', hβ, hβ'] at a5
    rw [← kk (m i) (hm i), ← kk (m i.rev) (hm i.rev)]
    linear_combination a5
  have b5' : s.h i.rev * (1 - a) + a * s.h i = q * thetaBar *
      (1 / (q + m i.rev + (1 - 2 * a) * n) - 1 / (q + m i + (1 - 2 * a) * n)) := by
    rw [← hbl, ← hbl', hβ, hβ'] at b5
    rw [← kk (m i) (hm i), ← kk (m i.rev) (hm i.rev)]
    linear_combination b5
  have hw0 : 1 - 2 * a ≠ 0 := hw.ne'
  have : s.h i * (1 - 2 * a) = q * thetaBar *
      (1 / (q + m i + (1 - 2 * a) * n) - 1 / (q + m i.rev + (1 - 2 * a) * n)) := by
    linear_combination (1 - a) * a5' - a * b5'
  rw [div_mul_eq_mul_div, ← this]; field_simp

/-- explicit equilibrium at b = 1 -/
noncomputable def sS (a q n thetaBar : ℝ) (m : Fin 2 → ℝ) : LinStrat where
  beta := fun i => n / (q + m i + (1 - 2 * a) * n)
  lam := fun i => n / (q + m i.rev + (1 - 2 * a) * n)
  gamma := fun i => m i / ((1 - 2 * a) * (q + m i + (1 - 2 * a) * n))
  omega := fun i => m i.rev / ((1 - 2 * a) * (q + m i.rev + (1 - 2 * a) * n))
  h := fun i => q * thetaBar / (1 - 2 * a) *
      (1 / (q + m i + (1 - 2 * a) * n) - 1 / (q + m i.rev + (1 - 2 * a) * n))

theorem sS_isLinEq (a q n thetaBar : ℝ) (m : Fin 2 → ℝ)
    (ha0 : 0 ≤ a) (ha : a < 1 / 2) (hq : 0 < q) (hn : 0 < n) (hm : ∀ j, 0 ≤ m j) :
    IsLinEq a 1 q n thetaBar m (sS a q n thetaBar m) := by
  apply linEq_of_coeff_eqs
  intro i
  have hw : 0 < 1 - 2 * a := by linarith
  have hE : q + m i + (1 - 2 * a) * n ≠ 0 := by nlinarith [hm i]
  have hE' : q + m i.rev + (1 - 2 * a) * n ≠ 0 := by nlinarith [hm i.rev]
  have hd0 : m i + n + q ≠ 0 := by linarith [hm i]
  have hd0' : m i.rev + n + q ≠ 0 := by linarith [hm i.rev]
  have hw0 : 1 - 2 * a ≠ 0 := hw.ne'
  have x1 : m i + n - n * a * 2 + q ≠ 0 := by contrapose! hE; linear_combination hE
  have x2 : m i.rev + n - n * a * 2 + q ≠ 0 := by contrapose! hE'; linear_combination hE'
  simp only [sS, Fin.rev_rev, one_pow, mul_one, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring_nf <;> field_simp <;> ring

/-- explicit equilibrium at b = 0 -/
noncomputable def sNC (a q n thetaBar : ℝ) (m : Fin 2 → ℝ) : LinStrat where
  beta := fun i => n / (q + m i + (1 - a) * n)
  lam := fun _ => 0
  gamma := fun i => m i / ((1 - a) * (q + m i + (1 - a) * n))
  omega := fun _ => 0
  h := fun i => q * thetaBar / ((1 - a) * (q + m i + (1 - a) * n))

theorem sNC_isLinEq (a q n thetaBar : ℝ) (m : Fin 2 → ℝ)
    (ha0 : 0 ≤ a) (ha : a < 1) (hq : 0 < q) (hn : 0 < n) (hm : ∀ j, 0 ≤ m j) :
    IsLinEq a 0 q n thetaBar m (sNC a q n thetaBar m) := by
  apply linEq_of_coeff_eqs
  intro i
  have hw : 0 < 1 - a := by linarith
  have hE : q + m i + (1 - a) * n ≠ 0 := by nlinarith [hm i]
  have hd0 : m i + n + q ≠ 0 := by linarith [hm i]
  have hw0 : 1 - a ≠ 0 := hw.ne'
  have x1 : m i + n - n * a + q ≠ 0 := by contrapose! hE; linear_combination hE
  simp only [sNC]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring_nf <;> field_simp <;> ring

theorem linEq0_unique (a q n thetaBar : ℝ) (m : Fin 2 → ℝ) (s : LinStrat)
    (ha0 : 0 ≤ a) (ha : a < 1) (hq : 0 < q) (hn : 0 < n) (hm : ∀ j, 0 ≤ m j)
    (H : IsLinEq a 0 q n thetaBar m s) (i : Fin 2) :
    s.beta i = n / (q + m i + (1 - a) * n) ∧
    s.gamma i = m i / ((1 - a) * (q + m i + (1 - a) * n)) ∧
    s.h i = q * thetaBar / ((1 - a) * (q + m i + (1 - a) * n)) := by
  obtain ⟨a1, -, a3, -, a5⟩ := linEq_coeff_eqs a 0 q n thetaBar m s H i
  simp only [zero_mul, mul_zero, add_zero, sub_zero, zero_pow two_ne_zero, zero_div] at a1 a3 a5
  have hw : 0 < 1 - a := by linarith
  have hE : q + m i + (1 - a) * n ≠ 0 := by nlinarith [hm i]
  have hd0 : m i + n + q ≠ 0 := by linarith [hm i]
  have hw0 : 1 - a ≠ 0 := hw.ne'
  have x1 : m i + n - n * a + q ≠ 0 := by contrapose! hE; linear_combination hE
  have hβ : s.beta i = n / (q + m i + (1 - a) * n) := by
    rw [eq_div_iff hE]; field_simp at a1; linear_combination a1
  have kk : (1 + a * s.beta i) / (m i + n + q) = 1 / (q + m i + (1 - a) * n) := by
    rw [hβ, div_eq_div_iff hd0 hE, add_mul, mul_assoc, div_mul_cancel₀ _ hE]; ring
  refine ⟨hβ, ?_, ?_⟩
  · have : s.gamma i * (1 - a) = (1 + a * s.beta i) / (m i + n + q) * m i := by
      linear_combination a3
    rw [kk] at this
    rw [eq_div_iff (by positivity)]; field_simp at this; linear_combination this
  · have : s.h i * (1 - a) = (1 + a * s.beta i) / (m i + n + q) * (q * thetaBar) := by
      linear_combination a5
    rw [kk] at this
    rw [eq_div_iff (by positivity)]; field_simp at this; linear_combination this

/-- explicit equilibrium at a = 0 -/
noncomputable def sZ (b q n thetaBar : ℝ) (m : Fin 2 → ℝ) : LinStrat where
  beta := fun i => n / (m i + n + q)
  lam := fun i => n / (m i.rev + n + q)
  gamma := fun i => m i / (m i + n + q)
  omega := fun i => m i.rev / (m i.rev + n + q)
  h := fun i => q * thetaBar / (m i + n + q) - b * (q * thetaBar / (m i.rev + n + q))

theorem sZ_isLinEq (b q n thetaBar : ℝ) (m : Fin 2 → ℝ)
    (hq : 0 < q) (hn : 0 < n) (hm : ∀ j, 0 ≤ m j) :
    IsLinEq 0 b q n thetaBar m (sZ b q n thetaBar m) := by
  apply linEq_of_coeff_eqs
  intro i
  have hd0 : m i + n + q ≠ 0 := by linarith [hm i]
  have hd0' : m i.rev + n + q ≠ 0 := by linarith [hm i.rev]
  simp only [sZ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem linEqZ_unique (b q n thetaBar : ℝ) (m : Fin 2 → ℝ) (s : LinStrat)
    (hb : 0 < b) (H : IsLinEq 0 b q n thetaBar m s) (i : Fin 2) :
    s.beta i = n / (m i + n + q) ∧ s.lam i = n / (m i.rev + n + q) ∧
    s.gamma i = m i / (m i + n + q) ∧ s.omega i = m i.rev / (m i.rev + n + q) ∧
    s.h i = q * thetaBar / (m i + n + q) - b * (q * thetaBar / (m i.rev + n + q)) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := linEq_coeff_eqs 0 b q n thetaBar m s H i
  simp only [zero_mul, mul_zero, add_zero, sub_zero, zero_add, mul_one] at a1 a2 a3 a4 a5
  refine ⟨by rw [a1]; ring, ?_, by rw [a3]; ring, ?_, by rw [a5]; ring⟩
  · have := a2; rw [mul_div_assoc] at this
    exact mul_left_cancel₀ hb.ne' this
  · have := a4; rw [mul_div_assoc] at this
    exact mul_left_cancel₀ hb.ne' this

end CompOpacity.Disclosure


open MeasureTheory ProbabilityTheory

namespace CompOpacity.Disclosure

/-- own-precision part of the gross payoff -/
noncomputable def payG (a q n c t : ℝ) : ℝ :=
  (c * n + t) / (c * (q + t + c * n)) / q
    + (a - 1 / 2) * (((c * n + t) / (c * (q + t + c * n))) ^ 2 / q
      + t / (c ^ 2 * (q + t + c * n) ^ 2))

noncomputable def payR (a q n c t : ℝ) : ℝ :=
  (a - 1 / 2) * (((c * n + t) / (c * (q + t + c * n))) ^ 2 / q
      + t / (c ^ 2 * (q + t + c * n) ^ 2))

lemma sq_div_inv (t X : ℝ) : (t / X) ^ 2 * t⁻¹ = t / X ^ 2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · field_simp

theorem eqPayoff_S (a q n thetaBar cm : ℝ) (m : Fin 2 → ℝ) (i : Fin 2)
    (ha0 : 0 ≤ a) (ha : a < 1 / 2) (hq : 0 < q) (hn : 0 < n) (hm : ∀ j, 0 ≤ m j) :
    eqPayoff a 1 q n thetaBar cm m i =
      payG a q n (1 - 2 * a) (m i) + payR a q n (1 - 2 * a) (m i.rev) - cm / 2 * m i ^ 2 := by
  unfold eqPayoff
  have hs := Classical.epsilon_spec ⟨_, sS_isLinEq a q n thetaBar m ha0 ha hq hn hm⟩
  set s := Classical.epsilon (IsLinEq a 1 q n thetaBar m) with hsdef
  obtain ⟨h1, -, h3, -, h5⟩ := linEq1_unique a q n thetaBar m s ha0 ha hq hn hm hs i
  obtain ⟨-, h2, -, h4, -⟩ := linEq1_unique a q n thetaBar m s ha0 ha hq hn hm hs i.rev
  rw [Fin.rev_rev] at h2 h4
  rw [fiPayoff_eq a 1 q thetaBar cm m s i hq hm, h1, h2, h3, h4, h5]
  simp only [one_pow, one_mul]
  rw [sq_div_inv, sq_div_inv]
  have hw : 0 < 1 - 2 * a := by linarith
  have hE : q + m i + (1 - 2 * a) * n ≠ 0 := by nlinarith [hm i]
  have hE' : q + m i.rev + (1 - 2 * a) * n ≠ 0 := by nlinarith [hm i.rev]
  unfold payG payR
  have hw0 : 1 - 2 * a ≠ 0 := hw.ne'
  have hq0 : q ≠ 0 := hq.ne'
  field_simp
  ring

theorem eqPayoff_NC (a q n thetaBar cm : ℝ) (m : Fin 2 → ℝ) (i : Fin 2)
    (ha0 : 0 ≤ a) (ha : a < 1) (hq : 0 < q) (hn : 0 < n) (hm : ∀ j, 0 ≤ m j) :
    eqPayoff a 0 q n thetaBar cm m i =
      thetaBar / (1 - a) * (thetaBar + (a - 1 / 2) * (thetaBar / (1 - a)))
        + payG a q n (1 - a) (m i) - cm / 2 * m i ^ 2 := by
  unfold eqPayoff
  have hs := Classical.epsilon_spec ⟨_, sNC_isLinEq a q n thetaBar m ha0 ha hq hn hm⟩
  set s := Classical.epsilon (IsLinEq a 0 q n thetaBar m) with hsdef
  obtain ⟨h1, h3, h5⟩ := linEq0_unique a q n thetaBar m s ha0 ha hq hn hm hs i
  rw [fiPayoff_eq a 0 q thetaBar cm m s i hq hm, h1, h3, h5]
  simp only [zero_pow two_ne_zero, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
  rw [sq_div_inv]
  have hw : 0 < 1 - a := by linarith
  have hE : q + m i + (1 - a) * n ≠ 0 := by nlinarith [hm i]
  unfold payG
  have hw0 : 1 - a ≠ 0 := hw.ne'
  have hq0 : q ≠ 0 := hq.ne'
  field_simp
  ring

theorem eqPayoff_Z (b q n thetaBar cm : ℝ) (m : Fin 2 → ℝ) (i : Fin 2)
    (hb : 0 < b) (hq : 0 < q) (hn : 0 < n) (hm : ∀ j, 0 ≤ m j) :
    eqPayoff 0 b q n thetaBar cm m i =
      thetaBar * (1 - b) * (thetaBar - thetaBar * (1 - b) / 2)
        + payG 0 q n 1 (m i) + b ^ 2 * payR 0 q n 1 (m i.rev) - cm / 2 * m i ^ 2 := by
  unfold eqPayoff
  have hs := Classical.epsilon_spec ⟨_, sZ_isLinEq b q n thetaBar m hq hn hm⟩
  set s := Classical.epsilon (IsLinEq 0 b q n thetaBar m) with hsdef
  obtain ⟨h1, h2, h3, h4, h5⟩ := linEqZ_unique b q n thetaBar m s hb hs i
  rw [fiPayoff_eq 0 b q thetaBar cm m s i hq hm, h1, h2, h3, h4, h5]
  rw [mul_assoc (b ^ 2), sq_div_inv, sq_div_inv]
  have hd : m i + n + q ≠ 0 := by linarith [hm i]
  have hd' : m i.rev + n + q ≠ 0 := by linarith [hm i.rev]
  unfold payG payR
  have hq0 : q ≠ 0 := hq.ne'
  simp only [one_mul, one_pow, mul_one]
  have x1 : q + m i + n ≠ 0 := by linarith [hm i]
  have x2 : q + m i.rev + n ≠ 0 := by linarith [hm i.rev]
  field_simp
  ring

end CompOpacity.Disclosure


namespace CompOpacity.Disclosure

theorem hasDerivAt_payG (a q n c t : ℝ) (hc : c ≠ 0) (hq : q ≠ 0) (hF : q + t + c * n ≠ 0) :
    HasDerivAt (payG a q n c)
      (1 / (c * (q + t + c * n) ^ 2)
        + (a - 1 / 2) * (2 * ((c * n + t) / (c * (q + t + c * n))) / (c * (q + t + c * n) ^ 2)
          + (q + c * n - t) / (c ^ 2 * (q + t + c * n) ^ 3))) t := by
  have hu : HasDerivAt (fun t => c * n + t) 1 t := (hasDerivAt_id t).const_add _
  have hF1 : HasDerivAt (fun t => q + t + c * n) 1 t :=
    ((hasDerivAt_id t).const_add q).add_const _
  have hcF : HasDerivAt (fun t => c * (q + t + c * n)) (c * 1) t := hF1.const_mul c
  have hB := hu.div hcF (mul_ne_zero hc hF)
  have h1 := hB.div_const q
  have h2 := (hB.pow 2).div_const q
  have h3 := (hasDerivAt_id t).div ((hF1.pow 2).const_mul (c ^ 2))
    (mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hF))
  have tot := h1.add ((h2.add h3).const_mul (a - 1 / 2))
  refine HasDerivAt.congr_deriv (f := payG a q n c) tot ?_
  simp only [id, Pi.div_apply, Pi.pow_apply]
  have k1 : c * (q + t + c * n) ≠ 0 := mul_ne_zero hc hF
  have k2 : c * q + c * t + c ^ 2 * n ≠ 0 := by
    intro h; apply k1; linear_combination h
  norm_num
  rw [show c * n + t = (q + t + c * n) - q by ring, show q + c * n - t = (q + t + c * n) - 2 * t by ring]
  generalize q + t + c * n = F at hF ⊢
  field_simp
  ring

theorem hasDerivAt_payG_NC (a q n t : ℝ) (ha : a < 1) (hq : 0 < q) (hn : 0 < n) (ht : 0 ≤ t) :
    HasDerivAt (payG a q n (1 - a)) (margNC a q n t) t := by
  have hc : 1 - a ≠ 0 := by linarith
  have hF : q + t + (1 - a) * n ≠ 0 := by nlinarith
  convert hasDerivAt_payG a q n (1 - a) t hc hq.ne' hF using 1
  unfold margNC
  field_simp
  ring

theorem hasDerivAt_payG_S (a q n t : ℝ) (ha : a < 1 / 2) (hq : 0 < q) (hn : 0 < n) (ht : 0 ≤ t) :
    HasDerivAt (payG a q n (1 - 2 * a)) (margStar a q n t) t := by
  have hc : 1 - 2 * a ≠ 0 := by linarith
  have hF : q + t + (1 - 2 * a) * n ≠ 0 := by nlinarith
  convert hasDerivAt_payG a q n (1 - 2 * a) t hc hq.ne' hF using 1
  unfold margStar
  field_simp
  ring


theorem eq_33_proof (a q n thetaBar cm : ℝ) (m : Fin 2 → ℝ) (i : Fin 2) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (hq : 0 < q) (hn : 0 < n) (hθ : 0 < thetaBar) (hcm : 0 < cm) (hm : 0 ≤ m i.rev) (t : ℝ) (ht : 0 < t) : HasDerivAt (fun u : ℝ => eqPayoff a 0 q n thetaBar cm (Function.update m i u) i) (margNC a q n t - cm * t) t := by
  have hev : (fun u : ℝ => eqPayoff a 0 q n thetaBar cm (Function.update m i u) i) =ᶠ[nhds t]
      (fun u => thetaBar / (1 - a) * (thetaBar + (a - 1 / 2) * (thetaBar / (1 - a)))
        + payG a q n (1 - a) u - cm / 2 * u ^ 2) := by
    filter_upwards [lt_mem_nhds ht] with u hu
    have hmu : ∀ j, 0 ≤ Function.update m i u j := by
      intro j
      rcases eq_or_ne j i with rfl | hj
      · simp [hu.le]
      · have : j = i.rev := by
          revert hj; fin_cases i <;> fin_cases j <;> simp
        subst this; simp [hj, hm]
    rw [eqPayoff_NC a q n thetaBar cm _ i ha0 (by linarith) hq hn hmu]
    simp
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 := hasDerivAt_payG_NC a q n t (by linarith) hq hn ht.le
  have h2 := ((hasDerivAt_pow 2 t).const_mul (cm / 2))
  have := (h1.const_add (thetaBar / (1 - a) * (thetaBar + (a - 1 / 2) * (thetaBar / (1 - a))))).sub h2
  exact this.congr_deriv (by push_cast; ring)

theorem eq_44_proof (a q n thetaBar cm : ℝ) (m : Fin 2 → ℝ) (i : Fin 2) (ha0 : 0 ≤ a) (ha : a < 1 / 2) (hq : 0 < q) (hn : 0 < n) (hθ : 0 < thetaBar) (hcm : 0 < cm) (hm : 0 ≤ m i.rev) (t : ℝ) (ht : 0 < t) : HasDerivAt (fun u : ℝ => eqPayoff a 1 q n thetaBar cm (Function.update m i u) i) (margStar a q n t - cm * t) t := by
  have hev : (fun u : ℝ => eqPayoff a 1 q n thetaBar cm (Function.update m i u) i) =ᶠ[nhds t]
      (fun u => payG a q n (1 - 2 * a) u + payR a q n (1 - 2 * a) (m i.rev) - cm / 2 * u ^ 2) := by
    filter_upwards [lt_mem_nhds ht] with u hu
    have hmu : ∀ j, 0 ≤ Function.update m i u j := by
      intro j
      rcases eq_or_ne j i with rfl | hj
      · simp [hu.le]
      · have : j = i.rev := by
          revert hj; fin_cases i <;> fin_cases j <;> simp
        subst this; simp [hj, hm]
    rw [eqPayoff_S a q n thetaBar cm _ i ha0 ha hq hn hmu]
    have : i.rev ≠ i := by fin_cases i <;> decide
    simp [this]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 := hasDerivAt_payG_S a q n t ha hq hn ht.le
  have h2 := ((hasDerivAt_pow 2 t).const_mul (cm / 2))
  have := (h1.add_const (payR a q n (1 - 2 * a) (m i.rev))).sub h2
  exact this.congr_deriv (by push_cast; ring)

end CompOpacity.Disclosure


namespace COOpt

open Set

theorem opt_unique (P g g' : ℝ → ℝ) (cm K : ℝ)
    (hP : ∀ t, 0 ≤ t → HasDerivAt P (g t) t)
    (hg : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t)
    (hK : ∀ t, 0 ≤ t → g' t ≤ K) (hcm : K < cm) :
    ∃ m₀ : ℝ, 0 ≤ m₀ ∧
      (∀ t, 0 ≤ t → t ≠ m₀ → P t - cm / 2 * t ^ 2 < P m₀ - cm / 2 * m₀ ^ 2) ∧
      (g 0 ≤ 0 → m₀ = 0) ∧ (0 < g 0 → 0 < m₀ ∧ g m₀ - cm * m₀ = 0) := by
  set ψ : ℝ → ℝ := fun t => g t - cm * t with hψ
  set φ : ℝ → ℝ := fun t => P t - cm / 2 * t ^ 2 with hφ
  have hψd : ∀ t, 0 ≤ t → HasDerivAt ψ (g' t - cm) t := by
    intro t ht
    have := (hg t ht).sub ((hasDerivAt_id t).const_mul cm)
    exact this.congr_deriv (by simp)
  have hφd : ∀ t, 0 ≤ t → HasDerivAt φ (ψ t) t := by
    intro t ht
    have := (hP t ht).sub (((hasDerivAt_pow 2 t)).const_mul (cm / 2))
    refine this.congr_deriv ?_
    simp [hψ]; ring
  have hint : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
  have hψc : ContinuousOn ψ (Ici 0) := fun t ht => (hψd t ht).continuousAt.continuousWithinAt
  have hφc : ContinuousOn φ (Ici 0) := fun t ht => (hφd t ht).continuousAt.continuousWithinAt
  have hψa : StrictAntiOn ψ (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0) hψc
    intro x hx; rw [hint] at hx
    rw [(hψd x (le_of_lt hx)).deriv]; linarith [hK x (le_of_lt hx)]
  have hψb : ∀ t, 0 ≤ t → ψ t ≤ ψ 0 + (K - cm) * t := by
    intro t ht
    have := (convex_Ici (0:ℝ)).image_sub_le_mul_sub_of_deriv_le hψc
      (fun x hx => by rw [hint] at hx; exact (hψd x (le_of_lt hx)).differentiableAt.differentiableWithinAt)
      (C := K - cm) (fun x hx => by
        rw [hint] at hx; rw [(hψd x (le_of_lt hx)).deriv]; linarith [hK x (le_of_lt hx)])
      0 ((Set.mem_Ici.2 le_rfl)) t ht ht
    linarith
  by_cases h0 : g 0 ≤ 0
  · refine ⟨0, le_rfl, ?_, fun _ => rfl, fun h => absurd h (not_lt.2 h0)⟩
    have hφa : StrictAntiOn φ (Ici 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici 0) hφc
      intro x hx; rw [hint] at hx
      rw [(hφd x (le_of_lt hx)).deriv]
      have := hψa ((Set.mem_Ici.2 le_rfl)) (le_of_lt hx : (0:ℝ) ≤ x) hx
      simp only [hψ] at this ⊢; linarith
    intro t ht htne
    exact hφa (Set.mem_Ici.2 le_rfl) ht (lt_of_le_of_ne ht (Ne.symm htne))
  · rw [not_le] at h0
    set T := g 0 / (cm - K) + 1 with hT
    have hcK : 0 < cm - K := by linarith
    have hT0 : 0 < T := by rw [hT]; positivity
    have hψT : ψ T < 0 := by
      have := hψb T hT0.le
      have e : (K - cm) * T = -(g 0) - (cm - K) := by
        rw [hT]; field_simp; ring
      simp only [hψ] at this ⊢; simp at this; nlinarith
    have hψ0 : 0 < ψ 0 := by simp [hψ]; exact h0
    obtain ⟨m₀, hm₀, hψm⟩ : ∃ m₀ ∈ Icc 0 T, ψ m₀ = 0 := by
      have := intermediate_value_Icc' hT0.le (hψc.mono Icc_subset_Ici_self)
      exact this ⟨hψT.le, hψ0.le⟩
    have hm0pos : 0 < m₀ := by
      rcases eq_or_lt_of_le hm₀.1 with h | h
      · rw [← h] at hψm; linarith
      · exact h
    refine ⟨m₀, hm₀.1, ?_, fun h => absurd h (not_le.2 h0), fun _ => ⟨hm0pos, hψm⟩⟩
    have hmono : StrictMonoOn φ (Icc 0 m₀) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 m₀) (hφc.mono Icc_subset_Ici_self)
      intro x hx; rw [interior_Icc] at hx
      rw [(hφd x hx.1.le).deriv]
      have := hψa (le_of_lt hx.1 : (0:ℝ) ≤ x) (hm₀.1 : (0:ℝ) ≤ m₀) hx.2
      linarith
    have hanti : StrictAntiOn φ (Ici m₀) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici m₀) (hφc.mono (Ici_subset_Ici.2 hm₀.1))
      intro x hx; rw [interior_Ici] at hx
      have hx0 : 0 ≤ x := le_trans hm₀.1 (le_of_lt hx)
      rw [(hφd x hx0).deriv]
      have := hψa (hm₀.1 : (0:ℝ) ≤ m₀) hx0 hx
      linarith
    intro t ht htne
    rcases lt_or_gt_of_ne htne with h | h
    · exact hmono ⟨ht, h.le⟩ ⟨hm₀.1, le_rfl⟩ h
    · exact hanti (le_refl m₀ : m₀ ∈ Ici m₀) (h.le : m₀ ≤ t) h

end COOpt


namespace CompOpacity.Disclosure

noncomputable def mg (q n C k c t : ℝ) : ℝ := (t + q - k * n) / (2 * C * (q + t + c * n) ^ 3)

lemma margNC_eq (a q n t : ℝ) : margNC a q n t = mg q n ((1 - a) ^ 2) ((1 - a) * (1 - 4 * a)) (1 - a) t := rfl
lemma margStar_eq (a q n t : ℝ) : margStar a q n t = mg q n (1 - 2 * a) (1 - 2 * a) (1 - 2 * a) t := rfl

theorem hasDerivAt_mg (q n C k c t : ℝ) (hC : C ≠ 0) (hF : q + t + c * n ≠ 0) :
    HasDerivAt (mg q n C k c) ((-2 * t - 2 * q + (c + 3 * k) * n) / (2 * C * (q + t + c * n) ^ 4)) t := by
  have h1 : HasDerivAt (fun t => t + q - k * n) 1 t := ((hasDerivAt_id t).add_const q).sub_const _
  have hF1 : HasDerivAt (fun t => q + t + c * n) 1 t :=
    ((hasDerivAt_id t).const_add q).add_const _
  have h2 := (hF1.pow 3).const_mul (2 * C)
  have := h1.div h2 (mul_ne_zero (mul_ne_zero two_ne_zero hC) (pow_ne_zero 3 hF))
  refine HasDerivAt.congr_deriv (f := mg q n C k c) this ?_
  norm_num
  generalize hFF : q + t + c * n = F at hF ⊢
  field_simp
  rw [← hFF]; ring

theorem mg_deriv_le (q n C k c t : ℝ) (hq : 0 < q) (hn : 0 < n) (hC : 0 < C) (hk : k ≤ 1)
    (hc : 0 < c) (hc1 : c ≤ 1) (ht : 0 ≤ t) :
    (-2 * t - 2 * q + (c + 3 * k) * n) / (2 * C * (q + t + c * n) ^ 4) ≤ 2 / (C * c * q ^ 3) := by
  have hF : 0 < q + t + c * n := by positivity
  have hF1 : q ≤ q + t + c * n := by nlinarith
  have hF2 : c * n ≤ q + t + c * n := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hX : -2 * t - 2 * q + (c + 3 * k) * n ≤ 4 * n := by nlinarith
  have hq3 : q ^ 3 ≤ (q + t + c * n) ^ 3 := by gcongr
  have hF4 : c * n * q ^ 3 ≤ (q + t + c * n) ^ 4 := by
    calc c * n * q ^ 3 ≤ (q + t + c * n) * (q + t + c * n) ^ 3 := by
          apply mul_le_mul hF2 hq3 (by positivity) hF.le
      _ = _ := by ring
  have hpos : 0 ≤ C * c * q ^ 3 := by positivity
  calc (-2 * t - 2 * q + (c + 3 * k) * n) * (C * c * q ^ 3) ≤ 4 * n * (C * c * q ^ 3) :=
        mul_le_mul_of_nonneg_right hX hpos
    _ = 4 * C * (c * n * q ^ 3) := by ring
    _ ≤ 4 * C * (q + t + c * n) ^ 4 := by gcongr
    _ = 2 * (2 * C * (q + t + c * n) ^ 4) := by ring

end CompOpacity.Disclosure


namespace CompOpacity.Disclosure

theorem de_char (a b q n thetaBar cm A m₀ : ℝ) (φ R : ℝ → ℝ)
    (hform : ∀ m' : Fin 2 → ℝ, (∀ j, 0 ≤ m' j) → ∀ i,
      eqPayoff a b q n thetaBar cm m' i = A + φ (m' i) + R (m' i.rev))
    (hm₀ : 0 ≤ m₀) (hmax : ∀ t, 0 ≤ t → t ≠ m₀ → φ t < φ m₀) :
    ∀ m : Fin 2 → ℝ, IsDisclosureEq a b q n thetaBar cm m ↔ m = fun _ => m₀ := by
  have hrev : ∀ i : Fin 2, i.rev ≠ i := by intro i; fin_cases i <;> decide
  have hupd : ∀ (m : Fin 2 → ℝ) (i : Fin 2) (t : ℝ), 0 ≤ t → (∀ j, 0 ≤ m j) →
      ∀ j, 0 ≤ Function.update m i t j := by
    intro m i t ht hm j
    rcases eq_or_ne j i with rfl | hj
    · simp [ht]
    · simp [hj, hm j]
  intro m
  constructor
  · intro H
    have hm : ∀ j, 0 ≤ m j := fun j => (H j).1
    funext i
    by_contra hne
    have h1 := (H i).2 m₀ hm₀
    rw [hform _ (hupd m i m₀ hm₀ hm), hform m hm] at h1
    simp [Function.update_of_ne (hrev i)] at h1
    have := hmax (m i) (hm i) hne
    linarith
  · rintro rfl i
    refine ⟨hm₀, fun t ht => ?_⟩
    rw [hform _ (hupd _ i t ht (fun _ => hm₀)), hform _ (fun _ => hm₀)]
    simp [Function.update_of_ne (hrev i)]
    rcases eq_or_ne t m₀ with rfl | htne
    · exact le_rfl
    · exact (hmax t ht htne).le

/-- generic optimization with the marginal `mg` -/
theorem opt_mg (q n C k c cm : ℝ) (P : ℝ → ℝ) (hq : 0 < q) (hn : 0 < n) (hC : 0 < C)
    (hk : k ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1)
    (hP : ∀ t, 0 ≤ t → HasDerivAt P (mg q n C k c t) t)
    (hcm : 2 / (C * c * q ^ 3) < cm) :
    ∃ m₀ : ℝ, 0 ≤ m₀ ∧
      (∀ t, 0 ≤ t → t ≠ m₀ → P t - cm / 2 * t ^ 2 < P m₀ - cm / 2 * m₀ ^ 2) ∧
      (mg q n C k c 0 ≤ 0 → m₀ = 0) ∧
      (0 < mg q n C k c 0 → 0 < m₀ ∧ mg q n C k c m₀ - cm * m₀ = 0) := by
  apply COOpt.opt_unique P (mg q n C k c)
    (fun t => (-2 * t - 2 * q + (c + 3 * k) * n) / (2 * C * (q + t + c * n) ^ 4)) cm
    (2 / (C * c * q ^ 3)) hP
  · intro t ht
    exact hasDerivAt_mg q n C k c t hC.ne' (by positivity)
  · intro t ht; exact mg_deriv_le q n C k c t hq hn hC hk hc hc1 ht
  · exact hcm

end CompOpacity.Disclosure


namespace CompOpacity.Disclosure

/-- the b = 1 disclosure equilibrium for a fixed n -/
theorem eqS_char (a q n thetaBar cm : ℝ) (ha0 : 0 ≤ a) (ha : a < 1 / 2) (hq : 0 < q) (hn : 0 < n)
    (hcm : 2 / ((1 - 2 * a) * (1 - 2 * a) * q ^ 3) < cm) :
    ∃ mS : ℝ, 0 ≤ mS ∧ (∀ t, 0 ≤ t → t ≠ mS →
        payG a q n (1 - 2 * a) t - cm / 2 * t ^ 2 < payG a q n (1 - 2 * a) mS - cm / 2 * mS ^ 2) ∧
      (∀ m : Fin 2 → ℝ, IsDisclosureEq a 1 q n thetaBar cm m ↔ m = fun _ => mS) ∧
      (n < q / (1 - 2 * a) → 0 < mS ∧ margStar a q n mS - cm * mS = 0) ∧
      (q / (1 - 2 * a) ≤ n → mS = 0) := by
  have hw : 0 < 1 - 2 * a := by linarith
  obtain ⟨m₀, hm₀, hmax, hz, hpos⟩ := opt_mg q n (1 - 2 * a) (1 - 2 * a) (1 - 2 * a) cm
    (payG a q n (1 - 2 * a)) hq hn hw (by linarith) hw (by linarith)
    (fun t ht => by rw [← funext (margStar_eq a q n)]; exact hasDerivAt_payG_S a q n t ha hq hn ht) hcm
  refine ⟨m₀, hm₀, hmax, ?_, ?_, ?_⟩
  · apply de_char a 1 q n thetaBar cm 0 m₀ (fun t => payG a q n (1 - 2 * a) t - cm / 2 * t ^ 2)
      (payR a q n (1 - 2 * a)) _ hm₀ hmax
    intro m' hm' i
    rw [eqPayoff_S a q n thetaBar cm m' i ha0 ha hq hn hm']; ring
  · intro hnq
    have : 0 < mg q n (1 - 2 * a) (1 - 2 * a) (1 - 2 * a) 0 := by
      unfold mg
      rw [lt_div_iff₀ hw] at hnq
      apply div_pos (by linarith) (by positivity)
    obtain ⟨h1, h2⟩ := hpos this
    exact ⟨h1, by rw [margStar_eq]; exact h2⟩
  · intro hnq
    apply hz
    unfold mg
    rw [div_le_iff₀ hw] at hnq
    apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem eq_46_47_proof (a q thetaBar : ℝ) (ha0 : 0 ≤ a) (ha : a < 1 / 2) (hq : 0 < q) (hθ : 0 < thetaBar) : ∃ c₀ : ℝ, ∀ cm : ℝ, c₀ ≤ cm → ∀ n : ℝ, 0 < n → ∃ mS : ℝ, (∀ m : Fin 2 → ℝ, IsDisclosureEq a 1 q n thetaBar cm m ↔ m = fun _ => mS) ∧ (n < q / (1 - 2 * a) → 0 < mS ∧ margStar a q n mS - cm * mS = 0) ∧ (q / (1 - 2 * a) ≤ n → mS = 0) := by
  refine ⟨2 / ((1 - 2 * a) * (1 - 2 * a) * q ^ 3) + 1, fun cm hcm n hn => ?_⟩
  obtain ⟨mS, -, -, h1, h2, h3⟩ := eqS_char a q n thetaBar cm ha0 ha hq hn (by linarith)
  exact ⟨mS, h1, h2, h3⟩

/-- the b = 0 disclosure equilibrium for a fixed n -/
theorem eqNC_char (a q n thetaBar cm : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (hq : 0 < q) (hn : 0 < n)
    (hcm : 2 / ((1 - a) ^ 2 * (1 - a) * q ^ 3) < cm) :
    ∃ mNC : ℝ, 0 ≤ mNC ∧ (∀ t, 0 ≤ t → t ≠ mNC →
        payG a q n (1 - a) t - cm / 2 * t ^ 2 < payG a q n (1 - a) mNC - cm / 2 * mNC ^ 2) ∧
      (∀ m : Fin 2 → ℝ, IsDisclosureEq a 0 q n thetaBar cm m ↔ m = fun _ => mNC) ∧
      ((1 - a) * (1 - 4 * a) * n < q → 0 < mNC ∧ margNC a q n mNC - cm * mNC = 0) ∧
      (q ≤ (1 - a) * (1 - 4 * a) * n → mNC = 0) := by
  have hv : 0 < 1 - a := by linarith
  obtain ⟨m₀, hm₀, hmax, hz, hpos⟩ := opt_mg q n ((1 - a) ^ 2) ((1 - a) * (1 - 4 * a)) (1 - a) cm
    (payG a q n (1 - a)) hq hn (by positivity) (by nlinarith) hv (by linarith)
    (fun t ht => by rw [← funext (margNC_eq a q n)]; exact hasDerivAt_payG_NC a q n t (by linarith) hq hn ht) hcm
  refine ⟨m₀, hm₀, hmax, ?_, ?_, ?_⟩
  · apply de_char a 0 q n thetaBar cm
      (thetaBar / (1 - a) * (thetaBar + (a - 1 / 2) * (thetaBar / (1 - a)))) m₀
      (fun t => payG a q n (1 - a) t - cm / 2 * t ^ 2) (fun _ => 0) _ hm₀ hmax
    intro m' hm' i
    rw [eqPayoff_NC a q n thetaBar cm m' i ha0 (by linarith) hq hn hm']; ring
  · intro hnq
    have : 0 < mg q n ((1 - a) ^ 2) ((1 - a) * (1 - 4 * a)) (1 - a) 0 := by
      unfold mg
      apply div_pos (by linarith) (by positivity)
    obtain ⟨h1, h2⟩ := hpos this
    exact ⟨h1, by rw [margNC_eq]; exact h2⟩
  · intro hnq
    apply hz
    unfold mg
    apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

lemma sqrt_cond (a q n : ℝ) (ha : a ≤ 1 / 2) (hq : 0 < q) (hn : 0 < n) :
    (5 / 8 - Real.sqrt (16 * q / n + 9) / 8 < a ↔ (1 - a) * (1 - 4 * a) * n < q) := by
  have hS := Real.sq_sqrt (show (0:ℝ) ≤ 16 * q / n + 9 by positivity)
  have hS0 := Real.sqrt_nonneg (16 * q / n + 9)
  set S := Real.sqrt (16 * q / n + 9)
  have key : (1 - a) * (1 - 4 * a) * n < q ↔ (5 - 8 * a) ^ 2 < S ^ 2 := by
    rw [hS]
    constructor
    · intro h
      have : (1 - a) * (1 - 4 * a) < q / n := by rw [lt_div_iff₀ hn]; linarith
      have e : 16 * q / n = 16 * (q / n) := by ring
      rw [e]; nlinarith
    · intro h
      have e : 16 * q / n = 16 * (q / n) := by ring
      rw [e] at h
      have : (1 - a) * (1 - 4 * a) < q / n := by nlinarith
      rw [lt_div_iff₀ hn] at this; linarith
  rw [key]
  constructor
  · intro h
    have h1 : 0 ≤ 5 - 8 * a := by linarith
    have : 5 - 8 * a < S := by linarith
    nlinarith
  · intro h
    have h1 : 0 ≤ 5 - 8 * a := by linarith
    have : 5 - 8 * a < S := by
      by_contra hc; push_neg at hc
      nlinarith
    linarith

theorem proposition_2_proof (a q thetaBar : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (hq : 0 < q) (hθ : 0 < thetaBar) : ∃ c₀ : ℝ, ∀ cm : ℝ, c₀ ≤ cm → ∀ n : ℝ, 0 < n → ∃ mNC : ℝ, (∀ m : Fin 2 → ℝ, IsDisclosureEq a 0 q n thetaBar cm m ↔ m = fun _ => mNC) ∧ (5 / 8 - Real.sqrt (16 * q / n + 9) / 8 < a → 0 < mNC ∧ margNC a q n mNC - cm * mNC = 0) ∧ (a ≤ 5 / 8 - Real.sqrt (16 * q / n + 9) / 8 → mNC = 0) := by
  refine ⟨2 / ((1 - a) ^ 2 * (1 - a) * q ^ 3) + 1, fun cm hcm n hn => ?_⟩
  obtain ⟨mNC, -, -, h1, h2, h3⟩ := eqNC_char a q n thetaBar cm ha0 ha hq hn (by linarith)
  refine ⟨mNC, h1, fun h => h2 ((sqrt_cond a q n ha hq hn).1 h), fun h => h3 ?_⟩
  by_contra hc; push_neg at hc
  exact absurd ((sqrt_cond a q n ha hq hn).2 hc) (not_lt.2 h)

end CompOpacity.Disclosure


namespace CompOpacity.Disclosure

open Set

theorem psi_anti (q n C k c cm : ℝ) (hq : 0 < q) (hn : 0 < n) (hC : 0 < C)
    (hk : k ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1) (hcm : 2 / (C * c * q ^ 3) < cm) :
    StrictAntiOn (fun t => mg q n C k c t - cm * t) (Ici 0) := by
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun t => mg q n C k c t - cm * t)
      ((-2 * t - 2 * q + (c + 3 * k) * n) / (2 * C * (q + t + c * n) ^ 4) - cm) t := by
    intro t ht
    have := (hasDerivAt_mg q n C k c t hC.ne' (by positivity)).sub ((hasDerivAt_id t).const_mul cm)
    exact this.congr_deriv (by simp)
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  intro x hx; rw [interior_Ici] at hx
  rw [(hd x (le_of_lt hx)).deriv]
  have := mg_deriv_le q n C k c x hq hn hC hk hc hc1 (le_of_lt hx)
  linarith

theorem margNC_anti_n (a q t n₁ n₂ : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (hq : 0 < q) (ht : 0 ≤ t)
    (hn₁ : 0 < n₁) (h12 : n₁ < n₂) (hpos : 0 < margNC a q n₂ t) :
    margNC a q n₂ t < margNC a q n₁ t := by
  unfold margNC at *
  have hv : 0 < 1 - a := by linarith
  have hn₂ : 0 < n₂ := by linarith
  set k := (1 - a) * (1 - 4 * a)
  set v := 1 - a
  have hF1 : 0 < q + t + v * n₁ := by positivity
  have hF2 : 0 < q + t + v * n₂ := by positivity
  have hN2 : 0 < t + q - k * n₂ := by
    by_contra hc; push_neg at hc
    have : (t + q - k * n₂) / (2 * v ^ 2 * (q + t + v * n₂) ^ 3) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hc (by positivity)
    linarith
  have hvk : 0 ≤ v + k := by simp only [v, k]; nlinarith
  have hcross : (t + q - k * n₂) * (q + t + v * n₁) ≤ (t + q - k * n₁) * (q + t + v * n₂) := by
    have : (t + q - k * n₁) * (q + t + v * n₂) - (t + q - k * n₂) * (q + t + v * n₁)
        = (q + t) * (v + k) * (n₂ - n₁) := by ring
    have : 0 ≤ (q + t) * (v + k) * (n₂ - n₁) := by
      apply mul_nonneg (mul_nonneg (by linarith) hvk) (by linarith)
    linarith
  have hFF : (q + t + v * n₁) ^ 2 < (q + t + v * n₂) ^ 2 := by
    have : q + t + v * n₁ < q + t + v * n₂ := by nlinarith
    gcongr
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hP : 0 < (t + q - k * n₂) * (q + t + v * n₁) := mul_pos hN2 hF1
  have key : (t + q - k * n₂) * (q + t + v * n₁) ^ 3 < (t + q - k * n₁) * (q + t + v * n₂) ^ 3 := by
    calc (t + q - k * n₂) * (q + t + v * n₁) ^ 3
        = ((t + q - k * n₂) * (q + t + v * n₁)) * (q + t + v * n₁) ^ 2 := by ring
      _ < ((t + q - k * n₂) * (q + t + v * n₁)) * (q + t + v * n₂) ^ 2 :=
          mul_lt_mul_of_pos_left hFF hP
      _ ≤ ((t + q - k * n₁) * (q + t + v * n₂)) * (q + t + v * n₂) ^ 2 :=
          mul_le_mul_of_nonneg_right hcross (by positivity)
      _ = (t + q - k * n₁) * (q + t + v * n₂) ^ 3 := by ring
  have h2v : 0 < 2 * v ^ 2 := by positivity
  nlinarith [mul_lt_mul_of_pos_left key h2v]

theorem mNC_antitone_proof (a q thetaBar : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (hq : 0 < q) (hθ : 0 < thetaBar) : ∃ c₀ : ℝ, ∀ cm : ℝ, c₀ ≤ cm → ∀ n₁ n₂ m₁ m₂ : ℝ, 0 < n₁ → n₁ ≤ n₂ → IsDisclosureEq a 0 q n₁ thetaBar cm (fun _ => m₁) → IsDisclosureEq a 0 q n₂ thetaBar cm (fun _ => m₂) → m₂ ≤ m₁ ∧ (n₁ < n₂ → 0 < m₁ → m₂ < m₁) := by
  have hv : 0 < 1 - a := by linarith
  refine ⟨2 / ((1 - a) ^ 2 * (1 - a) * q ^ 3) + 1, fun cm hcm n₁ n₂ m₁ m₂ hn₁ h12 H1 H2 => ?_⟩
  have hcm' : 2 / ((1 - a) ^ 2 * (1 - a) * q ^ 3) < cm := by linarith
  have hn₂ : 0 < n₂ := by linarith
  have hcm0 : 0 < cm := lt_of_le_of_lt (by positivity) hcm'
  -- facts about each equilibrium
  have facts : ∀ n m : ℝ, 0 < n → IsDisclosureEq a 0 q n thetaBar cm (fun _ => m) →
      0 ≤ m ∧ (0 < m → margNC a q n m - cm * m = 0) ∧ (m = 0 → margNC a q n 0 ≤ 0) := by
    intro n m hn H
    obtain ⟨mNC, hm0, -, hiff, hint, hzero⟩ := eqNC_char a q n thetaBar cm ha0 ha hq hn hcm'
    have hm : m = mNC := congrFun ((hiff _).1 H) 0
    subst hm
    refine ⟨hm0, fun hp => ?_, fun hz => ?_⟩
    · by_cases hc : (1 - a) * (1 - 4 * a) * n < q
      · exact (hint hc).2
      · have := hzero (not_lt.1 hc); linarith
    · by_contra hc; push_neg at hc
      have hlt : (1 - a) * (1 - 4 * a) * n < q := by
        unfold margNC at hc
        by_contra hc2; push_neg at hc2
        have : (0 + q - (1 - a) * (1 - 4 * a) * n) / (2 * (1 - a) ^ 2 * (q + 0 + (1 - a) * n) ^ 3) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        linarith
      have := (hint hlt).1; linarith
  obtain ⟨hm1, hi1, hz1⟩ := facts n₁ m₁ hn₁ H1
  obtain ⟨hm2, hi2, hz2⟩ := facts n₂ m₂ hn₂ H2
  have hψ := psi_anti q n₁ ((1 - a) ^ 2) ((1 - a) * (1 - 4 * a)) (1 - a) cm hq hn₁ (by positivity)
    (by nlinarith) hv (by linarith) hcm'
  have hψ1 : margNC a q n₁ m₁ - cm * m₁ ≤ 0 := by
    rcases eq_or_lt_of_le hm1 with h | h
    · rw [← h]; have := hz1 h.symm; simpa using this
    · rw [hi1 h]
  constructor
  · by_contra hc; push_neg at hc
    have hm2p : 0 < m₂ := lt_of_le_of_lt hm1 hc
    have e2 := hi2 hm2p
    have hlt : margNC a q n₁ m₂ - cm * m₂ < margNC a q n₁ m₁ - cm * m₁ := by
      have := hψ (mem_Ici.2 hm1) (mem_Ici.2 hm2p.le) hc
      simpa [margNC_eq] using this
    rcases eq_or_lt_of_le h12 with h | h
    · subst h; linarith
    · have := margNC_anti_n a q m₂ n₁ n₂ ha0 ha hq hm2p.le hn₁ h (by have := mul_pos hcm0 hm2p; linarith)
      linarith
  · intro h hm1p
    by_contra hc; push_neg at hc
    have hm2p : 0 < m₂ := lt_of_lt_of_le hm1p hc
    have e2 := hi2 hm2p
    have hle : margNC a q n₁ m₂ - cm * m₂ ≤ margNC a q n₁ m₁ - cm * m₁ := by
      rcases eq_or_lt_of_le hc with h' | h'
      · rw [h']
      · have := hψ (mem_Ici.2 hm1) (mem_Ici.2 hm2p.le) h'
        exact le_of_lt (by simpa [margNC_eq] using this)
    have := margNC_anti_n a q m₂ n₁ n₂ ha0 ha hq hm2p.le hn₁ h (by have := mul_pos hcm0 hm2p; linarith)
    have := hi1 hm1p
    linarith

end CompOpacity.Disclosure


namespace CompOpacity.Disclosure

theorem quartic_root (A0 A1 A2 A3 A4 : ℝ) (h0 : 0 < A0) (h1 : 0 ≤ A1) (h4 : A4 < 0)
    (h23 : A3 ≤ 0 ∨ 0 ≤ A2) :
    let Q : ℝ → ℝ := fun x => A0 + A1 * x + A2 * x ^ 2 + A3 * x ^ 3 + A4 * x ^ 4
    ∃ Δ : ℝ, 0 < Δ ∧ Q Δ = 0 ∧ ∀ x : ℝ, 0 < x → (Q x < 0 ↔ Δ < x) ∧ (Q x = 0 → x = Δ) := by
  intro Q
  -- h: Q x / x^k strictly decreasing on (0, ∞)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ x y : ℝ, 0 < x → x < y → Q y / y ^ k < Q x / x ^ k := by
    rcases h23 with h3 | h2
    · refine ⟨2, fun x y hx hxy => ?_⟩
      have hy : 0 < y := hx.trans hxy
      have e : ∀ z : ℝ, 0 < z → Q z / z ^ 2 = A0 / z ^ 2 + A1 / z + A2 + A3 * z + A4 * z ^ 2 := by
        intro z hz; simp only [Q]; field_simp
      rw [e x hx, e y hy]
      have t0 : A0 / y ^ 2 < A0 / x ^ 2 := div_lt_div_of_pos_left h0 (by positivity) (by gcongr)
      have t1 : A1 / y ≤ A1 / x := div_le_div_of_nonneg_left h1 hx hxy.le
      have t3 : A3 * y ≤ A3 * x := mul_le_mul_of_nonpos_left hxy.le h3
      have t4 : A4 * y ^ 2 ≤ A4 * x ^ 2 := mul_le_mul_of_nonpos_left (by gcongr) h4.le
      linarith
    · refine ⟨3, fun x y hx hxy => ?_⟩
      have hy : 0 < y := hx.trans hxy
      have e : ∀ z : ℝ, 0 < z → Q z / z ^ 3 = A0 / z ^ 3 + A1 / z ^ 2 + A2 / z + A3 + A4 * z := by
        intro z hz; simp only [Q]; field_simp
      rw [e x hx, e y hy]
      have t0 : A0 / y ^ 3 < A0 / x ^ 3 := div_lt_div_of_pos_left h0 (by positivity) (by gcongr)
      have t1 : A1 / y ^ 2 ≤ A1 / x ^ 2 := div_le_div_of_nonneg_left h1 (by positivity) (by gcongr)
      have t2 : A2 / y ≤ A2 / x := div_le_div_of_nonneg_left h2 hx hxy.le
      have t4 : A4 * y ≤ A4 * x := mul_le_mul_of_nonpos_left hxy.le h4.le
      linarith
  have hQc : Continuous Q := by simp only [Q]; fun_prop
  -- a point where Q < 0
  set S := A0 + A1 + |A2| + |A3| with hS
  set X := 1 + S / (-A4) with hX
  have hS0 : 0 < S := by positivity
  have hX1 : 1 ≤ X := by rw [hX]; have : 0 ≤ S / (-A4) := div_nonneg hS0.le (by linarith); linarith
  have hQX : Q X < 0 := by
    have hX0 : 0 < X := by linarith
    have b2 : A2 * X ^ 2 ≤ |A2| * X ^ 3 := by
      calc A2 * X ^ 2 ≤ |A2| * X ^ 2 := by gcongr; exact le_abs_self _
        _ ≤ |A2| * X ^ 3 := by
          apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 (by norm_num)) (abs_nonneg _)
    have b3 : A3 * X ^ 3 ≤ |A3| * X ^ 3 := by gcongr; exact le_abs_self _
    have b1 : A1 * X ≤ A1 * X ^ 3 := by
      apply mul_le_mul_of_nonneg_left _ h1
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
    have b0 : A0 ≤ A0 * X ^ 3 := by
      have : 1 ≤ X ^ 3 := one_le_pow₀ hX1
      nlinarith
    have key : S * X ^ 3 + A4 * X ^ 4 < 0 := by
      have : S + A4 * X < 0 := by
        have hA : A4 ≠ 0 := h4.ne
        have e : A4 * (S / -A4) = -S := by rw [div_neg, mul_neg, mul_div_cancel₀ _ hA]
        rw [hX, mul_add, e]; linarith
      have hX3 : 0 < X ^ 3 := by positivity
      nlinarith
    simp only [Q]
    nlinarith
  have hQ0 : Q 0 = A0 := by simp [Q]
  obtain ⟨Δ, hΔ, hQΔ⟩ : ∃ Δ ∈ Set.Icc 0 X, Q Δ = 0 :=
    intermediate_value_Icc' (by linarith) hQc.continuousOn ⟨hQX.le, by rw [hQ0]; exact h0.le⟩
  have hΔ0 : 0 < Δ := by
    rcases eq_or_lt_of_le hΔ.1 with h | h
    · rw [← h, hQ0] at hQΔ; linarith
    · exact h
  refine ⟨Δ, hΔ0, hQΔ, fun x hx => ⟨?_, ?_⟩⟩
  · have hΔk : Q Δ / Δ ^ k = 0 := by rw [hQΔ, zero_div]
    constructor
    · intro hQx
      by_contra hc; push_neg at hc
      rcases eq_or_lt_of_le hc with h | h
      · rw [h] at hQx; linarith
      · have := hk x Δ hx h
        rw [hΔk] at this
        have : Q x / x ^ k < 0 := div_neg_of_neg_of_pos hQx (by positivity)
        linarith
    · intro h
      have := hk Δ x hΔ0 h
      rw [hΔk] at this
      have hxk : 0 < x ^ k := by positivity
      exact (div_neg_iff.1 this).elim (fun h => by linarith [h.2]) (fun h => h.1)
  · intro hQx
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hk x Δ hx h; rw [hQΔ, hQx] at this; simp at this
    · have := hk Δ x hΔ0 h; rw [hQΔ, hQx] at this; simp at this

theorem L_unique_root_proof (a : ℝ) (ha0 : 0 < a) (ha : a < 1 / 2) : ∃ Δ : ℝ, 0 < Δ ∧ Lpoly a Δ = 0 ∧ (∀ x : ℝ, 0 < x → Lpoly a x = 0 → x = Δ) ∧ ∀ x : ℝ, 0 < x → (Lpoly a x < 0 ↔ Δ < x) := by
  have hA4 : 0 < 6 - a * (30 - a * (52 - 31 * a)) := by
    nlinarith [mul_pos ha0 ha0, mul_pos (mul_pos ha0 ha0) ha0, sq_nonneg (a - 0.5),
      mul_pos ha0 (by linarith : (0:ℝ) < 0.5 - a)]
  have h23 : -a * (12 + a * (-82 + a * (206 + a * (-226 + 91 * a)))) ≤ 0 ∨
      0 ≤ -3 * a * (2 - 3 * a) * (1 - 5 * (1 - a) * a) := by
    by_cases h2 : 0 < 5 * a ^ 2 - 5 * a + 1
    · left
      have hp : 0 < 12 - 82 * a + 206 * a ^ 2 - 226 * a ^ 3 + 91 * a ^ 4 := by
        have : a < 0.28 := by nlinarith
        nlinarith [mul_pos ha0 ha0, mul_pos (mul_pos ha0 ha0) ha0, sq_nonneg (a - 0.28),
          mul_pos ha0 (by linarith : (0:ℝ) < 0.28 - a)]
      have : 12 + a * (-82 + a * (206 + a * (-226 + 91 * a))) =
          12 - 82 * a + 206 * a ^ 2 - 226 * a ^ 3 + 91 * a ^ 4 := by ring
      rw [this]; nlinarith
    · right
      push_neg at h2
      have : 1 - 5 * (1 - a) * a = 5 * a ^ 2 - 5 * a + 1 := by ring
      rw [this]
      have : 0 < 3 * a * (2 - 3 * a) := by nlinarith
      nlinarith
  obtain ⟨Δ, h1, h2, h3⟩ := quartic_root (a ^ 2) (3 * a ^ 2 * (2 - 3 * a))
    (-3 * a * (2 - 3 * a) * (1 - 5 * (1 - a) * a))
    (-a * (12 + a * (-82 + a * (206 + a * (-226 + 91 * a)))))
    (-(1 - a) * a * (1 - 2 * a) * (6 - a * (30 - a * (52 - 31 * a))))
    (by positivity) (by have : 0 < 2 - 3 * a := by linarith
                        positivity)
    (by have : 0 < (1 - a) * a * (1 - 2 * a) * (6 - a * (30 - a * (52 - 31 * a))) := by
          apply mul_pos (mul_pos (mul_pos (by linarith) ha0) (by linarith)) hA4
        linarith) h23
  exact ⟨Δ, h1, h2, fun x hx => (h3 x hx).2, fun x hx => (h3 x hx).1⟩

end CompOpacity.Disclosure

open CompOpacity.Disclosure in
theorem solution (a q thetaBar : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (hq : 0 < q) (hθ : 0 < thetaBar) : ∃ c₀ : ℝ, ∀ cm : ℝ, c₀ ≤ cm → ∀ n₁ n₂ m₁ m₂ : ℝ, 0 < n₁ → n₁ ≤ n₂ → IsDisclosureEq a 0 q n₁ thetaBar cm (fun _ => m₁) → IsDisclosureEq a 0 q n₂ thetaBar cm (fun _ => m₂) → m₂ ≤ m₁ ∧ (n₁ < n₂ → 0 < m₁ → m₂ < m₁) :=
  mNC_antitone_proof a q thetaBar ha0 ha hq hθ
