-- Prove2me | solution 1 for MindUploadingTheory.bounded_betting_supermartingale
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T14:09:10.167255+00:00
-- url     : https://prove2.me/submissions/a91f0f88-b61d-4b4d-aa9e-6e3daed0427f

import Definitions.hex_66.hex_b0.Def_MUT_SequentialCertificates
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith

open MindUploadingTheory MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (F : Filtration ℕ m)
    (X bet : ℕ → Omega → ℝ) (center : ℝ) (hc : 0 < center ∧ center < 1)
    (hXmeas : ∀ n, StronglyMeasurable[F (n+1)] (X n))
    (hbmeas : ∀ n, StronglyMeasurable[F n] (bet n))
    (hXbound : ∀ n, ∀ᵐ w ∂P, 0 ≤ X n w ∧ X n w ≤ 1)
    (hbbound : ∀ n, ∀ᵐ w ∂P, 0 ≤ bet n w ∧ bet n w ≤ 1/center)
    (hmean : ∀ n, ∀ᵐ w ∂P, P[X n | F n] w ≤ center) :
    Supermartingale (certificationWealth X bet center) F P ∧
      ∀ n, ∀ᵐ w ∂P, 0 ≤ certificationWealth X bet center n w := by
  let W := certificationWealth X bet center
  let C : ℝ := 1 + 1 / center
  have hC : 0 ≤ C := add_nonneg zero_le_one (div_nonneg zero_le_one hc.1.le)
  have hrec (n : ℕ) (w : Omega) :
      W (n+1) w = W n w * (1 + bet n w * (X n w - center)) := rfl
  have had : StronglyAdapted F W := by
    intro n
    induction n with
    | zero => exact stronglyMeasurable_const
    | succ n ih =>
      exact (ih.mono (F.mono (Nat.le_succ n))).mul
        (stronglyMeasurable_const.add (((hbmeas n).mono (F.mono (Nat.le_succ n))).mul
          ((hXmeas n).sub stronglyMeasurable_const)))
  have hbounds (n : ℕ) : ∀ᵐ w ∂P, 0 ≤ W n w ∧ W n w ≤ C ^ n := by
    induction n with
    | zero => exact Filter.Eventually.of_forall (fun _ => by change 0 ≤ (1 : ℝ) ∧ 1 ≤ C^0; simp)
    | succ n ih =>
      filter_upwards [ih, hXbound n, hbbound n] with w hw hx hb
      have hl : 0 ≤ 1 + bet n w * (X n w - center) := by
        have hprod : bet n w * center ≤ 1 := (le_div_iff₀ hc.1).mp hb.2
        nlinarith only [hprod, mul_nonneg hb.1 hx.1]
      have hu : 1 + bet n w * (X n w - center) ≤ C := by
        dsimp [C]
        nlinarith only [hb.2, mul_nonneg hb.1 (show 0 ≤ 1 - X n w + center by
          linarith [hx.2, hc.1])]
      rw [hrec, pow_succ]
      exact ⟨mul_nonneg hw.1 hl, mul_le_mul hw.2 hu hl (pow_nonneg hC _)⟩
  have hi (n : ℕ) : Integrable (W n) P := by
    apply Integrable.of_bound ((had n).mono (F.le n)).aestronglyMeasurable (C^n)
    filter_upwards [hbounds n] with w hw
    simpa [Real.norm_eq_abs, abs_of_nonneg hw.1] using hw.2
  have hXi (n : ℕ) : Integrable (X n) P := by
    apply Integrable.of_bound ((hXmeas n).mono (F.le (n+1))).aestronglyMeasurable 1
    filter_upwards [hXbound n] with w hw
    simpa [Real.norm_eq_abs, abs_of_nonneg hw.1] using hw.2
  refine ⟨supermartingale_nat had hi ?_, fun n => (hbounds n).mono fun _ h => h.1⟩
  intro n
  let U : Omega → ℝ := W n * bet n
  let G : Omega → ℝ := X n - fun _ => center
  have hG : Integrable G P := (hXi n).sub (integrable_const center)
  have hstep : W (n+1) = W n + U * G := by
    funext w
    rw [hrec]
    change _ = W n w + (W n w * bet n w) * (X n w - center)
    ring
  have hprod : Integrable (U * G) P := by
    rw [show U * G = W (n+1) - W n by rw [hstep]; abel]
    exact (hi (n+1)).sub (hi n)
  have hGce : P[G | F n] =ᵐ[P] P[X n | F n] - fun _ => center := by
    have h := condExp_sub (hXi n) (integrable_const center : Integrable (fun _ : Omega => center) P) (F n)
    rw [condExp_const (F.le n)] at h
    exact h
  change P[W (n+1) | F n] ≤ᵐ[P] W n
  rw [hstep]
  filter_upwards [condExp_add (hi n) hprod (F n),
    condExp_mul_of_stronglyMeasurable_left ((had n).mul (hbmeas n)) hprod hG,
    hGce, hmean n, hbounds n, hbbound n] with w h₁ h₂ h₃ h₄ hw hb
  rw [Pi.add_apply] at h₁
  rw [h₁, h₂]
  simp only [Pi.mul_apply] at *
  rw [h₃, condExp_of_stronglyMeasurable (F.le n) (had n) (hi n)]
  change W n w + (W n w * bet n w) * (P[X n | F n] w - center) ≤ W n w
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hw.1 hb.1) (sub_nonpos.mpr h₄))
