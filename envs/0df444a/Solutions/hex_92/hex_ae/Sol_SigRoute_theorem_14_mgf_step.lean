-- Prove2me | solution 1 for SigRoute.theorem_14_mgf_step
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-29T13:34:19.902338+00:00
-- url     : https://prove2.me/submissions/ba3036b4-3aa5-4361-9278-f3c1f7ca3ce2

import Definitions.hex_e1.hex_2d.Def_SigRoute_IsProfile

open MeasureTheory SigRoute

theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (G : ℕ → MeasurableSpace Ω)
    (ρ : ℕ → Ω → Arm) (a : ℕ → Ω → Bool) (hrun : IsRoutedRun F G ρ a)
    (u : Arm → ℝ) (hu : ∀ X, 0 < u X) (lam : ℝ) (hlam : 0 < lam) (j : ℕ) :
    (condExp (F j) μ (fun ω => Real.exp (lam * stepCredit u ρ a j ω)) =ᵐ[μ] fun ω =>
        1 + condProb μ (F j) {ω | ρ j ω = Arm.A ∧ a j ω = true} ω * (Real.exp (lam * u Arm.A) - 1)
          + condProb μ (F j) {ω | ρ j ω = Arm.B ∧ a j ω = true} ω
              * (Real.exp (lam * u Arm.B) - 1)) ∧
    ∀ (N : ℕ) (Q : Set (ℝ × ℝ)), IsProfile μ F ρ a N Q → j < N →
      ∀ᵐ ω ∂μ, condExp (F j) μ (fun ω => Real.exp (lam * stepCredit u ρ a j ω)) ω ≤ Lam u Q lam := by
  classical
  let acceptOn (X : Arm) : Set Ω := {ω | ρ j ω = X ∧ a j ω = true}
  let indicator (X : Arm) : Ω → ℝ := (acceptOn X).indicator (fun _ => 1)
  let coeff (X : Arm) := Real.exp (lam * u X) - 1
  let oneFn : Ω → ℝ := fun _ => 1
  have routeMeas : Measurable (ρ j) :=
    (hrun.route_measurable j).mono ((hrun.G_le_F j).trans (F.le _)) le_rfl
  have answerMeas : Measurable (a j) :=
    (hrun.answer_measurable j).mono (F.le _) le_rfl
  have eventMeas (X : Arm) : MeasurableSet (acceptOn X) :=
    (routeMeas (measurableSet_singleton X)).inter (answerMeas (measurableSet_singleton true))
  have indInt (X : Arm) : Integrable (indicator X) μ :=
    (integrable_const (1 : ℝ)).indicator (eventMeas X)
  have oneInt : Integrable oneFn μ := integrable_const 1
  have splitMoment : (fun ω => Real.exp (lam * stepCredit u ρ a j ω)) =
      oneFn + coeff Arm.A • indicator Arm.A + coeff Arm.B • indicator Arm.B := by
    funext ω
    cases hr : ρ j ω <;> cases ha : a j ω <;>
      simp [stepCredit, oneFn, coeff, indicator, acceptOn, Set.indicator, hr, ha]
  have identity :
      condExp (F j) μ (fun ω => Real.exp (lam * stepCredit u ρ a j ω)) =ᵐ[μ] fun ω =>
        1 + condProb μ (F j) (acceptOn Arm.A) ω * coeff Arm.A
          + condProb μ (F j) (acceptOn Arm.B) ω * coeff Arm.B := by
    rw [splitMoment]
    have constEq : condExp (F j) μ oneFn = oneFn := condExp_const (F.le j) 1
    have intA := (indInt Arm.A).smul (coeff Arm.A)
    have intB := (indInt Arm.B).smul (coeff Arm.B)
    filter_upwards [condExp_add (oneInt.add intA) intB (F j),
      condExp_add oneInt intA (F j), condExp_smul (μ := μ) (coeff Arm.A) (indicator Arm.A) (F j),
      condExp_smul (μ := μ) (coeff Arm.B) (indicator Arm.B) (F j)] with ω hadd hleft hA hB
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constEq] at hadd hleft hA hB
    change _ = 1 + condExp (F j) μ (indicator Arm.A) ω * coeff Arm.A
      + condExp (F j) μ (indicator Arm.B) ω * coeff Arm.B
    rw [hadd, hleft, hA, hB]
    simp only [oneFn, mul_comm]
  refine ⟨identity, ?_⟩
  intro N Q hQ hj
  have coeffNonneg (X : Arm) : 0 ≤ coeff X :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hlam.le (hu X).le))
  have bounded : BddAbove ((fun q : ℝ × ℝ => q.1 * coeff Arm.A + q.2 * coeff Arm.B) '' Q) := by
    refine ⟨coeff Arm.A + coeff Arm.B, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hbox := hQ.1 hq
    simpa only [one_mul] using add_le_add
      (mul_le_mul_of_nonneg_right hbox.1.2 (coeffNonneg Arm.A))
      (mul_le_mul_of_nonneg_right hbox.2.2 (coeffNonneg Arm.B))
  filter_upwards [identity, hQ.2 j hj] with ω hmoment hmem
  rw [hmoment, add_assoc]
  exact add_le_add le_rfl (le_csSup bounded ⟨_, hmem, rfl⟩)
