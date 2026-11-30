-- Prove2me | solution 1 for SigRoute.theorem_14_profile_bound
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-29T14:43:31.356865+00:00
-- url     : https://prove2.me/submissions/871f728c-bf45-405b-87f4-2e5d145d531a

import Definitions.hex_e1.hex_2d.Def_SigRoute_IsProfile
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open MeasureTheory SigRoute

theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (G : ℕ → MeasurableSpace Ω)
    (ρ : ℕ → Ω → Arm) (a : ℕ → Ω → Bool) (hrun : IsRoutedRun F G ρ a)
    (u : Arm → ℝ) (hu : ∀ X, 0 < u X) (N : ℕ) (τ : ℝ) (Q : Set (ℝ × ℝ))
    (hQ : IsProfile μ F ρ a N Q) :
    μ.real {ω | τ ≤ creditSum u ρ a N ω}
      ≤ ⨅ lam : Set.Ioi (0 : ℝ), Real.exp (-(lam : ℝ) * τ) * Lam u Q lam ^ N := by
  classical
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, (zero_lt_one : (0 : ℝ) < 1)⟩⟩
  apply le_ciInf
  intro parameter
  let lam : ℝ := parameter.val
  have hlam : 0 < lam := parameter.property
  let Λ := Lam u Q lam
  let Z (j : ℕ) (ω : Ω) := Real.exp (lam * stepCredit u ρ a j ω)
  let P (n : ℕ) (ω : Ω) := Real.exp (lam * creditSum u ρ a n ω)
  let coeff (X : Arm) := Real.exp (lam * u X) - 1
  have coeffNonneg (X : Arm) : 0 ≤ coeff X :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hlam.le (hu X).le))
  have nonnegΛ : 0 ≤ Λ := by
    dsimp only [Λ, Lam]
    apply add_nonneg zero_le_one
    apply Real.sSup_nonneg
    rintro _ ⟨q, hq, rfl⟩
    have hb := hQ.1 hq
    exact add_nonneg (mul_nonneg hb.1.1 (coeffNonneg Arm.A))
      (mul_nonneg hb.2.1 (coeffNonneg Arm.B))

  -- The one-round estimate adapts the accepted calculation of the moment identity
  -- by DLamdata (submission ba3036b4-3aa5-4361-9278-f3c1f7ca3ce2).
  have roundLE (j : ℕ) (hj : j < N) :
      condExp (F j) μ (fun ω => Real.exp (lam * stepCredit u ρ a j ω))
        ≤ᵐ[μ] fun _ => Lam u Q lam := by
    let acceptOn (X : Arm) : Set Ω := {ω | ρ j ω = X ∧ a j ω = true}
    let indicator (X : Arm) : Ω → ℝ := (acceptOn X).indicator (fun _ => 1)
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

  -- Each new exponential factor is measurable at the end of its round and bounded.
  have zMeas (j : ℕ) : Measurable[F (j + 1)] (Z j) := by
    have route := (hrun.route_measurable j).mono (hrun.G_le_F j) le_rfl
    have creditMeas : Measurable[F (j + 1)] (stepCredit u ρ a j) :=
      Measurable.ite (hrun.answer_measurable j (measurableSet_singleton true))
        ((measurable_of_finite u).comp route) measurable_const
    exact Real.measurable_exp.comp (creditMeas.const_mul lam)
  have zStrong (j : ℕ) : AEStronglyMeasurable (Z j) μ :=
    ((zMeas j).mono (F.le _) le_rfl).aestronglyMeasurable
  let B := Real.exp (lam * max (u Arm.A) (u Arm.B))
  have zBound (j : ℕ) : ∀ᵐ ω ∂μ, ‖Z j ω‖ ≤ B := by
    filter_upwards with ω
    change ‖Real.exp (lam * stepCredit u ρ a j ω)‖ ≤ Real.exp (lam * max (u Arm.A) (u Arm.B))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hlam.le
    unfold stepCredit
    split
    · cases ρ j ω
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact (hu Arm.A).le.trans (le_max_left _ _)
  have zInt (j : ℕ) : Integrable (Z j) μ := Integrable.of_bound (zStrong j) B (zBound j)
  have pZero : P 0 = fun _ => 1 := by funext ω; simp [P, creditSum]
  have pSucc (j : ℕ) : P (j + 1) = P j * Z j := by
    funext ω
    simp only [P, Z, creditSum, Finset.sum_range_succ, mul_add, Real.exp_add, Pi.mul_apply]
  have pMeas (j : ℕ) : Measurable[F j] (P j) := by
    induction j with
    | zero => rw [pZero]; exact measurable_const
    | succ j ih =>
      rw [pSucc]
      exact (ih.mono (F.mono (Nat.le_succ j)) le_rfl).mul (zMeas j)
  have pInt (j : ℕ) : Integrable (P j) μ := by
    induction j with
    | zero => rw [pZero]; exact integrable_const _
    | succ j ih => rw [pSucc]; exact ih.mul_bdd (zStrong j) (zBound j)

  -- Condition on the past and pull the accumulated factor out of the expectation.
  have moment (n : ℕ) (hn : n ≤ N) : ∫ ω, P n ω ∂μ ≤ Λ ^ n := by
    induction n with
    | zero => simp [pZero]
    | succ j ih =>
      have hj : j < N := hn
      have jointInt : Integrable (P j * Z j) μ := by
        rw [← pSucc]
        exact pInt (j + 1)
      have pull := condExp_mul_of_stronglyMeasurable_left
        (m := F j) (pMeas j).stronglyMeasurable jointInt (zInt j)
      calc
        ∫ ω, P (j + 1) ω ∂μ = ∫ ω, condExp (F j) μ (P j * Z j) ω ∂μ := by
          rw [integral_condExp (F.le j), pSucc]
        _ = ∫ ω, (P j * condExp (F j) μ (Z j)) ω ∂μ := integral_congr_ae pull
        _ ≤ ∫ ω, P j ω * Λ ∂μ := by
          apply integral_mono_ae (integrable_condExp.congr pull) ((pInt j).mul_const Λ)
          filter_upwards [roundLE j hj] with ω hω
          exact mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
        _ = (∫ ω, P j ω ∂μ) * Λ := integral_mul_const Λ (P j)
        _ ≤ Λ ^ j * Λ := mul_le_mul_of_nonneg_right (ih hj.le) nonnegΛ
        _ = Λ ^ (j + 1) := (pow_succ Λ j).symm

  -- The acceptance event is the same upper tail after exponentiation.
  have eventEq : {ω | Real.exp (lam * τ) ≤ P N ω} = {ω | τ ≤ creditSum u ρ a N ω} := by
    ext ω
    exact Real.exp_le_exp.trans (mul_le_mul_iff_of_pos_left hlam)
  have markov := mul_meas_ge_le_integral_of_nonneg
    (f := P N) (ae_of_all μ (fun ω => (Real.exp_pos _).le)) (pInt N) (Real.exp (lam * τ))
  rw [eventEq] at markov
  change μ.real {ω | τ ≤ creditSum u ρ a N ω} ≤ Real.exp (-lam * τ) * Λ ^ N
  rw [neg_mul, Real.exp_neg, mul_comm (Real.exp (lam * τ))⁻¹, ← div_eq_mul_inv]
  exact (le_div_iff₀' (Real.exp_pos _)).mpr (markov.trans (moment N le_rfl))
