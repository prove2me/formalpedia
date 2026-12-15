-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P65.pureLoss_jumpTimes
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:37:40.19191+00:00
-- url     : https://prove2.me/submissions/cb233eb7-06ee-4fcd-9323-22de697173ee

import Definitions.hex_df.hex_9b.Def_QAlgorithms_Papers_Independent_Intakenext100_P65

noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P65

open MeasureTheory Filter

open QAlgorithms.Papers.Independent.Frontier18.P14 (displacementEntry)

open QAlgorithms.Papers.Independent.Dependency50.P40 (outputFirstChoi)

open scoped ComplexConjugate Matrix Topology

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

lemma jt_sqrt_pow_sq (x : ℝ) (hx : 0 ≤ x) (l : ℕ) : (Real.sqrt x ^ l) ^ 2 = x ^ l := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]

lemma jt_lc_sq (g : ℝ) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (l n : ℕ) :
    lossCoefficient g l (n + l) ^ 2 = (Nat.choose (n + l) l : ℝ) * g ^ l * (1 - g) ^ n := by
  unfold lossCoefficient
  rw [if_pos (Nat.le_add_left l n), Nat.add_sub_cancel, mul_pow, mul_pow, jt_sqrt_pow_sq g hg0,
    jt_sqrt_pow_sq (1 - g) (by linarith), Real.sq_sqrt (by positivity)]

lemma jt_lc_sq_le (g : ℝ) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (l n : ℕ) :
    lossCoefficient g l (n + l) ^ 2 ≤ 1 := by
  rw [jt_lc_sq g hg0 hg1]
  have h := add_pow g (1 - g) (n + l)
  have h1 : g + (1 - g) = 1 := by ring
  rw [h1, one_pow] at h
  have hterm : (Nat.choose (n + l) l : ℝ) * g ^ l * (1 - g) ^ n =
      g ^ l * (1 - g) ^ (n + l - l) * (Nat.choose (n + l) l : ℝ) := by
    rw [Nat.add_sub_cancel]; ring
  rw [hterm]
  refine le_trans ?_ h.symm.le
  exact Finset.single_le_sum (f := fun m => g ^ m * (1 - g) ^ (n + l - m) * ((n + l).choose m : ℝ))
    (fun m _ => by have : (0:ℝ) ≤ 1 - g := by linarith
                   positivity)
    (Finset.mem_range.mpr (show l < n + l + 1 by omega))

lemma jt_fold (k : ℝ) (L : List ℝ) : ∀ (s0 : ℝ) (w : FockCoordinates) (n : ℕ),
    (L.foldl (fun (s : ℝ × FockCoordinates) tau => (tau, annPower 1 (noJump k (tau - s.1) s.2))) (s0, w)).2 n =
      ((Real.sqrt ((Nat.factorial (n + L.length) : ℝ) / Nat.factorial n) *
        Real.exp (-k / 2 * (((L.foldl (fun (s : ℝ × FockCoordinates) tau =>
          (tau, annPower 1 (noJump k (tau - s.1) s.2))) (s0, w)).1 - s0) * n + (L.sum - L.length * s0))) : ℝ) : ℂ) *
        w (n + L.length) := by
  induction L with
  | nil =>
    intro s0 w n
    simp [Nat.factorial_ne_zero]
  | cons τ L ih =>
    intro s0 w n
    rw [List.foldl_cons, ih]
    simp only [annPower, noJump, List.length_cons, List.sum_cons]
    have hs : Real.sqrt ((Nat.factorial (n + L.length) : ℝ) / Nat.factorial n) *
        Real.sqrt ((Nat.factorial (n + L.length + 1) : ℝ) / Nat.factorial (n + L.length)) =
        Real.sqrt ((Nat.factorial (n + (L.length + 1)) : ℝ) / Nat.factorial n) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      have h1 : ((n + L.length).factorial : ℝ) ≠ 0 := by positivity
      have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
      rw [← add_assoc]
      field_simp
    rw [← hs]
    set T := (L.foldl (fun (s : ℝ × FockCoordinates) tau =>
          (tau, annPower 1 (noJump k (tau - s.1) s.2))) (τ, annPower 1 (noJump k (τ - s0) w))).1 with hT
    have he : Real.exp (-k / 2 * ((T - τ) * n + (L.sum - L.length * τ))) *
        Real.exp (-k * (τ - s0) * ((n + L.length + 1 : ℕ) : ℝ) / 2) =
        Real.exp (-k / 2 * ((T - s0) * n + (τ + L.sum - ((L.length + 1 : ℕ) : ℝ) * s0))) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have he' := congrArg (fun r : ℝ => (r : ℂ)) he
    simp only [Complex.ofReal_mul] at he'
    rw [show n + (L.length + 1) = n + L.length + 1 from rfl] at *
    push_cast at he' ⊢
    rw [← he']
    ring

theorem solution (k t : ℝ) (hk : 0 < k) (ht : 0 < t) (l : ℕ)
    (times : Fin l → ℝ) (hord : Monotone times)
    (hrange : ∀ i, 0 ≤ times i ∧ times i ≤ t) :
    let g := 1 - Real.exp (-k * t)
    0 < trajectoryScalar k times g ∧
    (∀ v : FockCoordinates, fockDomain v →
      fockDomain (jumpTrajectory k t times v) ∧
      jumpTrajectory k t times v = (trajectoryScalar k times g : ℂ) • lossVector g l v) := by
  intro g
  have hkt : 0 < k * t := mul_pos hk ht
  have hexp1 : Real.exp (-k * t) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hexp0 : 0 < Real.exp (-k * t) := Real.exp_pos _
  have hg0 : 0 < g := by simp only [g]; linarith
  have hg1 : g < 1 := by simp only [g]; linarith
  have hsg : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg0
  have hpos : 0 < trajectoryScalar k times g := by
    unfold trajectoryScalar
    have : 0 < Real.sqrt (Nat.factorial l) := Real.sqrt_pos.mpr (by positivity)
    positivity
  refine ⟨hpos, fun v hv => ?_⟩
  have heq : jumpTrajectory k t times v = (trajectoryScalar k times g : ℂ) • lossVector g l v := by
    funext n
    unfold jumpTrajectory
    simp only [noJump]
    rw [jt_fold]
    simp only [List.length_ofFn, List.sum_ofFn, Pi.smul_apply, smul_eq_mul, lossVector]
    set T := ((List.ofFn times).foldl (fun (s : ℝ × FockCoordinates) tau =>
          (tau, annPower 1 (noJump k (tau - s.1) s.2))) (0, v)).1 with hT
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 2
    unfold trajectoryScalar lossCoefficient
    rw [if_pos (Nat.le_add_left l n), Nat.add_sub_cancel]
    have h1g : Real.sqrt (1 - g) ^ n = Real.exp (-k * t * n / 2) := by
      have : (1 - g) = Real.exp (-k * t / 2) ^ 2 := by
        simp only [g]
        rw [← Real.exp_nat_mul]; ring_nf
      rw [this, Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
      ring_nf
    rw [h1g]
    have hfac : Real.sqrt ((Nat.factorial (n + l) : ℝ) / Nat.factorial n) =
        Real.sqrt (Nat.factorial l) * Real.sqrt (Nat.choose (n + l) l : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      have h := Nat.add_choose_mul_factorial_mul_factorial n l
      have h' : ((n + l).choose l : ℝ) * (l.factorial : ℝ) * (n.factorial : ℝ) = ((n + l).factorial : ℝ) := by
        have h3 : ((n + l).choose l : ℝ) * (n.factorial : ℝ) * (l.factorial : ℝ) = ((n + l).factorial : ℝ) := by
          exact_mod_cast h
        rw [← h3]; ring
      have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
      rw [← h']
      field_simp
    rw [hfac]
    have he : Real.exp (-k * (t - T) * n / 2) *
        Real.exp (-k / 2 * ((T - 0) * n + (∑ i, times i - (l : ℝ) * 0))) =
        Real.exp (-k * (∑ i, times i) / 2) * Real.exp (-k * t * n / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hsgl : Real.sqrt g ^ l ≠ 0 := by positivity
    calc Real.exp (-k * (t - T) * n / 2) *
          (Real.sqrt (Nat.factorial l) * Real.sqrt (Nat.choose (n + l) l : ℝ) *
            Real.exp (-k / 2 * ((T - 0) * n + (∑ i, times i - (l : ℝ) * 0))))
        = Real.sqrt (Nat.factorial l) * Real.sqrt (Nat.choose (n + l) l : ℝ) *
          (Real.exp (-k * (t - T) * n / 2) *
            Real.exp (-k / 2 * ((T - 0) * n + (∑ i, times i - (l : ℝ) * 0)))) := by ring
      _ = _ := by
        rw [he]
        field_simp
  refine ⟨?_, heq⟩
  rw [heq]
  unfold fockDomain at hv ⊢
  have hshift : Summable (fun n => Complex.normSq (v (n + l))) := (summable_nat_add_iff l).mpr hv
  refine Summable.of_nonneg_of_le (fun n => Complex.normSq_nonneg _) (fun n => ?_)
    (hshift.mul_left (trajectoryScalar k times g ^ 2))
  simp only [Pi.smul_apply, smul_eq_mul, lossVector, Complex.normSq_mul, Complex.normSq_ofReal]
  have hl := jt_lc_sq_le g hg0.le hg1.le l n
  have hn := Complex.normSq_nonneg (v (n + l))
  have ht2 : 0 ≤ trajectoryScalar k times g ^ 2 := sq_nonneg _
  calc trajectoryScalar k times g * trajectoryScalar k times g *
        (lossCoefficient g l (n + l) * lossCoefficient g l (n + l) * Complex.normSq (v (n + l)))
      = trajectoryScalar k times g ^ 2 * (lossCoefficient g l (n + l) ^ 2 * Complex.normSq (v (n + l))) := by ring
    _ ≤ trajectoryScalar k times g ^ 2 * (1 * Complex.normSq (v (n + l))) := by
        gcongr
    _ = _ := by ring
