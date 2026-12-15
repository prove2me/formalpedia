-- Prove2me | solution 1 for ShapeSOS.ConvexConsistency.sose_limit
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:50:22.444148+00:00
-- url     : https://prove2.me/submissions/d0b3dd20-1cde-4064-99c8-b76b0caa1071

import Definitions.hex_ef.hex_5c.Def_ShapeSOS_ConvexConsistency_Estimators

set_option autoImplicit false
open Filter MeasureTheory
open scoped BigOperators Topology MeasureTheory
open ShapeSOS.ConvexConsistency MvPolynomial

noncomputable def B1 : Box 1 := ⟨fun _ => 0, fun _ => 1, fun _ => by norm_num⟩

lemma deg0 (q : Poly 1) (hq : q.totalDegree ≤ 0) : q = C (coeff 0 q) :=
  totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hq)


theorem solution : ¬ (∀ (n : ℕ) (hn : 0 < n) (B : Box n) (m d r : ℕ)
    (xs : ℕ → Vec n) (ys : ℕ → ℝ) (hxs : ∀ i < m, xs i ∈ B.carrier)
    (hident : Identifiable m d xs),
    (∀ gbar : Poly n, Minimizes (convexClass B d) (empiricalLoss m xs ys) gbar →
      ∀ gtilde : ℕ → Poly n,
        (∀ᶠ d' in atTop, Minimizes (convexSOSFeasible B d' r)
          (empiricalLoss m xs ys) (gtilde d')) →
        Tendsto (fun d' => uniformError B.carrier (value gbar) (value (gtilde d')))
          atTop (𝓝 0)) ∧
    (∀ (K : DerivativeBounds n) (f : Vec n → ℝ), K.oneSided →
      HasBoundedDerivatives B K f →
      ∀ hbar : Poly n, Minimizes (printedDerivativeClass B K f d)
        (empiricalLoss m xs ys) hbar →
      ∀ htilde : ℕ → Poly n,
        (∀ᶠ d' in atTop, Minimizes (derivativeSOSFeasible B K d' r)
          (empiricalLoss m xs ys) (htilde d')) →
        Tendsto (fun d' => uniformError B.carrier (value hbar) (value (htilde d')))
          atTop (𝓝 0))) := by
  intro h
  have hxs : ∀ i : ℕ, i < 2 → (fun _ => ((i:ℕ):ℝ) : Vec 1) ∈ B1.carrier := by
    intro i hi j
    simp only [B1]
    interval_cases i <;> norm_num
  have hident : Identifiable (n := 1) 2 0 (fun i _ => (i:ℝ)) := by
    intro p q hp hq hv
    rw [deg0 p hp, deg0 q hq]
    have := hv 0 (by norm_num)
    rw [deg0 p hp, deg0 q hq] at this
    simp [value] at this
    rw [this]
  have H := (h 1 one_pos B1 2 0 0 (fun i _ => (i:ℝ)) (fun i => (i:ℝ)) hxs hident).1
    (C (1/2)) ?_ (fun _ => X 0) ?_
  · have hconst : uniformError B1.carrier (value (C (1/2) : Poly 1)) (value (X 0)) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds H
    have hbdd : BddAbove ((fun x => |value (C (1/2) : Poly 1) x - value (X 0) x|) '' B1.carrier) := by
      refine ⟨1/2, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have := hx 0
      simp only [B1] at this
      simp only [value, eval_C, eval_X]
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have hmem : (fun _ => (0:ℝ)) ∈ B1.carrier := by intro j; simp [B1]
    have := le_csSup hbdd ⟨_, hmem, rfl⟩
    unfold uniformError at hconst
    rw [hconst] at this
    simp [value] at this
    norm_num at this
  · refine ⟨⟨by simp, ?_⟩, ?_⟩
    · have hv : value (C (1/2) : Poly 1) = fun _ => 1/2 := by funext x; simp [value]
      rw [hv]
      refine convexOn_const _ ?_
      intro x hx y hy a b ha hb hab i
      have h1 := hx i; have h2 := hy i
      simp only [B1] at *
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    · intro q hq
      rw [deg0 q hq.1]
      simp [empiricalLoss, value, Finset.sum_range_succ]
      nlinarith [sq_nonneg (coeff 0 q - 1/2)]
  · refine Filter.eventually_atTop.2 ⟨1, fun d' hd' => ?_⟩
    refine ⟨⟨?_, 0, 0, ?_, ?_, ?_⟩, ?_⟩
    · simpa using hd'
    · exact ⟨⟨0, 0, by ext i j; simp⟩, fun _ _ => Or.inl rfl⟩
    · intro j; exact ⟨⟨0, 0, by ext i k; simp⟩, fun _ _ => Or.inl rfl⟩
    · intro a b
      obtain rfl := Fin.fin_one_eq_zero a
      obtain rfl := Fin.fin_one_eq_zero b
      simp [RobustPMI.Hierarchy.hessian, pderiv_X]
    · intro q _
      have : empiricalLoss 2 (fun i _ => (i:ℝ)) (fun i => (i:ℝ)) (X 0 : Poly 1) = 0 := by
        simp [empiricalLoss, value, Finset.sum_range_succ]
      rw [this]
      exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
