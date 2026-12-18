-- Prove2me | solution 1 for MatDiffQ.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:15:31.627711+00:00
-- url     : https://prove2.me/submissions/80a61e0d-af06-496b-a7d8-9df6672631bd

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Matrix
open scoped Matrix.Norms.L2Operator
open MatDiffQ

section aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def entryL (i j : ι) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private lemma entryL_apply (i j : ι) (M : Matrix ι ι ℂ) : entryL i j M = M i j := rfl

private lemma entry_deriv {f : ℝ → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (i j : ι) : HasDerivAt (fun s => f s i j) (f' i j) t :=
  (entryL i j).hasFDerivAt.comp_hasDerivAt t hf

private lemma entry_cont {f : ℝ → Matrix ι ι ℂ} (hf : Continuous f) (i j : ι) :
    Continuous (fun s => f s i j) :=
  (entryL i j).continuous.comp hf

private lemma mat_of_entries {Y : ℝ → Matrix ι ι ℂ} {Y' : Matrix ι ι ℂ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun u => Y u i j) (Y' i j) s t) :
    HasDerivWithinAt Y Y' s t := by
  have hY : Y = fun u => ∑ i, ∑ j, (Y u i j) • Matrix.single i j (1 : ℂ) := by
    funext u
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Y u)]
    congr 1; funext i; congr 1; funext j
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hY' : Y' = ∑ i, ∑ j, (Y' i j) • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Y']
    congr 1; funext i; congr 1; funext j
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hY, hY']
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.fun_sum
  intro j _
  exact (h i j).smul_const _

private lemma expT_eq (u : ℝ) (Y : Matrix ι ι ℂ) : expT u Y = NormedSpace.exp (u • Y) := by
  unfold expT mexp
  rw [Complex.coe_smul]

private lemma expT_deriv (Y : Matrix ι ι ℂ) (u : ℝ) :
    HasDerivAt (fun s => expT s Y) (Y * expT u Y) u := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) Y u
  simp only [← expT_eq] at h
  exact h

private lemma expT_deriv' (Y : Matrix ι ι ℂ) (u : ℝ) :
    HasDerivAt (fun s => expT s Y) (expT u Y * Y) u := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y u
  simp only [← expT_eq] at h
  exact h

private lemma expT_zero (Y : Matrix ι ι ℂ) : expT 0 Y = 1 := by
  simp [expT, mexp]

end aux

section main

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A B C D : Matrix ι ι ℂ)

/-- the integrand `f(u) = e^{uA†} C e^{uB}` -/
private noncomputable def fI (u : ℝ) : Matrix ι ι ℂ := expT u Aᴴ * C * expT u B

private lemma fI_deriv (u : ℝ) : HasDerivAt (fI A B C) (Aᴴ * fI A B C u + fI A B C u * B) u := by
  have h := ((expT_deriv Aᴴ u).mul_const C).mul (expT_deriv' B u)
  have e : Aᴴ * expT u Aᴴ * C * expT u B + expT u Aᴴ * C * (expT u B * B) =
      Aᴴ * fI A B C u + fI A B C u * B := by simp only [fI, Matrix.mul_assoc]
  rw [e] at h
  exact h

private lemma fI_cont : Continuous (fI A B C) :=
  continuous_iff_continuousAt.2 (fun u => (fI_deriv A B C u).continuousAt)

private lemma fI_zero : fI A B C 0 = C := by simp [fI, expT_zero]

private lemma solX_eq (t : ℝ) :
    solX A B C D t = matInt (fI A B C) 0 t + expT t Aᴴ * D * expT t B := by
  unfold solX
  congr 1
  ext i j
  unfold matInt
  have := intervalIntegral.integral_comp_sub_left (fun x => fI A B C x i j) t (a := 0) (b := t)
  simp only [sub_self, sub_zero] at this
  exact this

private lemma int_entry_cont (i j : ι) : Continuous (fun u => fI A B C u i j) :=
  entry_cont (fI_cont A B C) i j

private lemma key (t : ℝ) : Aᴴ * matInt (fI A B C) 0 t + matInt (fI A B C) 0 t * B + C = fI A B C t := by
  have hFTC : ∀ i j, ∫ u in (0 : ℝ)..t, (Aᴴ * fI A B C u + fI A B C u * B) i j =
      fI A B C t i j - fI A B C 0 i j := by
    intro i j
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      exact entry_deriv (fI_deriv A B C x) i j
    · apply Continuous.intervalIntegrable
      exact entry_cont ((continuous_const.mul (fI_cont A B C)).add
        ((fI_cont A B C).mul continuous_const)) i j
  ext i j
  have hint : ∀ k l, IntervalIntegrable (fun u => fI A B C u k l) MeasureTheory.volume 0 t :=
    fun k l => (int_entry_cont A B C k l).intervalIntegrable _ _
  have e1 : (Aᴴ * matInt (fI A B C) 0 t) i j = ∫ u in (0 : ℝ)..t, (Aᴴ * fI A B C u) i j := by
    simp only [Matrix.mul_apply, matInt]
    rw [intervalIntegral.integral_finsetSum (fun k _ => (hint k j).const_mul _)]
    apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul]
  have e2 : (matInt (fI A B C) 0 t * B) i j = ∫ u in (0 : ℝ)..t, (fI A B C u * B) i j := by
    simp only [Matrix.mul_apply, matInt]
    rw [intervalIntegral.integral_finsetSum (fun k _ => (hint i k).mul_const _)]
    apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_mul_const]
  have hi1 : IntervalIntegrable (fun u => (Aᴴ * fI A B C u) i j) MeasureTheory.volume 0 t :=
    (entry_cont (continuous_const.mul (fI_cont A B C)) i j).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u => (fI A B C u * B) i j) MeasureTheory.volume 0 t :=
    (entry_cont ((fI_cont A B C).mul continuous_const) i j).intervalIntegrable _ _
  have h3 := hFTC i j
  simp only [Matrix.add_apply] at h3
  rw [intervalIntegral.integral_add hi1 hi2] at h3
  rw [Matrix.add_apply, Matrix.add_apply, e1, e2, h3, fI_zero]
  ring

private lemma solX_deriv (t : ℝ) :
    HasDerivAt (solX A B C D) (Aᴴ * solX A B C D t + solX A B C D t * B + C) t := by
  have hF : HasDerivAt (fun s => matInt (fI A B C) 0 s) (fI A B C t) t := by
    have h : ∀ i j, HasDerivWithinAt (fun s => matInt (fI A B C) 0 s i j) (fI A B C t i j)
        Set.univ t := by
      intro i j
      rw [hasDerivWithinAt_univ]
      have hc := int_entry_cont A B C i j
      exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    exact hasDerivWithinAt_univ.1 (mat_of_entries h)
  have hE : HasDerivAt (fun s => expT s Aᴴ * D * expT s B)
      (Aᴴ * expT t Aᴴ * D * expT t B + expT t Aᴴ * D * (expT t B * B)) t :=
    ((expT_deriv Aᴴ t).mul_const D).fun_mul (expT_deriv' B t)
  have hX : HasDerivAt (fun s => matInt (fI A B C) 0 s + expT s Aᴴ * D * expT s B)
      (fI A B C t + (Aᴴ * expT t Aᴴ * D * expT t B + expT t Aᴴ * D * (expT t B * B))) t :=
    hF.fun_add hE
  have hfun : solX A B C D = fun s => matInt (fI A B C) 0 s + expT s Aᴴ * D * expT s B := by
    funext s; exact solX_eq A B C D s
  have e : fI A B C t + (Aᴴ * expT t Aᴴ * D * expT t B + expT t Aᴴ * D * (expT t B * B)) =
      Aᴴ * solX A B C D t + solX A B C D t * B + C := by
    rw [solX_eq A B C D t, ← key A B C t]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [e] at hX
  exact hX.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => solX_eq A B C D s))


private lemma vlip : LipschitzWith (‖Aᴴ‖₊ + ‖B‖₊) (fun X : Matrix ι ι ℂ => Aᴴ * X + X * B + C) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have h : Aᴴ * x + x * B + C - (Aᴴ * y + y * B + C) = Aᴴ * (x - y) + (x - y) * B := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [h]
  calc ‖Aᴴ * (x - y) + (x - y) * B‖ ≤ ‖Aᴴ * (x - y)‖ + ‖(x - y) * B‖ := norm_add_le _ _
    _ ≤ ‖Aᴴ‖ * ‖x - y‖ + ‖x - y‖ * ‖B‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = ((‖Aᴴ‖₊ + ‖B‖₊ : NNReal) : ℝ) * ‖x - y‖ := by push_cast; ring

private lemma solX_zero : solX A B C D 0 = D := by
  rw [solX_eq]
  have h0 : matInt (fI A B C) 0 0 = 0 := by
    ext i j; simp [matInt]
  rw [h0, expT_zero, expT_zero]
  simp

private lemma uniq (Y : ℝ → Matrix ι ι ℂ) (hY0 : Y 0 = D)
    (hY : ∀ t, 0 ≤ t → ∀ i j, HasDerivWithinAt (fun s => Y s i j)
      ((Aᴴ * Y t + Y t * B + C) i j) (Set.Ici 0) t) (t : ℝ) (ht : 0 ≤ t) :
    Y t = solX A B C D t := by
  have hYm : ∀ x, 0 ≤ x → HasDerivWithinAt Y (Aᴴ * Y x + Y x * B + C) (Set.Ici 0) x :=
    fun x hx => mat_of_entries (hY x hx)
  have key2 := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ X => Aᴴ * X + X * B + C) (s := fun _ => Set.univ) (K := ‖Aᴴ‖₊ + ‖B‖₊)
    (f := Y) (g := solX A B C D) (a := 0) (b := t)
    (fun _ _ => (vlip A B C).lipschitzOnWith)
    (fun x hx => ((hYm x hx.1).continuousWithinAt).mono Set.Icc_subset_Ici_self)
    (fun x hx => (hYm x hx.1).mono (Set.Ici_subset_Ici.2 hx.1))
    (fun _ _ => Set.mem_univ _)
    (fun x _ => (solX_deriv A B C D x).continuousAt.continuousWithinAt)
    (fun x _ => (solX_deriv A B C D x).hasDerivWithinAt)
    (fun _ _ => Set.mem_univ _)
    (by rw [hY0, solX_zero])
  exact key2 ⟨ht, le_rfl⟩

end main

/-- **Eq. (2)** (arXiv:2605.16195v1, p. 2). For time-independent `A, B`, the matrix
`X(t) = ∫₀ᵗ ds e^{(t−s)A†} C e^{(t−s)B} + e^{tA†} D e^{tB}` satisfies `X(0) = D` and
`dX/dt = A†X + XB + C` (Eq. (1)), and it is the unique solution on `[0, ∞)`: every `Y` with
`Y(0) = D` solving Eq. (1) on `[0, ∞)` equals `X` there. Derivatives are entrywise. -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (A B C D : Matrix ι ι ℂ) :
    solX A B C D 0 = D ∧
    (∀ t : ℝ, ∀ i j, HasDerivAt (fun s => solX A B C D s i j)
      ((Aᴴ * solX A B C D t + solX A B C D t * B + C) i j) t) ∧
    (∀ Y : ℝ → Matrix ι ι ℂ, Y 0 = D →
      (∀ t, 0 ≤ t → ∀ i j, HasDerivWithinAt (fun s => Y s i j)
        ((Aᴴ * Y t + Y t * B + C) i j) (Set.Ici 0) t) →
      ∀ t, 0 ≤ t → Y t = solX A B C D t) := by
  refine ⟨solX_zero A B C D, fun t i j => entry_deriv (solX_deriv A B C D t) i j, ?_⟩
  intro Y hY0 hY t ht
  exact uniq A B C D Y hY0 hY t ht
