-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.measurableBoundedFixedPointVariationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:37:09.632972+00:00
-- url     : https://prove2.me/submissions/f8f7460c-7b73-4e1c-8f51-5e5bf84f27b3

import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
open Filter Set MeasureTheory
open scoped ENNReal Topology
set_option autoImplicit false

private theorem varAddBound (f g : ℝ → ℝ) :
    eVariationOn (f + g) univ ≤ eVariationOn f univ + eVariationOn g univ := by
  apply iSup_le
  rintro ⟨n, u, hu, hU⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n,
        (edist (f (u (i+1))) (f (u i)) + edist (g (u (i+1))) (g (u i))) := by
      apply Finset.sum_le_sum
      intro i hi
      simp_rw [Pi.add_apply, edist_dist, Real.dist_eq,
        ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [show f (u (i+1)) + g (u (i+1)) - (f (u i)+g (u i)) =
        (f (u (i+1))-f (u i)) + (g (u (i+1))-g (u i)) by ring]
      exact abs_add_le _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (eVariationOn.sum_le hu hU) (eVariationOn.sum_le hu hU)

private theorem pointwiseLimitVarBound (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (C : ℝ≥0∞)
    (hF : ∀ n, eVariationOn (F n) univ ≤ C)
    (hLim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    eVariationOn f univ ≤ C := by
  apply iSup_le
  rintro ⟨n, u, hu, hU⟩
  have hT : Tendsto (fun k : ℕ => ∑ i ∈ Finset.range n,
      edist (F k (u (i+1))) (F k (u i))) atTop
      (𝓝 (∑ i ∈ Finset.range n, edist (f (u (i+1))) (f (u i)))) := by
    refine tendsto_finsetSum _ (fun i hi => ?_)
    exact (hLim (u (i+1))).edist (hLim (u i))
  exact le_of_tendsto hT <| Eventually.of_forall fun k =>
    (eVariationOn.sum_le hu hU).trans (hF k)

theorem solution
    (T : (ℝ → ℝ) → ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hTM : ∀ g, Measurable g → Measurable (T g))
    (hNorm : ∀ (g : ℝ → ℝ) (L : ℝ), Measurable g → 0 ≤ L → (∀ x, |g x| ≤ L) →
      ∀ x, |T g x| ≤ r*L)
    (hLip : ∀ (g h : ℝ → ℝ) (A C D : ℝ), Measurable g → Measurable h →
      0 ≤ D → (∀ x, |g x| ≤ A) → (∀ x, |h x| ≤ C) → (∀ x, |g x-h x| ≤ D) →
      ∀ x, |T g x - T h x| ≤ r*D)
    (hTV : ∀ (g : ℝ → ℝ) (L V : ℝ), Measurable g → 0 ≤ L → 0 ≤ V → (∀ x, |g x| ≤ L) →
      eVariationOn g univ ≤ ENNReal.ofReal V → eVariationOn (T g) univ ≤ ENNReal.ofReal (r*V))
    (B Z : ℝ → ℝ) (hBm : Measurable B) (hZm : Measurable Z) (L M V : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hB : ∀ x, |B x| ≤ L) (hZ : ∀ x, |Z x| ≤ M)
    (hBV : eVariationOn B univ ≤ ENNReal.ofReal V)
    (hEq : Z = B + T Z) :
    eVariationOn Z univ ≤ ENNReal.ofReal (V/(1-r)) := by
  let U : ℕ → ℝ → ℝ := Nat.rec 0 (fun _ g => B + T g)
  let C := L/(1-r)
  let D := V/(1-r)
  have hden : 0 < 1-r := sub_pos.mpr hr1
  have hC : 0 ≤ C := div_nonneg hL hden.le
  have hD : 0 ≤ D := div_nonneg hV hden.le
  have hCeq : L + r*C = C := by
    have h := (div_eq_iff hden.ne').1 (show C = L/(1-r) by rfl)
    nlinarith
  have hDeq : V + r*D = D := by
    have h := (div_eq_iff hden.ne').1 (show D = V/(1-r) by rfl)
    nlinarith
  have hUm (n : ℕ) : Measurable (U n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact hBm.add (hTM (U n) ih)
  have hUC (n : ℕ) (x : ℝ) : |U n x| ≤ C := by
    induction n generalizing x with
    | zero => simpa [U] using hC
    | succ n ih =>
      change |B x + T (U n) x| ≤ C
      exact (abs_add_le _ _).trans ((add_le_add (hB x) (hNorm (U n) C (hUm n) hC ih x)).trans_eq hCeq)
  have hUV (n : ℕ) : eVariationOn (U n) univ ≤ ENNReal.ofReal D := by
    induction n with
    | zero => simp [U, eVariationOn]
    | succ n ih =>
      change eVariationOn (B + T (U n)) univ ≤ ENNReal.ofReal D
      calc
        _ ≤ eVariationOn B univ + eVariationOn (T (U n)) univ := varAddBound _ _
        _ ≤ ENNReal.ofReal V + ENNReal.ofReal (r*D) :=
          add_le_add hBV (hTV (U n) C D (hUm n) hC hD (hUC n) ih)
        _ = ENNReal.ofReal D := by rw [← ENNReal.ofReal_add hV (mul_nonneg hr hD), hDeq]
  have hUD (n : ℕ) (x : ℝ) : |U n x - Z x| ≤ r^n*M := by
    induction n generalizing x with
    | zero => simpa [U] using hZ x
    | succ n ih =>
      have hzx : Z x = B x + T Z x := congrFun hEq x
      change |B x + T (U n) x - Z x| ≤ r^(n+1)*M
      rw [hzx, add_sub_add_left_eq_sub]
      have h := hLip (U n) Z C M (r^n*M) (hUm n) hZm (mul_nonneg (pow_nonneg hr _) hM) (hUC n) hZ ih x
      rw [pow_succ']
      exact h.trans_eq (mul_assoc r (r^n) M).symm
  apply pointwiseLimitVarBound U Z (ENNReal.ofReal D) hUV
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  apply squeeze_zero (fun _ => abs_nonneg _) (fun n => hUD n x)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const M


