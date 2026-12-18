-- Prove2me | solution 1 for CarbonPricingTraffic.proposition_4_2_monomial
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:48:18.768632+00:00
-- url     : https://prove2.me/submissions/b77ad28f-6516-442b-af63-92e4f2048f92

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

open CarbonPricingTraffic in
theorem solution {ι E : Type} [Fintype ι] [Fintype E] (δ : E → ι → ℝ)
    (hδ : ∀ e k, 0 ≤ δ e k) (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) (κ : ℝ) (hκ : 0 ≤ κ) :
    IsConvexPotential (Set.Ici 0)
        (fun x : ι → ℝ => ∑ e, a e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1))
        (fun x k => ∑ e, δ e k * (a e * (∑ l, δ e l * x l) ^ κ)) ∧
      PosHomogeneous (fun x : ι → ℝ => ∑ e, a e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1)) (κ + 1) ∧
      PosHomogeneous (fun (x : ι → ℝ) (k : ι) => ∑ e, δ e k * (a e * (∑ l, δ e l * x l) ^ κ)) κ ∧
      ∀ x ∈ Set.Ici (0 : ι → ℝ), 0 ≤ ∑ e, a e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1) := by
  classical
  have hκ1 : (0 : ℝ) < κ + 1 := by linarith
  have h1p : (1 : ℝ) ≤ κ + 1 := by linarith
  set L : E → (ι → ℝ) →L[ℝ] ℝ := fun e => ∑ k, δ e k • ContinuousLinearMap.proj k with hL
  have hLx : ∀ e x, L e x = ∑ k, δ e k * x k := by
    intro e x
    simp [hL, ContinuousLinearMap.sum_apply, smul_eq_mul]
  have hLnn : ∀ e, ∀ x ∈ Set.Ici (0 : ι → ℝ), 0 ≤ L e x := by
    intro e x hx
    rw [hLx]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hδ e k) (hx k)
  have hΨeq : (fun x : ι → ℝ => ∑ e, a e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1)) =
      fun x => ∑ e, a e / (κ + 1) * (L e x) ^ (κ + 1) := by
    funext x; simp only [hLx]
  -- derivative of each term
  have hterm : ∀ e x, HasFDerivAt (fun x => a e / (κ + 1) * (L e x) ^ (κ + 1))
      ((a e / (κ + 1)) • (((κ + 1) * (L e x) ^ κ) • L e)) x := by
    intro e x
    have h := (Real.hasDerivAt_rpow_const (x := L e x) (Or.inr h1p)).comp_hasFDerivAt x
      (L e).hasFDerivAt
    rw [add_sub_cancel_right] at h
    exact h.const_mul (a e / (κ + 1))
  have hD : ∀ x, HasFDerivAt (fun x => ∑ e, a e / (κ + 1) * (L e x) ^ (κ + 1))
      (∑ e, (a e / (κ + 1)) • (((κ + 1) * (L e x) ^ κ) • L e)) x := by
    intro x
    exact HasFDerivAt.fun_sum fun e _ => hterm e x
  have hU : UniqueDiffOn ℝ (Set.Ici (0 : ι → ℝ)) := by
    refine uniqueDiffOn_convex (convex_Ici (0 : ι → ℝ)) ⟨fun _ => 1, ?_⟩
    rw [mem_interior]
    refine ⟨Set.pi Set.univ (fun _ => Set.Ioi 0), fun y hy => ?_,
      isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
    exact fun i => (hy i (Set.mem_univ i)).le
  refine ⟨⟨⟨?_, fun x hx k => ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · rw [hΨeq]; exact fun x _ => (hD x).differentiableAt.differentiableWithinAt
  · rw [hΨeq, (hD x).hasFDerivWithinAt.fderivWithin (hU x hx)]
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hLx e x]
    have : L e (Pi.single k 1) = δ e k := by
      rw [hLx]
      simp [Pi.single_apply]
    rw [this]
    field_simp
  · rw [hΨeq]
    refine ⟨convex_Ici 0, fun x hx y hy s t hs ht hst => ?_⟩
    have hterm' : ∀ e, a e / (κ + 1) * (L e (s • x + t • y)) ^ (κ + 1) ≤
        s * (a e / (κ + 1) * (L e x) ^ (κ + 1)) + t * (a e / (κ + 1) * (L e y) ^ (κ + 1)) := by
      intro e
      have hc := (convexOn_rpow h1p).2 (Set.mem_Ici.2 (hLnn e x hx)) (Set.mem_Ici.2 (hLnn e y hy))
        hs ht hst
      simp only [smul_eq_mul] at hc
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hae : 0 ≤ a e / (κ + 1) := div_nonneg (ha e) hκ1.le
      nlinarith [mul_le_mul_of_nonneg_left hc hae]
    calc ∑ e, a e / (κ + 1) * (L e (s • x + t • y)) ^ (κ + 1)
        ≤ ∑ e, (s * (a e / (κ + 1) * (L e x) ^ (κ + 1)) + t * (a e / (κ + 1) * (L e y) ^ (κ + 1))) :=
          Finset.sum_le_sum fun e _ => hterm' e
      _ = s • ∑ e, a e / (κ + 1) * (L e x) ^ (κ + 1) + t • ∑ e, a e / (κ + 1) * (L e y) ^ (κ + 1) := by
          simp only [smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib]
  · intro c hc x hx
    simp only [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hl : ∑ k, δ e k * (c • x) k = c * ∑ k, δ e k * x k := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hnn : 0 ≤ ∑ k, δ e k * x k := by rw [← hLx]; exact hLnn e x hx
    rw [hl, Real.mul_rpow hc.le hnn]
    ring
  · intro c hc x hx
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hl : ∑ l, δ e l * (c * x l) = c * ∑ l, δ e l * x l := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hnn : 0 ≤ ∑ l, δ e l * x l := by rw [← hLx]; exact hLnn e x hx
    rw [hl, Real.mul_rpow hc.le hnn]
    ring
  · intro x hx
    refine Finset.sum_nonneg fun e _ => mul_nonneg (div_nonneg (ha e) hκ1.le) ?_
    have hnn : 0 ≤ ∑ k, δ e k * x k := by rw [← hLx]; exact hLnn e x hx
    exact Real.rpow_nonneg hnn _
