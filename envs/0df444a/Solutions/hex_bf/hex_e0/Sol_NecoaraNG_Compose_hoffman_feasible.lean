-- Prove2me | solution 1 for NecoaraNG.Compose.hoffman_feasible
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:43.778664+00:00
-- url     : https://prove2.me/submissions/5242a83a-e473-4bf8-af14-d6392f65319c

import Mathlib
import Definitions.hex_38.hex_9a.Def_NecoaraNG_Compose_Setting

/-!
Necoara, Nesterov and Glineur, proof of Theorem 8: for feasible `x` and `x̄ = [x]_{X*}`,
`‖x - x̄‖ ≤ θ ‖A x - A x̄‖`.

Write `X = {x | C x ≤ d}`, `f = g ∘ A` and `P = {z | A z = A x*, C z ≤ d}`.

* `A` is constant on the optimal set `X*`: if `z ∈ X*` and `A z ≠ A x*`, the midpoint of `z`
  and `x*` is feasible and strict convexity of `g` makes its value strictly smaller than the
  optimal value.
* Every point of `P` is optimal, because its value is `g (A x*)`.  Hence a nearest point `x̄` of
  `X*` to `x` is a nearest point of `P` to `x`, and the Hoffman inequality applies to `(x, x̄)`.
* For feasible `x` the residual `[C x - d]₊` is zero, so the right-hand side of the Hoffman
  inequality is `θ ‖A x - A x*‖ = θ ‖A x - A x̄‖`.
-/

open scoped InnerProductSpace

open NecoaraNG.Compose

/-- Every minimiser of `g ∘ A` over the polyhedron has the same image under `A` as `xstar`:
otherwise the midpoint would be feasible with a strictly smaller value. -/
private theorem image_eq_of_mem_optSet {n m p : ℕ}
    (A : NecoaraNG.Chain.E n →L[ℝ] NecoaraNG.Chain.E m)
    (C : NecoaraNG.Chain.E n →L[ℝ] NecoaraNG.Chain.E p) (d : NecoaraNG.Chain.E p)
    (g : NecoaraNG.Chain.E m → ℝ) (σg : ℝ) (hσg : 0 < σg)
    (hg : StrongConvexOn Set.univ σg g) (xstar z : NecoaraNG.Chain.E n)
    (hxstar : xstar ∈ NecoaraNG.Chain.optSet (polyhedron C d) (fun x => g (A x)))
    (hz : z ∈ NecoaraNG.Chain.optSet (polyhedron C d) (fun x => g (A x))) :
    A z = A xstar := by
  by_contra hne
  have hsc : StrictConvexOn ℝ Set.univ g := hg.strictConvexOn hσg
  obtain ⟨hzX, hzmin⟩ := hz
  obtain ⟨hsX, hsmin⟩ := hxstar
  -- the midpoint is feasible
  have hmid : ((1 : ℝ) / 2) • z + ((1 : ℝ) / 2) • xstar ∈ polyhedron C d := by
    intro i
    have h1 : C z i ≤ d i := hzX i
    have h2 : C xstar i ≤ d i := hsX i
    have hC : C (((1 : ℝ) / 2) • z + ((1 : ℝ) / 2) • xstar) i
        = (1 / 2) * C z i + (1 / 2) * C xstar i := by
      rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul]
    rw [hC]
    linarith
  -- strict convexity at the midpoint of the two images
  have hlt : g (((1 : ℝ) / 2) • A z + ((1 : ℝ) / 2) • A xstar)
      < (1 / 2) * g (A z) + (1 / 2) * g (A xstar) := by
    have := hsc.2 (Set.mem_univ (A z)) (Set.mem_univ (A xstar)) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
    simpa only [smul_eq_mul] using this
  -- optimality of `xstar` against the midpoint, and of `z` against `xstar`
  have h3 : g (A xstar) ≤ g (A (((1 : ℝ) / 2) • z + ((1 : ℝ) / 2) • xstar)) :=
    hsmin _ hmid
  have h4 : g (A z) ≤ g (A xstar) := hzmin _ hsX
  rw [map_add, map_smul, map_smul] at h3
  linarith

theorem solution {n m p : ℕ} (A : NecoaraNG.Chain.E n →L[ℝ] NecoaraNG.Chain.E m) (hA : A ≠ 0) (C : NecoaraNG.Chain.E n →L[ℝ] NecoaraNG.Chain.E p)
    (d : NecoaraNG.Chain.E p) (g : NecoaraNG.Chain.E m → ℝ) (hgdiff : ∀ u, DifferentiableAt ℝ g u) (σg Lg : ℝ) (hσg : 0 < σg)
    (hg : StrongConvexOn Set.univ σg g)
    (hLg : ∀ u v, ‖gradient g u - gradient g v‖ ≤ Lg * ‖u - v‖)
    (xstar : NecoaraNG.Chain.E n) (hxstar : xstar ∈ NecoaraNG.Chain.optSet (polyhedron C d) (fun x => g (A x)))
    (θ : ℝ) (hθ : 0 < θ) (hHoff : IsHoffmanConst A C (A xstar) d θ) :
    ∀ x ∈ polyhedron C d, ∀ xbar, NecoaraNG.Chain.IsNearest (NecoaraNG.Chain.optSet (polyhedron C d) (fun x => g (A x))) x xbar →
      ‖x - xbar‖ ≤ θ * ‖A x - A xbar‖ := by
  intro x hx xbar hxbar
  obtain ⟨hbarOpt, hbarMin⟩ := hxbar
  -- the nearest optimal point has the same image under `A` as `xstar`
  have hAbar : A xbar = A xstar :=
    image_eq_of_mem_optSet A C d g σg hσg hg xstar xbar hxstar hbarOpt
  -- `xbar` is also a nearest point of the Hoffman polyhedron `{z | A z = A xstar, C z ≤ d}`
  have hnear : NecoaraNG.Chain.IsNearest {z | A z = A xstar ∧ ∀ i, C z i ≤ d i} x xbar := by
    have hmem : xbar ∈ {z | A z = A xstar ∧ ∀ i, C z i ≤ d i} := ⟨hAbar, hbarOpt.1⟩
    have hmin : ∀ z ∈ {z | A z = A xstar ∧ ∀ i, C z i ≤ d i}, ‖x - xbar‖ ≤ ‖x - z‖ := by
      intro z hz
      -- every point of that polyhedron is optimal, so minimality over the optimal set applies
      have hzval : ∀ y ∈ polyhedron C d, g (A z) ≤ g (A y) := by
        intro y hy
        have hy' : g (A xstar) ≤ g (A y) := hxstar.2 y hy
        rw [hz.1]
        exact hy'
      have hzopt : z ∈ NecoaraNG.Chain.optSet (polyhedron C d) (fun x => g (A x)) :=
        ⟨hz.2, hzval⟩
      exact hbarMin z hzopt
    exact ⟨hmem, hmin⟩
  have h := hHoff x xbar hnear
  -- the inequality residual vanishes at a feasible point
  have hpos : posPart (C x - d) = 0 := by
    ext i
    have hi : C x i ≤ d i := hx i
    show max ((C x - d) i) 0 = 0
    rw [PiLp.sub_apply]
    exact max_eq_right (by linarith)
  rw [hpos, norm_zero] at h
  have hsqrt : Real.sqrt (‖A x - A xstar‖ ^ 2 + (0 : ℝ) ^ 2) = ‖A x - A xstar‖ := by
    rw [zero_pow two_ne_zero, add_zero]
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hsqrt] at h
  rw [hAbar]
  exact h
