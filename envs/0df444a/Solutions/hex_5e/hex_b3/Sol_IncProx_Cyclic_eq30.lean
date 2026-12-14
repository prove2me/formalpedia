-- Prove2me | solution 1 for IncProx.Cyclic.eq30
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:29:43.562399+00:00
-- url     : https://prove2.me/submissions/e880c25b-2888-48ae-8984-66c28034fea5

import Mathlib
import Definitions.hex_5c.hex_fa.Def_IncProx_Cyclic_Basic

open IncProx.Cyclic

namespace IncProxEq30Aux

/-- Variational inequality for a nearest point `p` of a convex set `X` to `u`:
`⟪u - p, y - p⟫ ≤ 0` for every `y ∈ X`. -/
theorem proj_inner_le {n : ℕ} {X : Set (Vec n)} (hX : Convex ℝ X) {u p : Vec n}
    (hp : IsProj X u p) : ∀ y ∈ X, inner ℝ (u - p) (y - p) ≤ 0 := by
  obtain ⟨hpX, hmin⟩ := hp
  have hne : Nonempty X := ⟨⟨p, hpX⟩⟩
  have hbdd : BddBelow (Set.range fun w : X => ‖u - (w : Vec n)‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  -- the nearest point realizes the infimum of the distances from `u` to `X`
  have h : ‖u - p‖ = ⨅ w : X, ‖u - (w : Vec n)‖ :=
    le_antisymm (le_ciInf fun w => hmin w w.2) (ciInf_le hbdd (⟨p, hpX⟩ : X))
  exact (norm_eq_iInf_iff_real_inner_le_zero hX hpX).1 h

/-- A nearest point `p` of a convex set `X` to `u` is at least as close as `u` to every point
of `X`: `‖p - y‖² ≤ ‖u - y‖²` for `y ∈ X`. -/
theorem proj_norm_sq_le {n : ℕ} {X : Set (Vec n)} (hX : Convex ℝ X) {u p : Vec n}
    (hp : IsProj X u p) {y : Vec n} (hy : y ∈ X) : ‖p - y‖ ^ 2 ≤ ‖u - y‖ ^ 2 := by
  have hv : inner ℝ (u - p) (y - p) ≤ 0 := proj_inner_le hX hp y hy
  have key : ‖u - y‖ ^ 2 = ‖u - p‖ ^ 2 - 2 * inner ℝ (u - p) (y - p) + ‖p - y‖ ^ 2 := by
    have e1 : u - y = (u - p) - (y - p) := by abel
    rw [e1, norm_sub_sq_real, norm_sub_rev y p]
  linarith [sq_nonneg ‖u - p‖]

end IncProxEq30Aux

theorem solution {n m : ℕ} (P : Problem n m) (hP : P.Standing) (A : Alg) (hA : A = .a19 ∨ A = .a20)
    (i : Fin m) (a c : ℝ) (ha : 0 < a) (x z gF gH x' : Vec n)
    (hstep : Step P A i a x z gF gH x') (hgH : ‖gH‖ ≤ c) :
    ∀ y ∈ P.X, ‖x' - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - 2 * a * (P.Fi i z - P.Fi i y) + a ^ 2 * c ^ 2 := by
  intro y hy
  -- First half step, from `x` to `z`, with the subgradient `gF` of `f i` at `z`.
  have h1 : ‖z - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - 2 * a * (P.f i z - P.f i y) := by
    rcases hA with rfl | rfl
    · -- iteration (19): `z = P_X(x - a gF)`
      obtain ⟨hgF, hz, -, -⟩ := hstep
      have hs : a * inner ℝ gF (y - z) ≤ a * (P.f i y - P.f i z) :=
        mul_le_mul_of_nonneg_left (by linarith [hgF y]) ha.le
      have hv : inner ℝ (x - a • gF - z) (y - z) ≤ 0 :=
        IncProxEq30Aux.proj_inner_le hP.X_convex hz y hy
      have e3 : x - a • gF - z = (x - z) - a • gF := by abel
      rw [e3, inner_sub_left, real_inner_smul_left] at hv
      have key : ‖x - y‖ ^ 2 = ‖x - z‖ ^ 2 - 2 * inner ℝ (x - z) (y - z) + ‖z - y‖ ^ 2 := by
        have e1 : x - y = (x - z) - (y - z) := by abel
        rw [e1, norm_sub_sq_real, norm_sub_rev y z]
      linarith [sq_nonneg ‖x - z‖]
    · -- iteration (20): `z = x - a gF`
      obtain ⟨hgF, hz, -, -⟩ := hstep
      have hs : a * inner ℝ gF (y - z) ≤ a * (P.f i y - P.f i z) :=
        mul_le_mul_of_nonneg_left (by linarith [hgF y]) ha.le
      have key : ‖x - y‖ ^ 2 = ‖a • gF‖ ^ 2 - 2 * (a * inner ℝ gF (y - z)) + ‖z - y‖ ^ 2 := by
        have e1 : x - y = a • gF - (y - z) := by rw [hz]; abel
        rw [e1, norm_sub_sq_real, real_inner_smul_left, norm_sub_rev y z]
      linarith [sq_nonneg ‖a • gF‖]
  -- Second half step, from `z` to `x' = P_X(z - a gH)`, with the subgradient `gH` of `h i` at `z`.
  have h2 : ‖x' - y‖ ^ 2 ≤ ‖z - y‖ ^ 2 - 2 * a * (P.h i z - P.h i y) + a ^ 2 * c ^ 2 := by
    have hh : IsSubgrad (P.h i) z gH ∧ IsProj P.X (z - a • gH) x' := by
      rcases hA with rfl | rfl
      · exact hstep.2.2
      · exact hstep.2.2
    obtain ⟨hgH', hx'⟩ := hh
    have hp : ‖x' - y‖ ^ 2 ≤ ‖z - a • gH - y‖ ^ 2 :=
      IncProxEq30Aux.proj_norm_sq_le hP.X_convex hx' hy
    have hs : a * inner ℝ gH (y - z) ≤ a * (P.h i y - P.h i z) :=
      mul_le_mul_of_nonneg_left (by linarith [hgH' y]) ha.le
    have hc : a ^ 2 * ‖gH‖ ^ 2 ≤ a ^ 2 * c ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg gH) hgH 2) (sq_nonneg a)
    have key : ‖z - a • gH - y‖ ^ 2 =
        a ^ 2 * ‖gH‖ ^ 2 + 2 * (a * inner ℝ gH (y - z)) + ‖z - y‖ ^ 2 := by
      have e1 : z - a • gH - y = -(a • gH + (y - z)) := by abel
      rw [e1, norm_neg, norm_add_sq_real, real_inner_smul_left, norm_sub_rev y z, norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs]
    linarith
  -- Add the two estimates; `F_i = f_i + h_i`.
  have hF : P.Fi i z - P.Fi i y = (P.f i z - P.f i y) + (P.h i z - P.h i y) := by
    simp only [Problem.Fi]; ring
  rw [hF]
  linarith
