-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.exists_root_of_henselian
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:13:05.59616+00:00
-- url     : https://prove2.me/submissions/73e8425d-485c-4c6d-ba00-1abae6b04e87

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.exists_root_of_henselian`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

namespace WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

section Algebra

variable {R : Type} [CommRing R] (N : ℕ) [NeZero N] {ζ : R} (hζ : ζ ^ N = 1)
  (hζu : ∀ k : ℕ, 0 < k → k < N → IsUnit (ζ ^ k - 1))

end Algebra

variable {R : Type} [CommRing R] {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of R))

variable (N : ℕ) [NeZero N] {ζ : R} (hζ : ζ ^ N = 1)
  (hζu : ∀ k : ℕ, 0 < k → k < N → IsUnit (ζ ^ k - 1))

section Cover

variable {U : X.Etale} (a : Γ(U.left, ⊤)ˣ) {B : CommRingCat.{0}} (j : Spec B ⟶ U.left) [Etale j]
  (k : ℕ)

end Cover

section Pullback

variable {Y : Scheme.{0}} (g : Y ⟶ X) {L : Type} [Field L] (c' : Y ⟶ Spec (.of L))
  (ρ : R →+* L) (hgc : g ≫ s = c' ≫ Spec.map (CommRingCat.ofHom ρ))

end Pullback

/-- Primitive roots of unity in a strictly henselian local ring -/
theorem _root_.solution {R : Type} [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] (N : ℕ) [NeZero N] (hN : IsUnit (N : R)) :
    ∃ ζ : R, ζ ^ N = 1 ∧ ∀ k : ℕ, 0 < k → k < N → IsUnit (ζ ^ k - 1) := by
  have hNκ : ((N : ℕ) : IsLocalRing.ResidueField R) ≠ 0 := by
    have := hN.map (IsLocalRing.residue R)
    rw [map_natCast] at this
    exact this.ne_zero
  have : NeZero ((N : ℕ) : IsLocalRing.ResidueField R) := ⟨hNκ⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.prim (M := IsLocalRing.ResidueField R) (n := N)
  obtain ⟨a₀, ha₀⟩ := IsLocalRing.residue_surjective ζ₀
  have h1 : (X ^ N - C 1 : R[X]).eval a₀ ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp [ha₀, hζ₀.pow_eq_one]
  have ha₀u : IsUnit a₀ := (IsLocalRing.residue_ne_zero_iff_isUnit a₀).mp
    (by rw [ha₀]; exact hζ₀.ne_zero (NeZero.ne N))
  have h2 : IsUnit ((X ^ N - C 1 : R[X]).derivative.eval a₀) := by
    simp only [derivative_sub, derivative_C, sub_zero, derivative_X_pow, eval_mul, eval_C,
      eval_pow, eval_X]
    exact hN.mul (ha₀u.pow _)
  obtain ⟨ζ, hroot, hsub⟩ := HenselianLocalRing.is_henselian (X ^ N - C 1 : R[X])
    (monic_X_pow_sub_C 1 (NeZero.ne N)) a₀ h1 h2
  · have hres : IsLocalRing.residue R ζ = ζ₀ := by
      rw [← ha₀, ← sub_eq_zero, ← map_sub]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr hsub
    refine ⟨ζ, ?_, fun k hk hkN ↦ ?_⟩
    · have := hroot.eq_zero
      simpa [sub_eq_zero] using this
    · rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub, map_pow, map_one, hres, sub_ne_zero]
      exact hζ₀.pow_ne_one_of_pos_of_lt hk.ne' hkN

end WeilConjectures.HigherDirectImage.Curve
end

end
