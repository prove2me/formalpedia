-- Prove2me | solution 1 for ADMFormalism.adm_form_nondegenerate
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-11-28T06:32:45.570029+00:00
-- url     : https://prove2.me/submissions/e852a113-0ee8-4077-9221-e9563e6c1119

import Mathlib
import Definitions.hex_7a.hex_57.Def_ADMFormalism

open Matrix
set_option autoImplicit false

theorem solution (D : ADMFormalism.ADMData) (t : ℝ) (x : ADMFormalism.Spc3) :
    ∀ u : ADMFormalism.Spc4, (∀ v : ADMFormalism.Spc4, ADMFormalism.admForm D t x u v = 0) → u = 0 := by
  rintro ⟨a, u⟩ h
  have ht : -(D.N t x) ^ 2 * a = 0 := by
    simpa [ADMFormalism.admForm] using h (1, fun j => -(D.ns t x j))
  have hN : D.N t x ≠ 0 := ne_of_gt (D.hN t x)
  have ha : a = 0 := (mul_eq_zero.mp ht).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hN))
  subst a
  have hpair : ADMFormalism.admForm D t x (0, u) (0, u) =
      u ⬝ᵥ ((D.γ t x) *ᵥ u) := by
    simp [ADMFormalism.admForm, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc,
      mul_left_comm]
  have hquad : u ⬝ᵥ ((D.γ t x) *ᵥ u) = 0 := hpair ▸ h (0, u)
  have hu : u = 0 := by
    by_contra hne
    have hpos : 0 < u ⬝ᵥ ((D.γ t x) *ᵥ u) := by
      simpa using (D.hγpd t x).dotProduct_mulVec_pos hne
    exact (ne_of_gt hpos) hquad
  subst u
  rfl
