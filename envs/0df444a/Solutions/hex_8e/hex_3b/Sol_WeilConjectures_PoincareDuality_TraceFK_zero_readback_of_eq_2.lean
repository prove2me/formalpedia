-- Prove2me | solution 2 for WeilConjectures.PoincareDuality.TraceFK.zero_readback_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:27:28.513996+00:00
-- url     : https://prove2.me/submissions/4bc3caf9-c482-4bbe-9d3a-c2928a0e9db1

import Mathlib

open CategoryTheory AlgebraicGeometry
variable {C D : Type*} [Category C] [Category D]
theorem solution (H P₀ : C ⥤ D) (Z : H ⟶ P₀) {c d : C} (a : c ⟶ d) {T : D}
    (q : H.obj c ⟶ T) (r : H.obj d ⟶ T) (t : P₀.obj d ⟶ T) (g : P₀.obj c ⟶ T)
    (h₁ : q = H.map a ≫ r) (h₂ : r = Z.app d ≫ t) (hg : g = P₀.map a ≫ t) :
    q = Z.app c ≫ g := by
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp)
  | (dsimp; try rfl; try simp)
  | ring
  | omega
  | grind
  | aesop
