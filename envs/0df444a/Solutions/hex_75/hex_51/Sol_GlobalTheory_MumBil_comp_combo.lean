-- Prove2me | solution 1 for GlobalTheory.MumBil.comp_combo
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T11:50:49.613604+00:00
-- url     : https://prove2.me/submissions/3f8aa2f2-f173-434d-8ed9-0b76985649c8

import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj

attribute [local instance] Over.cartesianMonoidalCategory

variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}

theorem solution {T T' : Over (Spec (CommRingCat.of R))} (ρ : T' ⟶ T) {r : ℕ} (p : Fin r → (T ⟶ D.P.A))
    (m : Fin r → ℤ) (y : Fin r → D.X) (hp : ∀ k, ρ ≫ p k = DVR.cP D T' (y k)) :
    ρ ≫ ∏ k, p k ^ m k = DVR.cP D T' (∑ k, m k • y k) := by
  let pullback : (T ⟶ D.P.A) →* (T' ⟶ D.P.A) :=
    ((yonedaMonObj D.P.A).map ρ.op).hom
  let points : D.X →+ Additive (T' ⟶ D.P.A) :=
    AddMonoidHom.mk' (fun a ↦ Additive.ofMul (DVR.cP D T' a)) (fun a b ↦ by
      change DVR.cP D T' (a + b) = DVR.cP D T' a * DVR.cP D T' b
      unfold DVR.cP
      rw [D.c_add]
      exact MonObj.comp_mul _ _ _)
  change pullback (∏ k, p k ^ m k) = (points (∑ k, m k • y k)).toMul
  rw [map_prod, map_sum, toMul_sum]
  refine Finset.prod_congr rfl (fun k _ ↦ ?_)
  rw [map_zpow, map_zsmul, toMul_zsmul]
  exact congrArg (fun x : T' ⟶ D.P.A ↦ x ^ m k) (hp k)
