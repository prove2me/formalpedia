-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.exists_poly_of_etale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:29:53.774077+00:00
-- url     : https://prove2.me/submissions/d7abf04d-a73d-432d-9497-6e5125d46898

import Mathlib
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.exists_poly_of_etale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

section Algebra

variable {A R K L : Type} [CommRing A] [CommRing R] [Field K] [Field L]

/-- Values of an étale algebra in a field are algebraic over the base -/
theorem _root_.solution [Algebra A R] [Algebra.Etale A R] (ψ : R →+* K) (r : R) :
    ∃ q : A[X], q.map (ψ.comp (algebraMap A R)) ≠ 0 ∧
      (q.map (ψ.comp (algebraMap A R))).eval (ψ r) = 0 := by
  let P := RingHom.ker ψ
  have : P.IsPrime := RingHom.ker_isPrime ψ
  let p := P.under A
  have : P.LiesOver p := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver p P
  have : Algebra.IsUnramifiedAt A P := inferInstance
  let : Algebra (A ⧸ p) P.ResidueField :=
    ((algebraMap p.ResidueField P.ResidueField).comp (algebraMap (A ⧸ p) p.ResidueField)).toAlgebra
  have : IsScalarTower (A ⧸ p) p.ResidueField P.ResidueField :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : Algebra.IsAlgebraic (A ⧸ p) P.ResidueField :=
    Algebra.IsAlgebraic.trans _ p.ResidueField _
  obtain ⟨q₀, hq₀, hq₀r⟩ :=
    Algebra.IsAlgebraic.isAlgebraic (R := A ⧸ p) (algebraMap R P.ResidueField r)
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective q₀
  let ψ' : P.ResidueField →+* K := Ideal.ResidueField.lift P ψ le_rfl
    (fun x hx ↦ isUnit_iff_ne_zero.2 fun h ↦ hx h)
  have hψ (x : R) : ψ' (algebraMap R _ x) = ψ x := Ideal.ResidueField.lift_algebraMap _ _ _ _ x
  have hinj : Function.Injective (algebraMap (A ⧸ p) P.ResidueField) :=
    (algebraMap p.ResidueField P.ResidueField).injective.comp
      (IsFractionRing.injective (A ⧸ p) p.ResidueField)
  have hcomp : ψ.comp (algebraMap A R) =
      ψ'.comp ((algebraMap (A ⧸ p) P.ResidueField).comp (Ideal.Quotient.mk p)) := by
    ext a
    change ψ (algebraMap A R a) = ψ' (algebraMap p.ResidueField P.ResidueField
      (algebraMap (A ⧸ p) p.ResidueField (algebraMap A (A ⧸ p) a)))
    rw [← IsScalarTower.algebraMap_apply A (A ⧸ p) p.ResidueField,
      ← IsScalarTower.algebraMap_apply A p.ResidueField P.ResidueField,
      IsScalarTower.algebraMap_apply A R P.ResidueField, hψ]
  refine ⟨q, ?_⟩
  rw [hcomp, ← Polynomial.map_map, ← Polynomial.map_map, ← hψ]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.map_ne_zero_iff ψ'.injective, Polynomial.map_ne_zero_iff hinj]
    exact hq₀
  · rw [Polynomial.eval_map_apply, Polynomial.eval_map_algebraMap, hq₀r, map_zero]

end Algebra

variable {A : Type}
  [CommRing A]
  {Ω Ω' : Type}
  [Field Ω]
  [IsSepClosed Ω]
  [Field Ω']
  [IsSepClosed Ω']

end WeilConjectures.HigherDirectImage.Curve
end

end
