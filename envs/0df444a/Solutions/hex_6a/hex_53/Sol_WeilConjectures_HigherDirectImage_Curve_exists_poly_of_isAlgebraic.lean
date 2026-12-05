-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.exists_poly_of_isAlgebraic
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:29:54.751513+00:00
-- url     : https://prove2.me/submissions/56ccc119-79c7-4863-93c8-a1d9e6a23221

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
# Solution of `WeilConjectures.HigherDirectImage.Curve.exists_poly_of_isAlgebraic`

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

/-- Transitivity of algebraicity over the image of a ring -/
theorem _root_.solution [Algebra K L] [Algebra.IsAlgebraic K L] (f : A →+* K)
    (hf : ∀ y : K, ∃ q : A[X], q.map f ≠ 0 ∧ (q.map f).eval y = 0) (x : L) :
    ∃ q : A[X], q.map ((algebraMap K L).comp f) ≠ 0 ∧
      (q.map ((algebraMap K L).comp f)).eval x = 0 := by
  let D := A ⧸ RingHom.ker f
  let : Algebra D K := f.kerLift.toAlgebra
  let : Algebra D L := ((algebraMap K L).comp f.kerLift).toAlgebra
  have : IsScalarTower D K L := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have hD : Function.Injective (algebraMap D K) := f.kerLift_injective
  have hfD : f = (algebraMap D K).comp (Ideal.Quotient.mk _) := by
    ext a
    exact (RingHom.kerLift_mk f a).symm
  have : Algebra.IsAlgebraic D K := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨q, hq, hqy⟩ := hf y
    rw [hfD, ← Polynomial.map_map] at hq hqy
    refine ⟨q.map (Ideal.Quotient.mk _), fun h ↦ hq (by rw [h, Polynomial.map_zero]), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hqy
  have : Algebra.IsAlgebraic D L := Algebra.IsAlgebraic.trans _ K _
  obtain ⟨q₀, hq₀, hq₀x⟩ := Algebra.IsAlgebraic.isAlgebraic (R := D) x
  obtain ⟨q, rfl⟩ :=
    Polynomial.map_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective q₀
  have hinj : Function.Injective (algebraMap D L) := (algebraMap K L).injective.comp hD
  refine ⟨q, ?_⟩
  have e : (algebraMap K L).comp f = (algebraMap D L).comp (Ideal.Quotient.mk _) := by
    ext a
    exact congrArg (algebraMap K L) (RingHom.kerLift_mk f a).symm
  rw [e, ← Polynomial.map_map]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.map_ne_zero_iff hinj]
    exact hq₀
  · rw [Polynomial.eval_map_algebraMap]
    exact hq₀x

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
