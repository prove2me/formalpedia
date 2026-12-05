-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.OpenDivisors.picOpen_placeClass
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:28:15.379567+00:00
-- url     : https://prove2.me/submissions/edb81eaa-5034-4504-a339-54809d42933b

import Mathlib
import Definitions.hex_9b.hex_0d.Def_WeilConjectures_PoincareDuality_CurveDualityOpenPicardHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.OpenDivisors.picOpen_placeClass`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicCurve Opposite FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.OpenDivisors

set_option backward.isDefEq.respectTransparency.types false

section Quotient

variable {K : Type} [Field K] [IsAlgClosed K] {U : Scheme.{0}}
  [IsIntegral U] [CompactSpace U] (d : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 d]
  [Algebra (RatFunc K) U.functionField] [FiniteDimensional (RatFunc K) U.functionField]

variable {X : Scheme.{0}} [IsIntegral X] [CompactSpace X] (c : X ⟶ Spec (.of K))
  [SmoothOfRelativeDimension 1 c] [IsProper c] (j : U ⟶ X) [IsOpenImmersion j]

private def divisorOpen [SmoothOfRelativeDimension 1 (j ≫ c)] :
    letI := ffAlg c
    Divisor K X.functionField →+ (Gm U).H 1 :=
  letI := ffAlg c
  (openClass (j ≫ c)).comp ((restrict c j).comp (Finsupp.domCongr (placeEquiv c).symm).toAddMonoidHom)

/-- A point outside the open has zero class -/
theorem _root_.solution [SmoothOfRelativeDimension 1 (j ≫ c)]
    (x : Points c) (hx : ∀ u, point c j u ≠ x) :
    letI := ffAlg c
    picOpen c j (Curve.placeClass (placeOf c x)) = 0 := by
  classical
  letI := ffAlg c
  change openClass (j ≫ c) (restrict c j ((Finsupp.domCongr (placeEquiv c).symm)
    (Finsupp.single (placeOf c x) 1))) = 0
  have h : restrict c j ((Finsupp.domCongr (placeEquiv c).symm)
      (Finsupp.single (placeOf c x) 1)) = 0 := by
    ext u
    change (Finsupp.domCongr (placeEquiv c).symm)
      (Finsupp.single (placeOf c x) 1) (point c j u) = 0
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
    exact Finsupp.single_eq_of_ne (fun he => hx u ((placeEquiv c).injective he))
  rw [h, map_zero]

end Quotient

section Boundary

variable {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i]

end Boundary

end WeilConjectures.PoincareDuality.OpenDivisors
end

end
