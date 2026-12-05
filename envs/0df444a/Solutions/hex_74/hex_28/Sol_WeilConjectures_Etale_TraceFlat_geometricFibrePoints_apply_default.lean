-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.geometricFibrePoints_apply_default
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:41:59.160276+00:00
-- url     : https://prove2.me/submissions/9a07ee59-f6fe-4e2f-8721-7feec827e9ae

import Mathlib
import Definitions.hex_0d.hex_17.Def_WeilConjectures_Etale_TraceFlatIntrinsic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.geometricFibrePoints_apply_default`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Y)

/-- Fibre points correspond to primes of the fibre algebra -/
theorem _root_.solution [IsAlgClosed K] {B : CommRingCat.{0}}
    (ψ : CommRingCat.of K ⟶ B) (hfin : ψ.hom.Finite) (e : pullback s f ≅ Spec B)
    (he : e.hom ≫ Spec.map ψ = pullback.fst s f) (t : FibPt f s) :
    letI : Algebra K B := ψ.hom.toAlgebra
    letI : Module.Finite K B := hfin
    pointPrimeEquiv K B (geometricFibrePoints f s ψ e he t) =
      (geometricLift f s t ≫ e.hom) default := by
  let : Algebra K B := ψ.hom.toAlgebra
  let : Module.Finite K B := hfin
  let u := geometricLift f s t ≫ e.hom
  have hu : Spec.map (Spec.preimage u) = u := Spec.map_preimage u
  apply PrimeSpectrum.ext
  change RingHom.ker (Spec.preimage u).hom = (u default).asIdeal
  let z : Spec (.of K) := default
  have hz : (show PrimeSpectrum K from z).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  have hmap := congrArg (fun v : Spec (.of K) ⟶ Spec B ↦ (v z).asIdeal) hu
  change (show PrimeSpectrum K from z).asIdeal.comap (Spec.preimage u).hom =
    (u z).asIdeal at hmap
  exact (RingHom.ker_eq_comap_bot _).trans
    ((congrArg (fun I : Ideal K ↦ I.comap (Spec.preimage u).hom) hz.symm).trans hmap)

variable [IsFinite f] [IsAlgClosed K]

end WeilConjectures.Etale.TraceFlat
end

end
