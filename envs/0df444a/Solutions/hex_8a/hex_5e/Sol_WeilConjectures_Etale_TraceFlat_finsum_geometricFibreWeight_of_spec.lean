-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.finsum_geometricFibreWeight_of_spec
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:19.042242+00:00
-- url     : https://prove2.me/submissions/aa33eb83-e0d1-4f3e-863e-829654e9e882

import Mathlib
import Definitions.hex_6b.hex_ef.Def_WeilConjectures_Etale_TraceFlatFibreRank

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.finsum_geometricFibreWeight_of_spec`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

section Points

variable {X Y : Scheme.{0}} (f : X ⟶ Y) {K : Type} [Field K]
  (s : Spec (.of K) ⟶ Y)

variable [IsFinite f] [Flat f] [IsAlgClosed K]

/-- Point weights of a geometric fibre sum to the rank -/
theorem _root_.solution {B : CommRingCat.{0}}
    (ψ : CommRingCat.of K ⟶ B) (hfin : ψ.hom.Finite)
    (e : pullback s f ≅ Spec B)
    (he : e.hom ≫ Spec.map ψ = pullback.fst s f) :
    letI : Algebra K B := ψ.hom.toAlgebra
    letI : Module.Finite K B := hfin
    (∑ᶠ t : FibPt f s, pointWeight (geometricFibrePoints f s ψ e he t)) = f.finrank (s default) := by
  letI : Algebra K B := ψ.hom.toAlgebra
  letI : Module.Finite K B := hfin
  have hr := congrArg (fun g : K →+* B ↦ g.finrank default)
    (RingHom.algebraMap_toAlgebra ψ.hom)
  rw [RingHom.finrank_algebraMap, Module.rankAtStalk_eq_finrank_of_free] at hr
  calc
    _ = ∑ᶠ β : B →ₐ[K] K, pointWeight β :=
      finsum_comp_equiv (geometricFibrePoints f s ψ e he)
        (f := fun β : B →ₐ[K] K ↦ pointWeight β)
    _ = Module.finrank K B := finsum_pointWeight
    _ = ψ.hom.finrank default := hr
    _ = _ := (finrank_geometricFibre_of_spec f s ψ e he).symm

end Points

end WeilConjectures.Etale.TraceFlat
end

end
