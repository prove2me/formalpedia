-- Prove2me | solution 1 for WeilConjectures.Etale.eq_of_mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:49.817352+00:00
-- url     : https://prove2.me/submissions/e7ffc8ad-4e1a-4a88-8895-2e42e1f3a808

import Mathlib
import Definitions.hex_5c.hex_17.Def_WeilConjectures_Etale_OShLiftOut
import Definitions.hex_71.hex_0c.Def_WeilConjectures_Etale_PairHenselizationLiftOutHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.eq_of_mk_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped TensorProduct

namespace WeilConjectures.Etale

open WeilConjectures.Etale.Henselization

section LiftOutSh

variable {R : Type} [CommRing R] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of R))

variable {C : Type}
  [CommRing C]
  [Algebra R C]
  (J : Ideal C)
  [HenselianRing C J]

end LiftOutSh

section Uniq

variable {R : Type} [CommRing R] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of R)) {C : Type} [CommRing C] [Algebra R C] (J : Ideal C)
  [HenselianRing C J]

/-- Ring maps from the strict henselization to a henselian pair are determined modulo the ideal -/
theorem _root_.solution (f f' : OSh s →+* C)
    (hf : ∀ (V : ANbhd s) (r : R),
      f ((colimit.ι (shDiagram s) (op V.1)).hom (stageAlg s V.1 r)) = algebraMap R C r)
    (hf' : ∀ (V : ANbhd s) (r : R),
      f' ((colimit.ι (shDiagram s) (op V.1)).hom (stageAlg s V.1 r)) = algebraMap R C r)
    (hmk : ∀ x, Ideal.Quotient.mk J (f x) = Ideal.Quotient.mk J (f' x)) : f = f' := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨R', g, _, ψ, h, r, rfl⟩ := exists_ιR s x
  let V := specANbhd s R' g ψ h
  letI := (stageAlg s V.1).toAlgebra
  haveI : IsAffine V.1.1.left := V.2
  haveI : Algebra.Etale R Γ(V.1.1.left, ⊤) :=
    RingHom.etale_algebraMap.mp (stageAlg_etale s V.1)
  let fa : Γ(V.1.1.left, ⊤) →ₐ[R] C :=
    { f.comp (colimit.ι (shDiagram s) (op V.1)).hom with commutes' := hf V }
  let fa' : Γ(V.1.1.left, ⊤) →ₐ[R] C :=
    { f'.comp (colimit.ι (shDiagram s) (op V.1)).hom with commutes' := hf' V }
  have : fa = fa' := by
    apply (etaleHomEquivQuot J).injective
    ext b
    rw [etaleHomEquivQuot_apply, etaleHomEquivQuot_apply]
    exact hmk _
  exact DFunLike.congr_fun this ((Scheme.ΓSpecIso R').inv.hom r)

end Uniq

end WeilConjectures.Etale
end

end
