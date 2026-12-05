-- Prove2me | solution 1 for WeilConjectures.Etale.isPushout_adjoinRoot_map
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:03.61677+00:00
-- url     : https://prove2.me/submissions/4d2fef8b-d06f-49e2-b44e-095219fdb508

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isPushout_adjoinRoot_map`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.Etale

/-- Adjoining a root commutes with base change -/
theorem _root_.solution (O R : Type) [CommRing O] [CommRing R] [Algebra O R]
    (g : O[X]) (q : R[X]) (hq : g.map (algebraMap O R) = q) :
    letI := (AdjoinRoot.map (algebraMap O R) g q (hq ▸ dvd_rfl)).toAlgebra
    ∃ (_ : IsScalarTower O (AdjoinRoot g) (AdjoinRoot q)),
      Algebra.IsPushout O (AdjoinRoot g) R (AdjoinRoot q) := by
  letI := (AdjoinRoot.map (algebraMap O R) g q (hq ▸ dvd_rfl)).toAlgebra
  have tow : IsScalarTower O (AdjoinRoot g) (AdjoinRoot q) := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change AdjoinRoot.of q (algebraMap O R x) =
      AdjoinRoot.map (algebraMap O R) g q (hq ▸ dvd_rfl) (AdjoinRoot.of g (algebraMap O O x))
    rw [AdjoinRoot.map_of, Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨tow, ?_⟩
  apply Algebra.IsPushout.symm
  letI : Algebra (AdjoinRoot g) (R ⊗[O] AdjoinRoot g) := Algebra.TensorProduct.rightAlgebra
  let q' : (R ⊗[O] O)[X] := g.map (Algebra.TensorProduct.includeRight (R := O) (A := R)).toRingHom
  let e1 : R ⊗[O] AdjoinRoot g ≃ₐ[R] AdjoinRoot q' :=
    AdjoinRoot.tensorAlgEquiv (R := O) (S := O) (T := R) g q' rfl
  let r : R ⊗[O] O ≃ₐ[R] R := Algebra.TensorProduct.rid O R R
  have hr : ∀ x : O, r (1 ⊗ₜ x) = algebraMap O R x := fun x ↦ by
    simp [r, Algebra.algebraMap_eq_smul_one]
  have hmap : q'.map (r : R ⊗[O] O →+* R) = q := by
    rw [← hq, Polynomial.map_map]
    congr 1
    ext x
    exact hr x
  let e2 : AdjoinRoot q' ≃ₐ[R] AdjoinRoot q :=
    AdjoinRoot.mapAlgEquiv r q' q (by rw [hmap])
  haveI : Algebra.IsPushout O R (AdjoinRoot g) (R ⊗[O] AdjoinRoot g) := TensorProduct.isPushout
  refine Algebra.IsPushout.of_equiv (e1.trans e2) ?_
  apply AdjoinRoot.ringHom_ext
  · ext x
    change e2 (e1 (1 ⊗ₜ AdjoinRoot.of g x)) = AdjoinRoot.map (algebraMap O R) g q (hq ▸ dvd_rfl) (AdjoinRoot.of g x)
    rw [AdjoinRoot.tensorAlgEquiv_of, AdjoinRoot.map_of]
    simp only [e2, AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_of]
    simp [hr]
  · change e2 (e1 (1 ⊗ₜ AdjoinRoot.root g)) = AdjoinRoot.map (algebraMap O R) g q (hq ▸ dvd_rfl) (AdjoinRoot.root g)
    rw [AdjoinRoot.tensorAlgEquiv_root, AdjoinRoot.map_root]
    simp only [e2, AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]

end WeilConjectures.Etale
end

end
