-- Prove2me | solution 1 for WeilConjectures.Etale.Torsor.exists_finiteEtale_restrict_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:08:45.399133+00:00
-- url     : https://prove2.me/submissions/2a35052a-b871-4524-8224-1343429d66e3

import Mathlib
import Definitions.hex_35.hex_c1.Def_WeilConjectures_Etale_TorsorH1Heavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Torsor.exists_finiteEtale_restrict_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian

namespace WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (θ : Z ≅ SpecR R)

/-- $H^1$ of a finite constant sheaf on an affine scheme dies on a finite étale cover -/
theorem _root_.solution (A : Ab.{u + 1}) [Finite A]
    (ξ : Ext (freeSheaf (Scheme.smallEtaleTopology Z) (topEtale Z))
      (const Z A) 1) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.Etale R C),
      Module.Finite R C ∧ Module.FaithfullyFlat R C ∧
      (Ext.mk₀ ((freeSheafFunctor (Scheme.smallEtaleTopology Z)).map
        (toTop (obj θ C)))).comp ξ (zero_add 1) = 0 := by
  let ι : Type u := Shrink.{u} A
  let ψ : ULift.{u + 1} ι ≃+ A := AddEquiv.ulift.trans (Shrink.addEquiv.{u} (α := A))
  let φ : coef ι ≅ A := ψ.toAddCommGrpIso
  let Ψ : const Z A ≅ LocConstU.LC (X := Z) (coef ι) :=
    (constantSheaf (Scheme.smallEtaleTopology Z) Ab.{u + 1}).mapIso φ.symm ≪≫
      LocConstU.constIsoLC (coef ι)
  obtain ⟨C, _, _, _, hfin, hff, h⟩ :=
    exists_finiteEtale_restrict_eq_zero_LC θ (ι := ι) (ξ.comp (Ext.mk₀ Ψ.hom) (add_zero 1))
  refine ⟨C, inferInstance, inferInstance, inferInstance, hfin, hff, ?_⟩
  have h2 := congrArg (fun y ↦ y.comp (Ext.mk₀ Ψ.inv) (add_zero 1)) h
  simp only [Ext.zero_comp] at h2
  rw [← h2, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Iso.hom_inv_id, Ext.comp_mk₀_id]

end WeilConjectures.Etale.Torsor
end

end
