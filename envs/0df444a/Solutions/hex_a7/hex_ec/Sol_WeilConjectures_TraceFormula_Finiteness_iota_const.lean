-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.iota_const
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T06:13:58.412719+00:00
-- url     : https://prove2.me/submissions/f914650b-828a-4e51-8aba-838254935ca7

import Mathlib
import Definitions.hex_d6.hex_32.Def_WeilConjectures_TraceFormula_FinitenessCdFieldPGroupMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.iota_const`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable (E M : Type) [Field E] [Field M] [Algebra E M] [FiniteDimensional E M] [IsGalois E M]

variable {N : SmallEtaleAbelianSheaf (SpecK E)}

section Iota

variable (N) (ℓ : ℕ) (b : ToType (N.obj.obj (op (etaleObj E E)))) (hb : ℓ • b = 0)

/-- The map from Z/ℓ on constant sections -/
theorem _root_.solution (U : (SpecK E).Etale) (k : ToType (ZN.{0} ℓ)) :
    (iota E N ℓ b hb).hom.app (op U) (LocallyConstant.const _ k) =
      N.obj.map ((etaleObjSelfIsTerminal E).from U).op (gHom E N ℓ b hb k) := by
  have h1 := congrArg (fun φ ↦ φ.app (op U) k) (toSheafify_phiLC (X := SpecK E) (ZN.{0} ℓ))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1
  have h2 : (constIsoLC (X := SpecK E) (ZN.{0} ℓ)).inv.hom.app (op U)
      (LocallyConstant.const _ k) = (toSheafify (Scheme.smallEtaleTopology (SpecK E))
        ((Functor.const (SpecK E).Etaleᵒᵖ).obj (ZN.{0} ℓ))).app (op U) k := by
    have h1' := congrArg (fun z ↦ (constIsoLC (X := SpecK E) (ZN.{0} ℓ)).inv.hom.app (op U) z)
      h1.symm
    refine h1'.trans ?_
    change ((constIsoLC (X := SpecK E) (ZN.{0} ℓ)).hom ≫
      (constIsoLC (X := SpecK E) (ZN.{0} ℓ)).inv).hom.app (op U) _ = _
    rw [Iso.hom_inv_id]
    rfl
  change (iotaC E N ℓ b hb).hom.app (op U)
    ((constIsoLC (X := SpecK E) (ZN.{0} ℓ)).inv.hom.app (op U) (LocallyConstant.const _ k)) = _
  rw [h2]
  have h3 := congrArg (fun φ ↦ φ.app (op U) k)
    (toSheafify_sheafifyLift (Scheme.smallEtaleTopology (SpecK E)) (psiG E N ℓ b hb) N.property)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h3
  exact h3

end Iota

end WeilConjectures.TraceFormula.Finiteness
end

end
