-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.injective_secVal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T06:13:57.428864+00:00
-- url     : https://prove2.me/submissions/2b63062e-fa3b-49db-b111-42f3d30dd1da

import Mathlib
import Definitions.hex_d6.hex_32.Def_WeilConjectures_TraceFormula_FinitenessCdFieldPGroupMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.injective_secVal`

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

variable {A : Ab.{1}} {N : SmallEtaleAbelianSheaf (SpecK E)}
  (e : (restr (jM E M)).obj N ≅ LC A)

/-- Sections over a trivializing extension are determined by their value -/
theorem _root_.solution : Function.Injective (secVal E M e) := by
  intro s t h
  apply injective_map_iW E M N
  have hinj : Function.Injective (e.hom.hom.app (op (termObj (SpecK M)))) := by
    intro a b hab
    have := congrArg (e.inv.hom.app (op (termObj (SpecK M)))) hab
    rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, e.hom_inv_id] at this
  apply hinj
  apply LocallyConstant.ext
  intro y
  have : Subsingleton (termObj (SpecK M)).left := inferInstanceAs (Subsingleton (SpecK M))
  rw [Subsingleton.elim y (ptM M)]
  exact h

end WeilConjectures.TraceFormula.Finiteness
end

end
