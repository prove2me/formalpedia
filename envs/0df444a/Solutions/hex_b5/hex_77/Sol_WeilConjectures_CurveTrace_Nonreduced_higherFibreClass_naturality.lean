-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.higherFibreClass_naturality
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:38:46.394208+00:00
-- url     : https://prove2.me/submissions/6d9b2ca7-2476-4fa4-bb54-3a1837a8b9b1

import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass
import Definitions.hex_8a.hex_83.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionCoefficient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.higherFibreClass_naturality`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

/-- Naturality of the fibre class of higher direct images -/
theorem _root_.solution {Z S : Scheme.{0}} (q : Z ⟶ S) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (r : ℕ) {F G : SmallEtaleAbelianSheaf Z} (φ : F ⟶ G) (z : F.H r) :
    (Scheme.pointSmallEtale s).sheafFiber.map ((higherDirectImage q r).map φ)
        (higherFibreClass q s r F z) =
      higherFibreClass q s r G (Sheaf.H.map φ r z) := by
  unfold higherFibreClass
  have hx : (WeilConjectures.P1Proper.ElemFib.extTopEquiv G r).symm (Sheaf.H.map φ r z) =
      ((WeilConjectures.P1Proper.ElemFib.extTopEquiv F r).symm z).comp (Ext.mk₀ φ) (add_zero r) := by
    exact (Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (freeSheafTerminalIso _ (WeilConjectures.P1Proper.ElemFib.topIsTerminal Z)).hom) z
      (Ext.mk₀ φ) (zero_add r)).symm
  rw [hx, ← WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection_coefficient]
  exact ConcreteCategory.congr_hom
    ((Scheme.pointSmallEtale s).toPresheafFiber_naturality ((higherDirectImage q r).map φ).hom _ _) _

end WeilConjectures.CurveTrace.Nonreduced
end

end
