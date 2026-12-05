-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.higherFibreClass_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:38:47.326709+00:00
-- url     : https://prove2.me/submissions/8d4f7dc8-8997-4936-91c0-3a4df57ac793

import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass
import Definitions.hex_bd.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGeometric

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.higherFibreClass_surjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.CurveTrace.Nonreduced

set_option backward.isDefEq.respectTransparency.types false in

/-- Over an algebraically closed field, the fibre class of higher direct images is surjective -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
    (q : Z ⟶ Spec (.of K)) (r : ℕ) (F : SmallEtaleAbelianSheaf Z) :
    Function.Surjective (higherFibreClass q (𝟙 (Spec (.of K))) r F) := by
  have h0 := (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_germ_topEtale_id ((higherDirectImage q r).obj F).obj)
  have h1 := (bijective_higherGlobalSection_sepClosed q r F).2
  intro x
  obtain ⟨g, rfl⟩ := h0.2 x
  obtain ⟨c, rfl⟩ := h1 g
  refine ⟨WeilConjectures.P1Proper.ElemFib.extTopEquiv F r c, ?_⟩
  unfold higherFibreClass
  rw [AddEquiv.symm_apply_apply]

end WeilConjectures.CurveTrace.Nonreduced
end

end
