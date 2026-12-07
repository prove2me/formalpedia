-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Noether.bijective_pointsToFixed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:25:11.335894+00:00
-- url     : https://prove2.me/submissions/1eca01a8-bc62-4880-abc3-6db56eb3fc41

import Mathlib
import Definitions.hex_03.hex_79.Def_WeilConjectures_TraceFormula_NoetherCountField
import Definitions.hex_34.hex_9c.Def_WeilConjectures_TraceFormula_NoetherFixedDescent
import Definitions.hex_e8.hex_50.Def_WeilConjectures_TraceFormula_NoetherCountFieldHeavy2
import Theorems.hex_6a.hex_83.Thm_WeilConjectures_TraceFormula_Noether_exists_factor_fixedField
import Theorems.hex_c6.hex_64.Thm_WeilConjectures_TraceFormula_Noether_spec_comp_injective
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Noether.bijective_pointsToFixed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Noether

set_option backward.isDefEq.respectTransparency.types false

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  (φ : K →+* K) (j : E →+* K) (hjk : ∀ a : k, j (algebraMap k E a) = algebraMap k K a)
  (hj : ∀ a, φ (j a) = j a) {X : Scheme.{0}} (c : X ⟶ Spec (.of k))

/-- Points over a subfield correspond to fixed points -/
theorem _root_.solution [Finite (fixedField φ)]
    (hcard : Nat.card (fixedField φ) ≤ Nat.card E) :
    Function.Bijective (pointsToFixed φ j hjk hj c) := by
  refine ⟨injective_pointsToFixed φ j hjk hj c, fun x ↦ ?_⟩
  let L := fixedField φ
  let j' : E →+* L := j.codRestrict L hj
  have hb : Function.Bijective j' := (j'.injective).bijective_of_nat_card_le hcard
  let e : E ≃+* L := RingEquiv.ofBijective j' hb
  obtain ⟨yL, hyL⟩ := exists_factor_fixedField φ x.1 x.2.2
  let y : Spec (.of E) ⟶ X := Spec.map (CommRingCat.ofHom (e.symm : L →+* E)) ≫ yL
  have hjy : Spec.map (CommRingCat.ofHom j) ≫ y = x.1 := by
    have hc : j.comp (e.symm : L →+* E) = L.subtype := by
      ext a
      change ((j' (e.symm a) : L) : K) = a
      rw [show j' (e.symm a) = e (e.symm a) from rfl, RingEquiv.apply_symm_apply]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hc, hyL]
  have hyc : y ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k E)) := by
    apply spec_comp_injective j
    rw [← Category.assoc, hjy, x.2.1, spec_j_comp_algebraMap j hjk]
  exact ⟨⟨y, hyc⟩, Subtype.ext hjy⟩

end WeilConjectures.TraceFormula.Noether
end

end
