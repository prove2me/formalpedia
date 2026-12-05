-- Prove2me | solution 1 for WeilConjectures.Etale.ShStalk.topEt_hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T06:13:52.576426+00:00
-- url     : https://prove2.me/submissions/32c7d707-d3be-4ef0-b5fa-9a0299af364e

import Mathlib
import Definitions.hex_bb.hex_04.Def_WeilConjectures_Etale_ProLimitGlobal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ShStalk.topEt_hom_ext`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

open ProLim

/-- Maps from the final object to an iterated base change are determined by their projection -/
theorem _root_.solution {T Y X : Scheme.{u}} (c : T ⟶ Y) (f : Y ⟶ X) (V : X.Etale)
    (u v : topEt T ⟶ (smallEtaleBaseChange c).obj ((smallEtaleBaseChange f).obj V))
    (huv : u.left ≫ pullback.fst _ c ≫ pullback.fst V.hom f =
      v.left ≫ pullback.fst _ c ≫ pullback.fst V.hom f) : u = v := by
  have hu : u.left ≫ pullback.snd _ c = 𝟙 _ := MorphismProperty.Over.w u
  have hv : v.left ≫ pullback.snd _ c = 𝟙 _ := MorphismProperty.Over.w v
  have key : ∀ w : topEt T ⟶ (smallEtaleBaseChange c).obj ((smallEtaleBaseChange f).obj V),
      w.left ≫ pullback.snd _ c = 𝟙 _ →
        w.left ≫ pullback.fst _ c ≫ pullback.snd V.hom f = c := by
    intro w hw
    have := pullback.condition (f := ((smallEtaleBaseChange f).obj V).hom) (g := c)
    change w.left ≫ pullback.fst _ c ≫ pullback.snd V.hom f = c
    rw [show pullback.fst _ c ≫ pullback.snd V.hom f = pullback.snd _ c ≫ c from this,
      ← Category.assoc, hw, Category.id_comp]
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simpa only [Category.assoc] using huv
    · rw [Category.assoc, Category.assoc, key u hu, key v hv]
  · rw [hu, hv]

variable {X Y X' Y' : Scheme.{u}}
  {f : Y ⟶ X}
  {g : X' ⟶ X}
  {f' : Y' ⟶ X'}
  [QuasiCompact f]
  [QuasiSeparated f]
  [QuasiCompact f']
  [QuasiSeparated f']
  {Ω : Type u}
  [Field Ω]
  [IsSepClosed Ω]

end WeilConjectures.Etale.ShStalk
end

end
