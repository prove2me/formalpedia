-- Prove2me | solution 1 for WeilConjectures.Etale.ProperBaseChange.bijective_res_phiY_of_isIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:10:15.90123+00:00
-- url     : https://prove2.me/submissions/66390b5a-395a-4215-b372-2d19d35289c8

import Mathlib
import Definitions.hex_c0.hex_d5.Def_WeilConjectures_Etale_BaseChangeEtale
import Theorems.hex_39.hex_34.Thm_WeilConjectures_Etale_ShStalk_stalk_baseChange
import Theorems.hex_e3.hex_f3.Thm_WeilConjectures_TraceFormula_Finiteness_PhiBC_eq_res
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProperBaseChange.bijective_res_phiY_of_isIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.Etale.ProperBaseChange

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk ProLim CohPb

set_option backward.isDefEq.respectTransparency.types false

section Comp

variable {X₀ X₁ X₂ : Scheme.{0}}
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]

end Comp

section Paste

variable {X X₁ X₂ Y Y₁ Y₂ : Scheme.{0}}
  {f : Y ⟶ X}
  {f₁ : Y₁ ⟶ X₁}
  {f₂ : Y₂ ⟶ X₂}
  [QuasiCompact f]
  [QuasiSeparated f]
  [QuasiCompact f₁]
  [QuasiSeparated f₁]
  [QuasiCompact f₂]
  [QuasiSeparated f₂]
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]

end Paste

section Converse

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f']

/-- If base change holds for $R^nf_*$, restriction to geometric fibres over strict henselizations is bijective -/
theorem _root_.solution (n : ℕ) (G : SmallEtaleAbelianSheaf Y)
    [IsIso (higherDirectImageBaseChange h n G)] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s' : Spec (.of Ω) ⟶ X') :
    Function.Bijective (GabberAffine.res (phiY h s')
      ((smallEtalePullback (psh (s' ≫ g) f)).obj G) n) := by
  have hχ : Function.Bijective ((sheafFiberPullbackIso g s').hom.app
      ((higherDirectImage f n).obj G)) := ConcreteCategory.bijective_of_isIso _
  have hm : Function.Bijective ((Scheme.pointSmallEtale s').sheafFiber.map
      (higherDirectImageBaseChange h n G)) := ConcreteCategory.bijective_of_isIso _
  have hc : (fun z ↦ (Scheme.pointSmallEtale s').sheafFiber.map
      (higherDirectImageBaseChange h n G)
        ((sheafFiberPullbackIso g s').hom.app ((higherDirectImage f n).obj G) z)) =
      (ShStalk.stalkEquiv s' f' n ((smallEtalePullback g').obj G)).symm ∘
        PhiBC h s' n G ∘ ShStalk.stalkEquiv (s' ≫ g) f n G := by
    funext z
    apply (ShStalk.stalkEquiv s' f' n ((smallEtalePullback g').obj G)).injective
    rw [stalk_baseChange h s' n G z]
    simp only [Function.comp_apply, AddEquiv.apply_symm_apply]
  have hb : Function.Bijective ((ShStalk.stalkEquiv s' f' n ((smallEtalePullback g').obj G)).symm ∘
      PhiBC h s' n G ∘ ShStalk.stalkEquiv (s' ≫ g) f n G) := by
    rw [← hc]
    exact hm.comp hχ
  have hPhi : Function.Bijective (PhiBC h s' n G) := by
    have h1 := (Function.Bijective.of_comp_iff' (ShStalk.stalkEquiv s' f' n _).symm.bijective
      _).1 hb
    exact (Function.Bijective.of_comp_iff _ (ShStalk.stalkEquiv (s' ≫ g) f n G).bijective).1 h1
  have := isIso_thetaBC h s' G
  have e : ⇑(PhiBC h s' n G) =
      (fun z ↦ z.comp (Ext.mk₀ (asIso (thetaBC h s' G)).hom) (add_zero n)) ∘
        ⇑(GabberAffine.res (phiY h s') ((smallEtalePullback (psh (s' ≫ g) f)).obj G) n) ∘
          (fun w ↦ w.comp (Ext.mk₀ ((pstarIso (psh (s' ≫ g) f)).app G).hom) (add_zero n)) :=
    funext (TraceFormula.Finiteness.PhiBC_eq_res h s' n G)
  rw [e] at hPhi
  have h1 := (Function.Bijective.of_comp_iff' (CohPb.ext_postcomp_bijective _ n) _).1 hPhi
  exact (Function.Bijective.of_comp_iff _ (CohPb.ext_postcomp_bijective _ n)).1 h1

end Converse

end WeilConjectures.Etale.ProperBaseChange
end

end
