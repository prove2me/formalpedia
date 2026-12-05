-- Prove2me | solution 1 for WeilConjectures.Homological.mateEquiv_symm_hcomp_conjugate_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:36:00.245669+00:00
-- url     : https://prove2.me/submissions/835025a4-acc9-4a3d-a187-b6f3c00adc7f

import Mathlib
import Theorems.hex_c3.hex_55.Thm_WeilConjectures_Homological_mateEquiv_symm_hcomp_conjugate
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.mateEquiv_symm_hcomp_conjugate_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

section MateHComp

open TwoSquare

variable {CY CY' CY'' CX CX' CX'' : Type*} [Category* CY] [Category* CY'] [Category* CY'']
  [Category* CX] [Category* CX'] [Category* CX'']
  {L₁ : CY ⥤ CY'} {R₁ : CY' ⥤ CY} {L₃ : CY' ⥤ CY''} {R₃ : CY'' ⥤ CY'}
  {L₁₃ : CY ⥤ CY''} {R₁₃ : CY'' ⥤ CY}
  {L₂ : CX ⥤ CX'} {R₂ : CX' ⥤ CX} {L₄ : CX' ⥤ CX''} {R₄ : CX'' ⥤ CX'}
  {L₂₄ : CX ⥤ CX''} {R₂₄ : CX'' ⥤ CX}
  {G₀ : CY ⥤ CX} {G₁ : CY' ⥤ CX'} {G₂ : CY'' ⥤ CX''}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) (adj₄ : L₄ ⊣ R₄)
  (adj₁₃ : L₁₃ ⊣ R₁₃) (adj₂₄ : L₂₄ ⊣ R₂₄)

/-- Mates of horizontally pasted squares, componentwise -/
theorem _root_.solution (e₁ : TwoSquare R₁ G₁ G₀ R₂)
    (e₂ : TwoSquare R₃ G₂ G₁ R₄) (e : TwoSquare R₁₃ G₂ G₀ R₂₄) (c₁₃ : R₁₃ ⟶ R₃ ⋙ R₁)
    (c₂₄ : R₂₄ ⟶ R₄ ⋙ R₂) (φ₁₃ : L₁ ⋙ L₃ ⟶ L₁₃) (φ₂₄ : L₂ ⋙ L₄ ⟶ L₂₄)
    (hφ₁₃ : conjugateEquiv adj₁₃ (adj₁.comp adj₃) φ₁₃ = c₁₃)
    (hφ₂₄ : conjugateEquiv adj₂₄ (adj₂.comp adj₄) φ₂₄ = c₂₄)
    (h : e.whiskerBottom c₂₄ = (e₂ ≫ₕ e₁).whiskerTop c₁₃) (K : CY) :
    φ₂₄.app (G₀.obj K) ≫ ((mateEquiv adj₁₃ adj₂₄).symm e).app K =
      L₄.map (((mateEquiv adj₁ adj₂).symm e₁).app K) ≫
        ((mateEquiv adj₃ adj₄).symm e₂).app (L₁.obj K) ≫ G₂.map (φ₁₃.app K) := by
  have := congrArg (fun t : TwoSquare G₀ L₁₃ (L₂ ⋙ L₄) G₂ ↦ t.natTrans.app K)
    (mateEquiv_symm_hcomp_conjugate adj₁ adj₂ adj₃ adj₄ adj₁₃ adj₂₄ e₁ e₂ e c₁₃ c₂₄ φ₁₃ φ₂₄
      hφ₁₃ hφ₂₄ h)
  simpa [TwoSquare.whiskerRight, TwoSquare.whiskerLeft, TwoSquare.vComp] using this

end MateHComp

section Pseudofunctor

universe u v w w'

variable {S : Type u}
  [Category.{v} S]
  {D : S → Type w}
  [∀ X, Category.{w'} (D X)]

end Pseudofunctor

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

namespace WeilConjectures.Etale

open WeilConjectures.Homological

variable {Y'' Y' Y X'' X' X : Scheme.{0}}
  {h : X'' ⟶ X'}

end WeilConjectures.Etale
end

end
