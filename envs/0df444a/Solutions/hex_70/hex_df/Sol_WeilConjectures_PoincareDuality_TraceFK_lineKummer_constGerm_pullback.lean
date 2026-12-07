-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.lineKummer_constGerm_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:39:25.560272+00:00
-- url     : https://prove2.me/submissions/25a78915-ea09-46c5-ae40-cceb93347579

import Mathlib
import Definitions.hex_18.hex_d9.Def_WeilConjectures_HigherDirectImage_CurveMVPullback
import Definitions.hex_96.hex_93.Def_WeilConjectures_HigherDirectImage_SpConst
import Definitions.hex_1b.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorConstRestriction
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.lineKummer_constGerm_pullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.betaConst_top_cst from Definitions.hex_1b.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorConstRestriction

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK
open private betaConst_top_cst from Definitions.hex_1b.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorConstRestriction

variable {W V : Scheme.{0}} (b : W ⟶ V) (A : Ab.{1})

theorem betaConst_top_cst_readback (x : A) :
    (betaConst b A).hom.app (op (⊤_ SmallEtaleSite V)) (cst A (⊤_ _) x) =
      cst A ((smallEtaleBaseChange b).obj (⊤_ _)) x :=
  betaConst_top_cst b A x

variable [Etale b]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.HigherDirectImage.Sp (constGerm cAdjX tP)
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)

namespace WeilConjectures.PoincareDuality.TraceFK

theorem lineKummer_betaConst_cst {X Y : Scheme.{0}} (f : Y ⟶ X)
    (M : Ab.{1}) (T : SmallEtaleSite X) (m : M) :
    (betaConst f M).hom.app (op T) (cst M T m) =
      cst M ((smallEtaleBaseChange f).obj T) m := by
  have h := NatTrans.naturality_apply (betaConst f M).hom (terminal.from T).op
    (cst M (⊤_ SmallEtaleSite X) m)
  rw [cst_map, betaConst_top_cst_readback] at h
  exact h.trans (cst_map M ((smallEtaleBaseChange f).map (terminal.from T)) m)

/-- Germs of constant sections under pullback -/
theorem _root_.solution {X Y : Scheme.{0}} (f : Y ⟶ X)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ Y)
    (M : Ab.{1}) (m : M) :
    (Scheme.pointSmallEtale p).sheafFiber.map (constIso f M).hom
      ((sheafFiberPullbackIso f p).hom.app (const X M)
        (constGerm (p ≫ f) M m)) = constGerm p M m := by
  let Φ := Scheme.pointSmallEtale p
  let T := topEtale X
  let W := (smallEtaleBaseChange f).obj T
  let v := fiberCompEquiv f p T (tP (p ≫ f))
  let η := (smallEtalePullbackPushforwardAdjunction f).unit.app (const X M)
  have h₁ := ConcreteCategory.congr_hom
    (toPresheafFiber_sheafFiberPullbackIso_hom f p (const X M) T (tP (p ≫ f)))
    ((cAdjX X).unit.app M m)
  simp only [ConcreteCategory.comp_apply] at h₁
  have h₂ := Φ.toPresheafFiber_naturality_apply (constIso f M).hom.hom W v
    (η.hom.app (op T) ((cAdjX X).unit.app M m))
  have hβ : betaConst f M = η ≫ (smallEtalePushforward f).map (constIso f M).hom :=
    Adjunction.homEquiv_unit _ _ _ _
  have h₃ : (constIso f M).hom.hom.app (op W)
      (η.hom.app (op T) ((cAdjX X).unit.app M m)) = cst M W m := by
    have h := ConcreteCategory.congr_hom
      (congrArg (fun a ↦ a.hom.app (op T)) hβ) ((cAdjX X).unit.app M m)
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply] at h
    have hu : (cAdjX X).unit.app M =
        (toSheafify (smallEtaleSiteTopology X) ((Functor.const _).obj M)).app (op T) := by
      change (𝟙 M) ≫ _ = _
      exact Category.id_comp _
    rw [hu] at h
    exact h.symm.trans (lineKummer_betaConst_cst f M T m)
  haveI : Subsingleton (Φ.fiber.obj W) := by
    letI := Φ.uniqueFiberObj W (bcTopIsTerminal f)
    infer_instance
  have h₄ := Φ.toPresheafFiber_w_apply (tZ f) (tP p) (const Y M).obj (cst M W m)
  rw [Subsingleton.elim (Φ.fiber.map (tZ f) (tP p)) v, cst_map] at h₄
  change Φ.sheafFiber.map (constIso f M).hom
    ((sheafFiberPullbackIso f p).hom.app (const X M)
      (constGerm (p ≫ f) M m)) = _
  rw [show (sheafFiberPullbackIso f p).hom.app (const X M)
      (constGerm (p ≫ f) M m) =
        Φ.toPresheafFiber W v ((smallEtalePullback f).obj (const X M)).obj
          (η.hom.app (op T) ((cAdjX X).unit.app M m)) from h₁]
  exact h₂.trans ((congrArg (fun z ↦ Φ.toPresheafFiber W v (const Y M).obj z) h₃).trans h₄.symm)

end WeilConjectures.PoincareDuality.TraceFK
end

end
