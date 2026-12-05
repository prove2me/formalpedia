-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_frame_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T06:13:56.523888+00:00
-- url     : https://prove2.me/submissions/2e7eb458-9ae2-4bf0-9a79-a56cd47efbba

import Mathlib
import Definitions.hex_a8.hex_0e.Def_WeilConjectures_TraceFormula_FinitenessCoverConv
import Theorems.hex_d4.hex_65.Thm_WeilConjectures_TraceFormula_Finiteness_isFrame_restr_iff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_frame_of_iso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X}

/-- A trivialization gives a frame -/
theorem _root_.solution {A₀ : Type u} [AddCommGroup A₀] (U : X.Etale)
    (χ : (restr U.hom).obj L ≅ LC (X := U.left) (abOf A₀)) :
    ∃ f : A₀ →+ Γs L U, IsFrame f := by
  let L' := Lr U.hom L
  let up : A₀ →+ ULift.{u + 1} A₀ := AddEquiv.ulift.symm.toAddMonoidHom
  let f' : A₀ →+ Γs L' (topEtale U.left) :=
    (χ.inv.hom.app (op (topEtale U.left))).hom.comp
      ((LocallyConstant.constAddMonoidHom : ULift.{u + 1} A₀ →+
        LocallyConstant (topEtale U.left).left (ULift.{u + 1} A₀)).comp up)
  have hnat : ∀ {V V' : U.left.Etale} (g : V' ⟶ V)
      (s : LocallyConstant V.left (ULift.{u + 1} A₀)),
      L'.obj.map g.op (χ.inv.hom.app (op V) s) =
        χ.inv.hom.app (op V') (s.comap g.left.base.hom) := fun g s ↦
    (NatTrans.naturality_apply χ.inv.hom g.op s).symm
  have hPhi : ∀ {V : U.left.Etale} (a : V ⟶ topEtale U.left) (c : LocallyConstant V.left A₀),
      Phi (L := L') f' a c = χ.inv.hom.app (op V) (c.map ULift.up) := by
    intro V a c
    symm
    refine eq_Phi (L := L') f' a c _ fun m ↦ ?_
    have e : ((c.map ULift.up).comap (pcHom c m).left.base.hom :
        LocallyConstant (pcObj c m).left (ULift.{u + 1} A₀)) =
        (LocallyConstant.const (topEtale U.left).left (ULift.up m)).comap
          (pcHom c m ≫ a).left.base.hom := by
      ext y
      change c ((pcHom c m).left y) = m
      rw [apply_pcHom]
    change L'.obj.map _ (χ.inv.hom.app (op V) _) =
      L'.obj.map _ (χ.inv.hom.app (op (topEtale U.left)) _)
    rw [hnat, hnat]
    exact congrArg _ e
  have hf' : IsFrame (L := L') f' := by
    intro V a
    have : Phi (L := L') f' a = (χ.inv.hom.app (op V)) ∘ (fun c ↦ c.map ULift.up) :=
      funext (hPhi a)
    rw [this]
    refine Function.Bijective.comp ?_ ?_
    · exact ConcreteCategory.bijective_of_isIso _
    · refine ⟨fun c c' h ↦ ?_, fun c ↦ ⟨(c : LocallyConstant V.left (ULift.{u + 1} A₀)).map
        ULift.down, ?_⟩⟩
      · have h' : (c.map ULift.up : LocallyConstant V.left (ULift.{u + 1} A₀)) = c'.map ULift.up := h
        ext y
        exact congrArg ULift.down (DFunLike.congr_fun h' y)
      · exact show (_ : LocallyConstant V.left (ULift.{u + 1} A₀)) = _ from
          LocallyConstant.ext fun y ↦ rfl
  have hL := (isFrame_restr_iff U.hom L f').1 hf'
  exact ⟨frRes (L := L) (W := (etaleMap U.hom).obj (topEtale U.left)) f' (topIso U).inv,
    hL.restrict _⟩

end WeilConjectures.TraceFormula.Finiteness
end

end
