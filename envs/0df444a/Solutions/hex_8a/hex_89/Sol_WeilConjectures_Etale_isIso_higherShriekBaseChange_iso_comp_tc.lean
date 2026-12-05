-- Prove2me | solution 1 for WeilConjectures.Etale.isIso_higherShriekBaseChange_iso_comp_tc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:30:07.551767+00:00
-- url     : https://prove2.me/submissions/38c1b333-387b-458d-8a81-e6ecf9a168ca

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange
import Theorems.hex_99.hex_af.Thm_WeilConjectures_Etale_isIso_higherDirectImageBaseChange_of_isIso_psi
import Theorems.hex_09.hex_18.Thm_WeilConjectures_Etale_isIso_psi_tc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isIso_higherShriekBaseChange_iso_comp_tc`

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

variable {X₀ X₁ X₂ : Scheme.{0}} (a : X₂ ⟶ X₁) (b : X₁ ⟶ X₀) {Ω : Type} [Field Ω]
  [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ X₂)

lemma bcNComp_fst (V : Nbhd ((t ≫ a) ≫ b)) :
    (bcNComp a b t V).1.left ≫ ShStalk.bcFst (a ≫ b) t V =
      ShStalk.bcFst a t ((ShStalk.bcN b (t ≫ a)).obj V) ≫ ShStalk.bcFst b (t ≫ a) V :=
  pullbackLeftPullbackSndIso_hom_fst _ _ _

lemma rho_comp : ShStalk.rho b (t ≫ a) ≫ ShStalk.rho a t = ShStalk.rho (a ≫ b) t := by
  apply colimit.hom_ext
  rintro ⟨V⟩
  let W' := (ShStalk.bcN b (t ≫ a)).obj V
  let W₁ := (ShStalk.bcN a t).obj W'
  let W₂ := (ShStalk.bcN (a ≫ b) t).obj V
  have h1 := ShStalk.ι_rho b (t ≫ a) V
  have h2 := ShStalk.ι_rho a t W'
  have h3 := ShStalk.ι_rho (a ≫ b) t V
  have h4 : (bcNComp a b t V).1.left.appTop ≫ colimit.ι (shDiagram t) (op W₁) =
      colimit.ι (shDiagram t) (op W₂) := colimit.w (shDiagram t) (bcNComp a b t V).op
  have h5 := bcNComp_fst a b t V
  have e1 : colimit.ι (shDiagram ((t ≫ a) ≫ b)) (op V) ≫ ShStalk.rho b (t ≫ a) ≫
      ShStalk.rho a t = ((ShStalk.bcFst b (t ≫ a) V).appTop ≫
        (ShStalk.bcFst a t W').appTop) ≫ colimit.ι (shDiagram t) (op W₁) :=
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ ShStalk.rho a t) h1).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg ((ShStalk.bcFst b (t ≫ a) V).appTop ≫ ·) h2).trans (Category.assoc _ _ _).symm
  have e2 : colimit.ι (shDiagram ((t ≫ a) ≫ b)) (op V) ≫ ShStalk.rho (a ≫ b) t =
      ((ShStalk.bcFst (a ≫ b) t V).appTop ≫ (bcNComp a b t V).1.left.appTop) ≫
        colimit.ι (shDiagram t) (op W₁) :=
    h3.trans <| (congrArg ((ShStalk.bcFst (a ≫ b) t V).appTop ≫ ·) h4.symm).trans
      (Category.assoc _ _ _).symm
  have e3 : (ShStalk.bcFst b (t ≫ a) V).appTop ≫ (ShStalk.bcFst a t W').appTop =
      (ShStalk.bcFst (a ≫ b) t V).appTop ≫ (bcNComp a b t V).1.left.appTop :=
    (Scheme.Hom.comp_appTop _ _).symm.trans <| (congrArg Scheme.Hom.appTop h5.symm).trans
      (Scheme.Hom.comp_appTop _ _)
  exact e1.trans ((congrArg (· ≫ colimit.ι (shDiagram t) (op W₁)) e3).trans e2.symm)

lemma psi_comp : ShStalk.psi a t ≫ ShStalk.psi b (t ≫ a) = ShStalk.psi (a ≫ b) t := by
  rw [ShStalk.psi, ShStalk.psi, ShStalk.psi, ← Spec.map_comp]
  exact congrArg (fun r ↦ Spec.map r) (rho_comp a b t)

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
  (t : Spec (.of Ω) ⟶ X₂)

end Paste

section Converse

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f']

end Converse

end WeilConjectures.Etale.ProperBaseChange
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

universe u

namespace WeilConjectures.Etale

variable {U P Y U' P' Y' : Scheme.{u}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

theorem higherShriekBaseChange_app (q : ℕ) (F : SmallEtaleAbelianSheaf U) :
    (higherShriekBaseChange j p j' p' hJ hP q).app F =
      higherDirectImageBaseChange hP q ((shriek j).obj F) ≫
        (higherDirectImage p' q).map ((shriekCartesianIso j i u j' hJ).hom.app F) := by
  simp [higherShriekBaseChange, higherDirectImageBaseChangeNat]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Etale.ShStalk

namespace WeilConjectures.Etale

/-- Base change to a strict henselization through an isomorphism -/
theorem _root_.solution {V : Scheme.{0}} [IsAffine V] {Ω₀ : Type}
    [Field Ω₀] [IsSepClosed Ω₀] (v : Spec (.of Ω₀) ⟶ V) {X' : Scheme.{0}} (e : X' ⟶ Spec (OSh v))
    [IsIso e] {U P U' P' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ V) (j' : U' ⟶ P') (p' : P' ⟶ X')
    [IsOpenImmersion j] [IsOpenImmersion j'] [QuasiCompact p] [QuasiSeparated p]
    [QuasiCompact p'] [QuasiSeparated p'] {i : P' ⟶ P} {u : U' ⟶ U}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p (e ≫ tc v)) (q : ℕ) :
    IsIso (higherShriekBaseChange j p j' p' hJ hP q) := by
  have hψ : ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X'),
      IsIso (WeilConjectures.Etale.ShStalk.psi (e ≫ tc v) s') := by
    intro Ω _ _ s'
    rw [← ProperBaseChange.psi_comp e (tc v) s']
    have h2 : IsIso (ShStalk.psi (tc v) (s' ≫ e)) := isIso_psi_tc v (s' ≫ e)
    have : AlgebraicGeometry.Etale e := inferInstance
    have h1 : IsIso (ShStalk.psi e s') := inferInstance
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
  have h : ∀ F, IsIso ((higherShriekBaseChange j p j' p' hJ hP q).app F) := fun F ↦ by
    rw [higherShriekBaseChange_app]
    have := isIso_higherDirectImageBaseChange_of_isIso_psi hP hψ q ((shriek j).obj F)
    infer_instance
  exact NatIso.isIso_of_isIso_app _

end WeilConjectures.Etale
end

end
