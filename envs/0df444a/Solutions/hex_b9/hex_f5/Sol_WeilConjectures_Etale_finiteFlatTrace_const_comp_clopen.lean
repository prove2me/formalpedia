-- Prove2me | solution 1 for WeilConjectures.Etale.finiteFlatTrace_const_comp_clopen
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:29:37.678822+00:00
-- url     : https://prove2.me/submissions/181d764f-6594-4e20-8d92-996bfccbc214

import Mathlib
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux
import Theorems.hex_13.hex_65.Thm_WeilConjectures_Etale_TraceFlat_finiteFlatTrace_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteFlatTrace_const_comp_clopen`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat WeilConjectures.PoincareDuality

namespace WeilConjectures.Etale

local notation "PF" => smallEtalePushforward
local notation "PC" => smallEtalePushforwardComp

set_option backward.isDefEq.respectTransparency.types false in

private theorem zn_c1 {X' X T : Scheme.{0}} (f : X' ⟶ X) (g : X ⟶ T)
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
    (A : Ab.{1}) :
    (PC f g).inv.app (const X' A) ≫
      (PF g).map ((PF f).map (constIso f A).inv ≫ (finiteFlatTrace f).hom.app (const X A)) ≫
      (PF g).map (constIso g A).inv ≫ (finiteFlatTrace g).hom.app (const T A) =
    (PF (f ≫ g)).map (constIso (f ≫ g) A).inv ≫ (finiteFlatTrace (f ≫ g)).hom.app (const T A) := by
  have hfg : (finiteFlatTrace (f ≫ g)).hom.app (const T A) =
      (PF (f ≫ g)).map ((smallEtalePullbackComp f g).hom.app (const T A)) ≫
        (PC f g).inv.app ((smallEtalePullback f).obj ((smallEtalePullback g).obj (const T A))) ≫
        (PF g).map ((finiteFlatTrace f).hom.app ((smallEtalePullback g).obj (const T A))) ≫
        (finiteFlatTrace g).hom.app (const T A) := finiteFlatTrace_comp f g (const T A)
  rw [hfg, ← (PF (f ≫ g)).map_comp_assoc, constIso_comp_inv g f A]
  have hP := (PC f g).inv.naturality ((constIso f A).inv ≫ (smallEtalePullback f).map (constIso g A).inv)
  rw [reassoc_of% hP]
  have hn := (finiteFlatTrace f).hom.naturality (constIso g A).inv
  simp only [Functor.comp_map, Functor.id_map] at hn
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
  rw [← (PF g).map_comp_assoc ((PF f).map ((smallEtalePullback f).map (constIso g A).inv))
    ((finiteFlatTrace f).hom.app ((smallEtalePullback g).obj (const T A))), hn, (PF g).map_comp_assoc]

private theorem zn_tr {X' T : Scheme.{0}} {φ ψ : X' ⟶ T} [IsFinite φ] [Flat φ] [LocallyOfFinitePresentation φ]
    [IsFinite ψ] [Flat ψ] [LocallyOfFinitePresentation ψ] (hφ : φ = ψ) (A : Ab.{1}) :
    (PF φ).map (constIso φ A).inv ≫ (finiteFlatTrace φ).hom.app (const T A) =
      eqToHom (congrArg (fun t => (PF t).obj (const X' A)) hφ) ≫
        (PF ψ).map (constIso ψ A).inv ≫ (finiteFlatTrace ψ).hom.app (const T A) := by
  subst hφ
  simp

set_option backward.isDefEq.respectTransparency.types false in

/-- Transitivity of finite flat traces on constant sheaves -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {X' X T P Q M : Scheme.{0}}
    (j : X' ⟶ P) (p : P ⟶ T) (k : X ⟶ Q) (q : Q ⟶ T) (i : X' ⟶ M) (r : M ⟶ X)
    [IsFinite (j ≫ p)] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    [IsFinite (k ≫ q)] [Flat (k ≫ q)] [LocallyOfFinitePresentation (k ≫ q)]
    [IsFinite (i ≫ r)] [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)]
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (ν : ℕ) :
    eqToHom (congrArg (fun f => (PF f).obj ((CurveTr.Dsh ℓ X').obj ν)) (h.trans (Category.assoc (i ≫ r) k q))) ≫
      (PC (i ≫ r) (k ≫ q)).inv.app ((CurveTr.Dsh ℓ X').obj ν) ≫
      (PF (k ≫ q)).map ((PF (i ≫ r)).map (constIso (i ≫ r) ((CurveTr.Lseq ℓ).obj ν)).inv ≫
        (finiteFlatTrace (i ≫ r)).hom.app (const X ((CurveTr.Lseq ℓ).obj ν))) ≫
      (PF (k ≫ q)).map (constIso (k ≫ q) ((CurveTr.Lseq ℓ).obj ν)).inv ≫ (finiteFlatTrace (k ≫ q)).hom.app (const T ((CurveTr.Lseq ℓ).obj ν)) =
    (PF (j ≫ p)).map (constIso (j ≫ p) ((CurveTr.Lseq ℓ).obj ν)).inv ≫ (finiteFlatTrace (j ≫ p)).hom.app (const T ((CurveTr.Lseq ℓ).obj ν)) := by
  rw [zn_tr (h.trans (Category.assoc (i ≫ r) k q)) ((CurveTr.Lseq ℓ).obj ν), ← zn_c1 (i ≫ r) (k ≫ q) ((CurveTr.Lseq ℓ).obj ν)]
  rfl

end WeilConjectures.Etale
end

end
