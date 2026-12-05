-- Prove2me | solution 1 for WeilConjectures.Etale.relativeAffineTopPoint_unit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T13:05:14.68466+00:00
-- url     : https://prove2.me/submissions/b186cf47-e911-463d-b600-3b365550fd6b

import Mathlib
import Definitions.hex_b5.hex_fb.Def_WeilConjectures_PoincareDuality_TraceFKVerticalPushComp
import Definitions.hex_16.hex_4d.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffinePointHeavy
import Theorems.hex_27.hex_7e.Thm_WeilConjectures_CurveTrace_Trace_IteratedBaseChange_smallEtalePushforwardComp_assoc
import Theorems.hex_ca.hex_28.Thm_WeilConjectures_Etale_clopenIso_comp_app
import Theorems.hex_19.hex_98.Thm_WeilConjectures_Etale_ug_L5

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeAffineTopPoint_unit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK
local notation "PF" => smallEtalePushforward
local notation "PC" => smallEtalePushforwardComp

lemma pushComp_assoc_app {A B C D : Scheme.{0}}
    (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D)
    (H : SmallEtaleAbelianSheaf A) :
    (PF c).map ((PC a b).hom.app H) ≫ (PC (a ≫ b) c).hom.app H ≫
        pushEq (Category.assoc a b c) H =
      (PC b c).hom.app ((PF a).obj H) ≫ (PC a (b ≫ c)).hom.app H := by
  have h := congrArg
    (fun e : ((PF a ⋙ PF b) ⋙ PF c) ≅ PF (a ≫ b ≫ c) => e.hom.app H)
    (WeilConjectures.CurveTrace.Trace.IteratedBaseChange.smallEtalePushforwardComp_assoc a b c)
  simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, eqToIso.hom, eqToHom_app,
    pushEq] using h

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.TraceFormula.Additivity (shriekIsoOfIso)

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

local notation "PF" => smallEtalePushforward
local notation "PC" => smallEtalePushforwardComp

set_option maxHeartbeats 1500000 in
private theorem ug_point_app (ℓ : ℕ) [Fact ℓ.Prime] {S P : Scheme.{0}} (j : S ⟶ P) [IsOpenImmersion j]
    [IsClosedImmersion j] (p : P ⟶ S) [IsProper p] (h : j ≫ p = 𝟙 S) (ν : ℕ) :
    (relativeAffineTopPoint ℓ j p h).hom.app ν =
      (higherDirectImageZeroIso p).hom.app ((shriek j).obj ((CurveTr.Dsh ℓ S).obj ν)) ≫
        (PF p).map ((ShriekFin.clopenIso j).hom.app ((CurveTr.Dsh ℓ S).obj ν)) ≫
        (PC j p).hom.app ((CurveTr.Dsh ℓ S).obj ν) ≫
        (eqToHom (congrArg smallEtalePushforward h)).app ((CurveTr.Dsh ℓ S).obj ν) ≫
        (smallEtalePushforwardId S).hom.app ((CurveTr.Dsh ℓ S).obj ν) := by
  rfl

private theorem ug_chase {𝒞 : Type*} [Category* 𝒞] {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 B1 C C2 C3 : 𝒞}
    {x1 : A0 ⟶ A1} {x2 : A1 ⟶ A2} {x3 : A2 ⟶ A1} {x4 : A1 ⟶ A3} {x5 : A3 ⟶ A4} {x6 : A4 ⟶ A5}
    {x7 : A5 ⟶ A6} {x8 : A6 ⟶ A7} {x9 : A7 ⟶ A8} {x10 : A8 ⟶ A9} {x11 : A9 ⟶ C}
    {y1 : A0 ⟶ B1} {y2 : B1 ⟶ C} (z1 : B1 ⟶ A4) (z2 : C ⟶ C2) (z3 : C2 ⟶ C3) (E : C3 ⟶ A7)
    (H1 : x2 ≫ x3 = 𝟙 A1) (H2 : x1 ≫ x4 ≫ x5 = y1 ≫ z1) (H3 : z1 ≫ x6 ≫ x7 ≫ x8 = y2 ≫ z2 ≫ z3 ≫ E)
    (H4 : z2 ≫ z3 ≫ E ≫ x9 ≫ x10 ≫ x11 = 𝟙 C) :
    x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6 ≫ x7 ≫ x8 ≫ x9 ≫ x10 ≫ x11 = y1 ≫ y2 := by
  rw [reassoc_of% H1, reassoc_of% H2, reassoc_of% H3, H4, Category.comp_id]

/-- The point trace of an open and closed section is inverse to the unit -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {S X P : Scheme.{0}} (e : S ≅ X) (j : X ⟶ P)
    [IsOpenImmersion j] [IsClosedImmersion j] (p : P ⟶ S) [IsProper p] (h : (e.hom ≫ j) ≫ p = 𝟙 S) (ν : ℕ) :
    (higherShriekConstSourceIso ℓ e j p 0).inv.app ν ≫ (relativeAffineTopPoint ℓ (e.hom ≫ j) p h).hom.app ν ≫
      (smallEtalePullbackPushforwardAdjunction (j ≫ p)).unit.app ((CurveTr.Dsh ℓ S).obj ν) ≫
      (smallEtalePushforward (j ≫ p)).map (constIso (j ≫ p) ((CurveTr.Lseq ℓ).obj ν)).hom =
    (higherDirectImageZeroIso p).hom.app ((shriek j).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (smallEtalePushforward p).map ((ShriekFin.clopenIso j).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (smallEtalePushforwardComp j p).hom.app ((CurveTr.Dsh ℓ X).obj ν) := by
  rw [ug_point_app]
  simp only [higherShriekConstSourceIso, Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_inv,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.assoc, Category.comp_id]
  erw [Functor.comp_map]
  rw [← Functor.map_comp_assoc]
  erw [(higherDirectImageZeroIso p).hom.naturality_assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [clopenIso_comp_app e.hom j]
  simp only [(PF p).map_comp, Category.assoc]
  have hπ : e.hom ≫ j ≫ p = 𝟙 S := by rw [← Category.assoc]; exact h
  refine ug_chase ((PF p).map ((PF j).map (((smallEtalePullbackConstantIso e.inv).inv.app ((CurveTr.Lseq ℓ).obj ν) ≫ (shriekIsoOfIso e).inv.app ((Const S).obj ((CurveTr.Lseq ℓ).obj ν))) ≫ (ShriekFin.clopenIso e.hom).hom.app ((CurveTr.Dsh ℓ S).obj ν)))) ((PF (j ≫ p)).map (((smallEtalePullbackConstantIso e.inv).inv.app ((CurveTr.Lseq ℓ).obj ν) ≫ (shriekIsoOfIso e).inv.app ((Const S).obj ((CurveTr.Lseq ℓ).obj ν))) ≫ (ShriekFin.clopenIso e.hom).hom.app ((CurveTr.Dsh ℓ S).obj ν)))
    ((PC e.hom (j ≫ p)).hom.app ((CurveTr.Dsh ℓ S).obj ν)) (eqToHom (congrArg (fun f => (PF f).obj ((CurveTr.Dsh ℓ S).obj ν)) hπ)) ?_ ?_ ?_ ?_
  · rw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact (PF p).map_id _
  · simp only [← Functor.map_comp]
    congr 1
    rw [← Functor.map_comp_assoc]
    exact (ShriekFin.clopenIso j).hom.naturality _
  · have hx8 : (eqToHom (congrArg smallEtalePushforward h)).app ((CurveTr.Dsh ℓ S).obj ν) =
        pushEq (Category.assoc e.hom j p) ((CurveTr.Dsh ℓ S).obj ν) ≫ eqToHom (congrArg (fun f => (PF f).obj ((CurveTr.Dsh ℓ S).obj ν)) hπ) := by
      simp [eqToHom_app, pushEq]
    rw [hx8, reassoc_of% (pushComp_assoc_app e.hom j p _)]
    exact (PC j p).hom.naturality_assoc _ _
  · exact WeilConjectures.Etale.ug_L5 ℓ e (j ≫ p) hπ ν

end WeilConjectures.Etale
end

end
