-- Prove2me | solution 1 for WeilConjectures.Etale.c13_Co
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:23:32.330493+00:00
-- url     : https://prove2.me/submissions/45ebf483-e5d4-4317-adcf-d360fa4afcff

import Mathlib
import Definitions.hex_b5.hex_fb.Def_WeilConjectures_PoincareDuality_TraceFKVerticalPushComp
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Theorems.hex_27.hex_7e.Thm_WeilConjectures_CurveTrace_Trace_IteratedBaseChange_smallEtalePushforwardComp_assoc
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.c13_Co`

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "PF" => smallEtalePushforward
local notation "PC" => smallEtalePushforwardComp

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem c13_assocInv {A B C D : Scheme.{0}} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D)
    (H : SmallEtaleAbelianSheaf A) :
    (PC (a ≫ b) c).inv.app H ≫ (PF c).map ((PC a b).inv.app H) =
      pushEq (Category.assoc a b c) H ≫ (PC a (b ≫ c)).inv.app H ≫ (PC b c).inv.app ((PF a).obj H) := by
  rw [← cancel_epi ((PF c).map ((PC a b).hom.app H) ≫ (PC (a ≫ b) c).hom.app H)]
  simp only [Category.assoc]
  rw [reassoc_of% (pushComp_assoc_app a b c H)]
  simp only [Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
  rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  rfl

private theorem c13_transportInv {A B C : Scheme.{0}} (a : A ⟶ B) {b b' : B ⟶ C} (e : b = b')
    (H : SmallEtaleAbelianSheaf A) :
    (PC a b).inv.app H ≫ pushEq e ((PF a).obj H) = pushEq (congrArg (fun z => a ≫ z) e) H ≫ (PC a b').inv.app H := by
  subst e
  simp only [pushEq, eqToHom_refl, Category.id_comp]
  exact Category.comp_id _

private theorem c13_coh {A B C D E : Scheme.{0}} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E)
    {g : A ⟶ E} (e : g = a ≫ ((b ≫ c) ≫ d)) (e2 : g = (a ≫ b) ≫ (c ≫ d)) (H : SmallEtaleAbelianSheaf A) :
    pushEq e H ≫ (PC a ((b ≫ c) ≫ d)).inv.app H ≫ (PC (b ≫ c) d).inv.app ((PF a).obj H) ≫
      (PF d).map ((PC b c).inv.app ((PF a).obj H)) ≫ (PC c d).hom.app ((PF b).obj ((PF a).obj H)) ≫
      (PF (c ≫ d)).map ((PC a b).hom.app H) =
    pushEq e2 H ≫ (PC (a ≫ b) (c ≫ d)).inv.app H := by
  subst e
  rw [reassoc_of% (c13_assocInv b c d ((PF a).obj H)), Iso.inv_hom_id_app_assoc]
  rw [← cancel_mono ((PF (c ≫ d)).map ((PC a b).inv.app H))]
  simp only [Category.assoc]
  rw [← Functor.map_comp, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [c13_assocInv a b (c ≫ d) H]
  rw [reassoc_of% (c13_transportInv a (Category.assoc b c d) H)]
  simp only [pushEq, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Coherence of composites of pushforwards through a clopen extension by zero -/
theorem _root_.solution {A B C D E : Scheme.{0}} (a : A ⟶ B) [IsOpenImmersion a] [IsClosedImmersion a]
    (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E) {g : A ⟶ E} (e : g = a ≫ ((b ≫ c) ≫ d))
    (e2 : g = (a ≫ b) ≫ (c ≫ d)) (Λ : SmallEtaleAbelianSheaf A) :
    pushEq e Λ ≫ (PC a ((b ≫ c) ≫ d)).inv.app Λ ≫
      (PF ((b ≫ c) ≫ d)).map ((ShriekFin.clopenIso a).inv.app Λ) ≫
      (PC (b ≫ c) d).inv.app ((shriek a).obj Λ) ≫ (PF d).map ((PC b c).inv.app ((shriek a).obj Λ)) ≫
      (PC c d).hom.app ((PF b).obj ((shriek a).obj Λ)) ≫
      (PF (c ≫ d)).map ((PF b).map ((ShriekFin.clopenIso a).hom.app Λ) ≫ (PC a b).hom.app Λ) =
    pushEq e2 Λ ≫ (PC (a ≫ b) (c ≫ d)).inv.app Λ := by
  have nT : (PF ((b ≫ c) ≫ d)).map ((ShriekFin.clopenIso a).inv.app Λ) ≫
      (PC (b ≫ c) d).inv.app ((shriek a).obj Λ) ≫ (PF d).map ((PC b c).inv.app ((shriek a).obj Λ)) ≫
      (PC c d).hom.app ((PF b).obj ((shriek a).obj Λ)) =
      (PC (b ≫ c) d).inv.app ((PF a).obj Λ) ≫ (PF d).map ((PC b c).inv.app ((PF a).obj Λ)) ≫
      (PC c d).hom.app ((PF b).obj ((PF a).obj Λ)) ≫
      (PF (c ≫ d)).map ((PF b).map ((ShriekFin.clopenIso a).inv.app Λ)) := by
    have n1 := (PC (b ≫ c) d).inv.naturality ((ShriekFin.clopenIso a).inv.app Λ)
    have n2 := (PC b c).inv.naturality ((ShriekFin.clopenIso a).inv.app Λ)
    have n3 := (PC c d).hom.naturality ((PF b).map ((ShriekFin.clopenIso a).inv.app Λ))
    simp only [Functor.comp_map] at n1 n2 n3
    rw [reassoc_of% n1, ← Functor.map_comp_assoc, n2, Functor.map_comp_assoc, n3]
  have tail : (PF (c ≫ d)).map ((PF b).map ((ShriekFin.clopenIso a).inv.app Λ)) ≫
      (PF (c ≫ d)).map ((PF b).map ((ShriekFin.clopenIso a).hom.app Λ) ≫ (PC a b).hom.app Λ) =
      (PF (c ≫ d)).map ((PC a b).hom.app Λ) := by
    rw [← Functor.map_comp, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← c13_coh a b c d e e2 Λ, reassoc_of% nT, tail]

end WeilConjectures.Etale
end

end
