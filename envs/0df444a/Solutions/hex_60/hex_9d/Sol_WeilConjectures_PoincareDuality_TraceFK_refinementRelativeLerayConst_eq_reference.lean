-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.refinementRelativeLerayConst_eq_reference
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:33:38.783148+00:00
-- url     : https://prove2.me/submissions/4447e338-029f-468d-b732-3628acc76596

import Mathlib
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_ea.hex_4b.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeCurveHeavy
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans
import Theorems.hex_3c.hex_e8.Thm_WeilConjectures_PoincareDuality_TraceFK_finiteLeray_comp
import Theorems.hex_01.hex_2d.Thm_WeilConjectures_PoincareDuality_TraceFK_refinementRelativePushMap_const

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.refinementRelativeLerayConst_eq_reference`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Gen

universe w w' u u' v v'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F F' : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

theorem mapExactFunctor_id [EnoughInjectives C] {X Y : C} {n : ℕ} (x : Ext X Y n) :
    x.mapExactFunctor (𝟭 C) = x := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    rw [Ext.mapExactFunctor_mk₀]
    rfl
  | succ n ih =>
    obtain ⟨x', rfl⟩ := ExtMap.exists_comp_extClass x
    rw [Ext.mapExactFunctor_comp, ih x', Ext.mapExactFunctor_extClass]
    rfl

end Gen

section HFin

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

lemma HFinite_comp {A B : SmallEtaleAbelianSheaf Y} {r s n : ℕ}
    (w : SmallEtaleCohomology X ((smallEtalePushforward f).obj A) r) (v : Ext A B s)
    (h : r + s = n) :
    HFinite f B n (w.comp (v.mapExactFunctor (smallEtalePushforward f)) h) =
      (HFinite f A r w).comp v h := by
  simp only [HFinite, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.mk'_apply,
    extAdj_apply]
  rw [Ext.mapExactFunctor_comp, ← ExtMap.mapExactFunctor_comp_functor,
    Ext.comp_assoc_of_third_deg_zero,
    mapExactFunctor_natTrans _ _ (smallEtalePullbackPushforwardAdjunction f).counit v,
    mapExactFunctor_id, ← Ext.comp_assoc_of_second_deg_zero]
  exact (Ext.comp_assoc _ _ v (zero_add r) h (by omega)).symm

end HFin

end WeilConjectures.PoincareDuality.FinPush
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality.FinPush

namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

set_option backward.isDefEq.respectTransparency.types false in

theorem chartHFinite_symm_map {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    {F G : SmallEtaleAbelianSheaf X} (a : F ⟶ G) (m : ℕ) (z : F.H m) :
    (HFiniteEquiv f G m).symm (Sheaf.H.map a m z) =
      Sheaf.H.map ((smallEtalePushforward f).map a) m ((HFiniteEquiv f F m).symm z) := by
  let P := smallEtalePushforward f
  let w := (HFiniteEquiv f F m).symm z
  apply (HFiniteEquiv f G m).injective
  rw [AddEquiv.apply_symm_apply]
  change z.comp (Ext.mk₀ a) (add_zero m) = HFinite f G m
    (w.comp (Ext.mk₀ (P.map a)) (add_zero m))
  rw [← Ext.mapExactFunctor_mk₀]
  exact ((HFinite_comp f w (Ext.mk₀ a) (add_zero m)).trans
    (congrArg (fun b ↦ b.comp (Ext.mk₀ a) (add_zero m))
      (AddEquiv.apply_symm_apply (HFiniteEquiv f F m) z))).symm

variable {k : Type}
  [Field k]
  [IsAlgClosed k]
  {X Y : Scheme.{0}}
  [IsIntegral X]
  [IsIntegral Y]
  (f : X ⟶ Y)
  [IsFinite f]
  [Flat f]
  [LocallyOfFinitePresentation f]
  [IsDominant f]
  [IsLocallyNoetherian Y]
  (cX : X ⟶ Spec (.of k))
  [IsProper cX]
  [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k))
  [IsProper cY]
  [SmoothOfRelativeDimension 1 cY]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward

set_option backward.isDefEq.respectTransparency.types false in
private theorem finiteLeray_map {X Y : Scheme.{0}} (p : X ⟶ Y) [IsFinite p]
    {G D : SmallEtaleAbelianSheaf X} (a : G ⟶ D) (m : ℕ)
    (z : ((PF p).obj G).H m) :
    Sheaf.H.map a m (HFiniteEquiv p G m z) =
      HFiniteEquiv p D m (Sheaf.H.map ((PF p).map a) m z) := by
  apply (HFiniteEquiv p D m).symm.injective
  rw [AddEquiv.symm_apply_apply, chartHFinite_symm_map, AddEquiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency.types false in

/-- The constant comparison agrees with the reference one -/
theorem _root_.solution {U P Q Y : Scheme.{0}} (j : U ⟶ P)
    (j' : U ⟶ Q) [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) [IsFinite r] [IsFinite p]
    (A : Ab.{1}) (m : ℕ) (z : ((shriek j').obj (const U A)).H m) :
    refinementRelativeLerayConst j j' h p A m z = HFiniteEquiv r ((shriek j).obj (const U A)) m
      (Sheaf.H.map (normalizedRefinementSupportMap j j' h A) m z) := by
  let F := const Y A
  let C := const U A
  let G₀ := (shriek j').obj ((PB (j' ≫ p)).obj F)
  let G := (shriek j).obj ((PB (j ≫ (r ≫ p))).obj F)
  let D₀ := (shriek j').obj C
  let D := (shriek j).obj C
  let e₀ := (shriek j').mapIso (constIso (j' ≫ p) A)
  let e := (shriek j).mapIso (constIso (j ≫ (r ≫ p)) A)
  let s := normalizedRefinementSupportMap j j' h A
  let q := (smallEtalePushforwardComp r p).hom.app D
  let μ := refinementRelativePushMap j j' h p F
  let v := (HFiniteEquiv p D₀ m).symm z
  let w := (HFiniteEquiv p G₀ m).symm (Sheaf.H.map e₀.inv m z)
  have hw : w = Sheaf.H.map ((PF p).map e₀.inv) m v :=
    chartHFinite_symm_map p e₀.inv m z
  have he : μ ≫ (PF (r ≫ p)).map e.hom = (PF p).map e₀.hom ≫ (PF p).map s ≫ q :=
    refinementRelativePushMap_const j j' h p A
  have hz : Sheaf.H.map ((PF p).map e₀.hom) m w = v := by
    rw [hw, ← Sheaf.H.map_comp_apply, ← (PF p).map_comp, e₀.inv_hom_id, (PF p).map_id]
    exact Sheaf.H.map_id_apply v
  change Sheaf.H.map e.hom m
    (HFiniteEquiv (r ≫ p) G m (Sheaf.H.map μ m w)) = _
  rw [finiteLeray_map, ← Sheaf.H.map_comp_apply, he, Sheaf.H.map_comp_apply, hz,
    Sheaf.H.map_comp_apply, finiteLeray_comp, ← finiteLeray_map, AddEquiv.apply_symm_apply]

end WeilConjectures.PoincareDuality.TraceFK
end

end
