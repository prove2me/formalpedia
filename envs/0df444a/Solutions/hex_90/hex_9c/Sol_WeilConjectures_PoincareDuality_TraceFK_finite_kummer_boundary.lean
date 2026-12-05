-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.finite_kummer_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:50.411644+00:00
-- url     : https://prove2.me/submissions/069c9049-2bf0-4e33-ba83-963948fb5385

import Mathlib
import Definitions.hex_5e.hex_a9.Def_WeilConjectures_Etale_ExtMapFunctor
import Definitions.hex_e7.hex_8f.Def_WeilConjectures_Etale_Kummer
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.finite_kummer_boundary`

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
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.FinPush

namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

private lemma boundary_naturality {C : Type*} [Category* C] [Abelian C] [HasExt C]
    {S T : ShortComplex C} (hs : S.ShortExact) (ht : T.ShortExact)
    (a : S ⟶ T) {D : C} (w : Ext D S.X₃ 1) :
    (w.comp hs.extClass (rfl : 1 + 1 = 2)).comp (Ext.mk₀ a.τ₁) (add_zero 2) =
      (w.comp (Ext.mk₀ a.τ₃) (add_zero 1)).comp ht.extClass rfl := by
  rw [Ext.comp_assoc_of_third_deg_zero, hs.extClass_naturality ht a,
    ← Ext.comp_assoc_of_second_deg_zero]

set_option backward.isDefEq.respectTransparency.types false in

/-- Finite pushforward commutes with the Kummer boundary -/
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    (n : ℕ) [NeZero n] (hx : IsUnit (n : Γ(X, ⊤))) (hy : IsUnit (n : Γ(Y, ⊤)))
    (a : (Kummer.shortComplex X n).map (smallEtalePushforward f) ⟶ Kummer.shortComplex Y n)
    (z : (Gm X).H 1) :
    Sheaf.H.map a.τ₁ 2 ((HFiniteEquiv f (mu X n) 2).symm
      (z.comp (Kummer.shortExact n hx).extClass rfl)) =
      (Sheaf.H.map a.τ₃ 1 ((HFiniteEquiv f (Gm X) 1).symm z)).comp
        (Kummer.shortExact n hy).extClass rfl := by
  let p := smallEtalePushforward f
  let sx := Kummer.shortExact n hx
  let sy := Kummer.shortExact n hy
  let sp := sx.map_of_exact p
  let w := (HFiniteEquiv f (Gm X) 1).symm z
  have hw : (HFiniteEquiv f (Gm X) 1) w = z := AddEquiv.apply_symm_apply _ _
  have hc : sp.extClass = sx.extClass.mapExactFunctor p :=
    (Ext.mapExactFunctor_extClass p sx).symm
  have hcomp : (HFiniteEquiv f (mu X n) 2) (w.comp sp.extClass rfl) =
      z.comp sx.extClass rfl := by
    rw [hc]
    exact (HFinite_comp f w sx.extClass rfl).trans
      (congrArg (fun b ↦ b.comp sx.extClass rfl) hw)
  have hh : (HFiniteEquiv f (mu X n) 2).symm (z.comp sx.extClass rfl) =
      w.comp sp.extClass rfl := by
    rw [← hcomp, AddEquiv.symm_apply_apply]
  change Sheaf.H.map a.τ₁ 2 ((HFiniteEquiv f (mu X n) 2).symm (z.comp sx.extClass rfl)) =
    (Sheaf.H.map a.τ₃ 1 w).comp sy.extClass rfl
  rw [hh]
  simp only [Sheaf.H.map_apply]
  exact boundary_naturality sp sy a w

end WeilConjectures.PoincareDuality.TraceFK
end

end
