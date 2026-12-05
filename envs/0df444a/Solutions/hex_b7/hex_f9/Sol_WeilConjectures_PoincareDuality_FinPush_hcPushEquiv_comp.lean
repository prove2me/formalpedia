-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FinPush.hcPushEquiv_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:22.983179+00:00
-- url     : https://prove2.me/submissions/72a59030-9011-4a96-b99c-0a60913d080f

import Mathlib
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_2a.hex_8f.Def_WeilConjectures_PoincareDuality_FiniteEtalePushHeavy2
import Definitions.hex_0f.hex_16.Def_WeilConjectures_PoincareDuality_FiniteEtalePushHeavy3
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FinPush.hcPushEquiv_comp`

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

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.PoincareDuality.FinPush.shriek_pfl

section Natural

open TraceFormula.Finiteness

variable {U Z X X'' : Scheme.{0}}
  (j : U ⟶ X)
  [IsOpenImmersion j]
  (i : Z ⟶ X)
  [IsEmpty ↑(pullback j i)]
  (f : X'' ⟶ X)
  [IsFinite f]

end Natural

section Hc

variable {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i] (f : X'' ⟶ X) [IsFinite f]

lemma hcPushEquiv_apply (F : SmallEtaleAbelianSheaf (pullback (jCompl i) f)) (r : ℕ)
    (y : SmallEtaleCohomology X ((shriek (jCompl i)).obj
        ((smallEtalePushforward (pullback.fst (jCompl i) f)).obj F)) r) :
    hcPushEquiv i f F r y = HFinite f ((shriek (pullback.snd (jCompl i) f)).obj F) r
      (y.comp (Ext.mk₀ (TraceFormula.Finiteness.shriekPushforwardIso (jCompl i) i (openCompl_cover i) f F).hom)
        (add_zero r)) :=
  rfl

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-- The identification along a finite map respects the pairing -/
theorem _root_.solution {F G : SmallEtaleAbelianSheaf (pullback (jCompl i) f)} {r s n : ℕ}
    (x : SmallEtaleCohomology X ((shriek (jCompl i)).obj
      ((smallEtalePushforward (pullback.fst (jCompl i) f)).obj F)) r) (z : Ext F G s)
    (h : r + s = n) :
    hcPushEquiv i f G n (x.comp ((z.mapExactFunctor
        (smallEtalePushforward (pullback.fst (jCompl i) f))).mapExactFunctor (shriek (jCompl i))) h) =
      (hcPushEquiv i f F r x).comp (z.mapExactFunctor (shriek (pullback.snd (jCompl i) f))) h := by
  rw [← ExtMap.mapExactFunctor_comp_functor, hcPushEquiv_apply, hcPushEquiv_apply,
    Ext.comp_assoc_of_third_deg_zero]
  have hn : (z.mapExactFunctor (smallEtalePushforward (pullback.fst (jCompl i) f) ⋙
        shriek (jCompl i))).comp
        (Ext.mk₀ (TraceFormula.Finiteness.shriekPushforwardIso (jCompl i) i (openCompl_cover i) f G).hom)
        (add_zero s) =
      (Ext.mk₀ (TraceFormula.Finiteness.shriekPushforwardIso (jCompl i) i (openCompl_cover i) f F).hom).comp
        (z.mapExactFunctor (shriek (pullback.snd (jCompl i) f) ⋙ smallEtalePushforward f))
        (zero_add s) :=
    mapExactFunctor_natTrans _ _ (phiIso (jCompl i) i (openCompl_cover i) f).hom z
  rw [hn, ← Ext.comp_assoc_of_second_deg_zero, ExtMap.mapExactFunctor_comp_functor]
  exact HFinite_comp f _ _ h

end Hc

section Cup

variable (ℓ : ℕ)
  [Fact ℓ.Prime]
  {X X'' D : Scheme.{0}}
  (i : D ⟶ X)
  [IsClosedImmersion i]
  (f : X'' ⟶ X)
  [IsFinite f]
  [Etale (pullback.fst (jCompl i) f)]
  [IsFinite (pullback.fst (jCompl i) f)]

end Cup

section Open

variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X)

end Open

section Step1

variable (ℓ : ℕ)
  [Fact ℓ.Prime]
  {X X'' D : Scheme.{0}}
  (i : D ⟶ X)
  [IsClosedImmersion i]
  (f : X'' ⟶ X)
  [IsFinite f]
  [Etale (pullback.fst (jCompl i) f)]
  [IsFinite (pullback.fst (jCompl i) f)]

end Step1

end WeilConjectures.PoincareDuality.FinPush
end

end
