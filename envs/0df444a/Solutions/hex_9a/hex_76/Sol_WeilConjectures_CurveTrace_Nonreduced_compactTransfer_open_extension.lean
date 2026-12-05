-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.compactTransfer_open_extension
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:49:57.063655+00:00
-- url     : https://prove2.me/submissions/e9c82938-227c-4aa0-b191-a208284beea3

import Mathlib
import Definitions.hex_e2.hex_6c.Def_WeilConjectures_CurveTrace_Nonreduced_Q2OpenSheafMap
import Definitions.hex_8a.hex_3b.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransferHeavy
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans
import Theorems.hex_2c.hex_dc.Thm_WeilConjectures_CurveTrace_Nonreduced_muRestriction_isIso
import Theorems.hex_c9.hex_ea.Thm_WeilConjectures_CurveTrace_Nonreduced_pullback_forgetSupport_transferCoeff
import Theorems.hex_68.hex_08.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_muRestriction_comp
import Theorems.hex_98.hex_19.Thm_WeilConjectures_Etale_forgetSupport_comp
import Theorems.hex_c8.hex_d3.Thm_WeilConjectures_Etale_supportedTrace_eq_of_ambient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.compactTransfer_open_extension`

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

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat (supportedTrace supportedToAmbient)
open WeilConjectures.PoincareDuality.TraceFK (compactH)

namespace WeilConjectures.CurveTrace.Nonreduced

local notation "PB" => smallEtalePullback

private theorem tr_HFiniteEquiv_symm_natural {P Q : Scheme.{0}} (p : P ⟶ Q) [IsFinite p]
    {F G : SmallEtaleAbelianSheaf P} (ψ : F ⟶ G) (n : ℕ) (z : F.H n) :
    Sheaf.H.map ((smallEtalePushforward p).map ψ) n ((HFiniteEquiv p F n).symm z) =
      (HFiniteEquiv p G n).symm (Sheaf.H.map ψ n z) := by
  apply (HFiniteEquiv p G n).injective
  rw [AddEquiv.apply_symm_apply]
  change HFinite p G n (Sheaf.H.map ((smallEtalePushforward p).map ψ) n ((HFiniteEquiv p F n).symm z)) = _
  rw [Sheaf.H.map_apply, Sheaf.H.map_apply, ← Abelian.Ext.mapExactFunctor_mk₀,
    WeilConjectures.PoincareDuality.FinPush.HFinite_comp]
  have hz : HFinite p F n ((HFiniteEquiv p F n).symm z) = z := (HFiniteEquiv p F n).apply_symm_apply z
  rw [hz]

private theorem tr_read {U Q P : Scheme.{0}} (j : U ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (F : SmallEtaleAbelianSheaf P)
    {A : SmallEtaleAbelianSheaf Q} (φ : A ⟶ (shriek j).obj ((PB (j ≫ p)).obj F)) (y : A.H 2) :
    compactTransfer j p F (Sheaf.H.map φ 2 y) =
      Sheaf.H.map ((smallEtalePushforward p).map φ ≫ (supportedTrace j p).app F) 2
        ((HFiniteEquiv p A 2).symm y) := by
  rw [Sheaf.H.map_comp_apply]
  exact (congrArg (Sheaf.H.map ((supportedTrace j p).app F) 2) (tr_HFiniteEquiv_symm_natural p φ 2 y)).symm

private noncomputable def tr_m₀ {W X P T : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (j : X ⟶ P)
    [IsOpenImmersion j] (p : P ⟶ T) :
    smallEtalePullback ((ι ≫ j) ≫ p) ⋙ shriek (ι ≫ j) ⟶ smallEtalePullback (j ≫ p) ⋙ shriek j :=
  Functor.whiskerRight (eqToHom (congrArg smallEtalePullback (Category.assoc ι j p)) ≫
      (smallEtalePullbackComp ι (j ≫ p)).hom) (shriek (ι ≫ j)) ≫
    Functor.whiskerLeft (smallEtalePullback (j ≫ p) ⋙ smallEtalePullback ι) (shriekCompIso ι j).hom ≫
    (Functor.associator (smallEtalePullback (j ≫ p)) (smallEtalePullback ι) (shriek ι ⋙ shriek j)).hom ≫
    Functor.whiskerLeft (smallEtalePullback (j ≫ p))
      ((Functor.associator (smallEtalePullback ι) (shriek ι) (shriek j)).inv ≫
        Functor.whiskerRight (Functor.whiskerRight (restrIsoPullback ι).inv (shriek ι) ≫ (shriekAdj ι).counit)
          (shriek j) ≫ (shriek j).leftUnitor.hom)

private theorem tr_sheaf {k : Type} [Field k] [IsAlgClosed k] {X Y Q P : Scheme.{0}}
    (u : X ⟶ Y) (jY : Y ⟶ P) [IsOpenImmersion jY] (j : X ⟶ Q) (p : Q ⟶ P)
    (h : j ≫ p = u ≫ jY) (U : X.Opens) (hU : (U.ι ≫ j) ≫ p = (U.ι ≫ u) ≫ jY)
    (c : P ⟶ Spec (.of k)) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    (PB U.ι).map (transferCoeff u jY j p h n) ≫ muRestriction U.ι n =
      (smallEtalePullbackComp U.ι (j ≫ p)).inv.app ((shriek jY).obj (mu Y n)) ≫
        eqToHom (congrArg (fun f ↦ (PB f).obj ((shriek jY).obj (mu Y n))) (Category.assoc U.ι j p).symm) ≫
        transferCoeff (U.ι ≫ u) jY (U.ι ≫ j) p hU n := by
  let F := (shriek jY).obj (mu Y n)
  have : IsIso (muRestriction jY n) := muRestriction_isIso jY c n hn
  let fs := (shriek jY).map ((asIso (muRestriction jY n)).inv ≫
    ((restrIsoPullback jY).app (mu P n)).inv) ≫ (shriekAdj jY).counit.app (mu P n)
  have hκ : (PB (j ≫ p)).map fs ≫ muRestriction (j ≫ p) n = transferCoeff u jY j p h n :=
    pullback_forgetSupport_transferCoeff u jY j p h c n hn
  have hκU : (PB ((U.ι ≫ j) ≫ p)).map fs ≫ muRestriction ((U.ι ≫ j) ≫ p) n =
      transferCoeff (U.ι ≫ u) jY (U.ι ≫ j) p hU n :=
    pullback_forgetSupport_transferCoeff (U.ι ≫ u) jY (U.ι ≫ j) p hU c n hn
  have hT : ∀ (a b : U.toScheme ⟶ P) (e : a = b), (PB a).map fs ≫ muRestriction a n =
      eqToHom (congrArg (fun f ↦ (PB f).obj F) e) ≫ (PB b).map fs ≫ muRestriction b n := by
    rintro a b rfl
    rw [eqToHom_refl, Category.id_comp]
  have hc' : (PB U.ι).map (muRestriction (j ≫ p) n) ≫ muRestriction U.ι n =
      (smallEtalePullbackComp U.ι (j ≫ p)).inv.app (mu P n) ≫ muRestriction (U.ι ≫ j ≫ p) n :=
    (q2_muRestriction_comp (j ≫ p) U.ι c n hn).symm
  have hN : (PB U.ι).map ((PB (j ≫ p)).map fs) ≫ (smallEtalePullbackComp U.ι (j ≫ p)).inv.app (mu P n) =
      (smallEtalePullbackComp U.ι (j ≫ p)).inv.app F ≫ (PB (U.ι ≫ j ≫ p)).map fs :=
    (smallEtalePullbackComp U.ι (j ≫ p)).inv.naturality fs
  rw [← hκ, ← hκU, Functor.map_comp, Category.assoc, hc', reassoc_of% hN,
    hT (U.ι ≫ j ≫ p) ((U.ι ≫ j) ≫ p) (Category.assoc U.ι j p).symm]

private theorem tr_inner {W X P T : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (j : X ⟶ P)
    [IsOpenImmersion j] (p : P ⟶ T) (n : ℕ) [IsIso (muRestriction ι n)] (F : SmallEtaleAbelianSheaf T)
    (κ : (PB (j ≫ p)).obj F ⟶ mu X n) [IsIso κ] (κU : (PB ((ι ≫ j) ≫ p)).obj F ⟶ mu W n) [IsIso κU]
    (hs : (PB ι).map κ ≫ muRestriction ι n =
      (smallEtalePullbackComp ι (j ≫ p)).inv.app F ≫
        eqToHom (congrArg (fun f ↦ (PB f).obj F) (Category.assoc ι j p).symm) ≫ κU) :
    q2OpenSheafMap ι j n ≫ (shriek j).map (inv κ) = (shriek (ι ≫ j)).map (inv κU) ≫ (tr_m₀ ι j p).app F := by
  have hα : inv κU ≫ eqToHom (congrArg (fun f ↦ (PB f).obj F) (Category.assoc ι j p)) ≫
      (smallEtalePullbackComp ι (j ≫ p)).hom.app F = inv (muRestriction ι n) ≫ (PB ι).map (inv κ) := by
    rw [← cancel_mono ((PB ι).map κ ≫ muRestriction ι n)]
    conv_lhs => rw [hs]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      IsIso.inv_hom_id]
    rw [← Functor.map_comp_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
      IsIso.inv_hom_id]
  have nS := (shriekCompIso ι j).hom.naturality (inv κU ≫
    eqToHom (congrArg (fun f ↦ (PB f).obj F) (Category.assoc ι j p)) ≫
      (smallEtalePullbackComp ι (j ≫ p)).hom.app F)
  have nC := (shriekAdj ι).counit.naturality (inv κ)
  have nR := (restrIsoPullback ι).inv.naturality (inv κ)
  simp only [Functor.comp_map, Functor.id_map] at nS nC nR
  conv_rhs at nS => rw [hα]
  have nR' := congrArg (fun t => (shriek j).map ((shriek ι).map t)) nR
  have nC' := congrArg (fun t => (shriek j).map t) nC
  simp only [Functor.map_comp, Category.assoc] at nS nR' nC'
  simp only [tr_m₀, q2OpenSheafMap, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.leftUnitor_hom_app,
    Category.id_comp, Functor.comp_obj, eqToHom_app, Functor.map_comp,
    Category.assoc, asIso_inv, Iso.app_inv]
  rw [reassoc_of% nS, reassoc_of% nR', reassoc_of% nC']
  erw [Category.comp_id]

/-- The transfer commutes with extension by zero from an open subset -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k] {X Y Q P : Scheme.{0}}
    (u : X ⟶ Y) (jY : Y ⟶ P) [IsOpenImmersion jY] (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p]
    (h : j ≫ p = u ≫ jY) [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (U : X.Opens) (hU : (U.ι ≫ j) ≫ p = (U.ι ≫ u) ≫ jY)
    [Flat ((U.ι ≫ j) ≫ p)] [LocallyOfFinitePresentation ((U.ι ≫ j) ≫ p)]
    (c : P ⟶ Spec (.of k)) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) [IsIso (muRestriction U.ι n)]
    [IsIso (transferCoeff u jY j p h n)] [IsIso (transferCoeff (U.ι ≫ u) jY (U.ι ≫ j) p hU n)]
    (w : HcTwo (U.ι ≫ j) n) :
    compactTransfer j p ((shriek jY).obj (mu Y n))
        ((compactH j 2).map (inv (transferCoeff u jY j p h n)) (Sheaf.H.map (q2OpenSheafMap U.ι j n) 2 w)) =
      compactTransfer (U.ι ≫ j) p ((shriek jY).obj (mu Y n))
        ((compactH (U.ι ≫ j) 2).map (inv (transferCoeff (U.ι ≫ u) jY (U.ι ≫ j) p hU n)) w) := by
  let F := (shriek jY).obj (mu Y n)
  have hm : Functor.whiskerRight (tr_m₀ U.ι j p) (smallEtalePushforward p) ≫ supportedToAmbient j p =
      supportedToAmbient (U.ι ≫ j) p := by
    simp only [supportedToAmbient]
    rw [WeilConjectures.Etale.forgetSupport_comp, Functor.whiskerRight_comp]
    rfl
  have hS := WeilConjectures.Etale.supportedTrace_eq_of_ambient j (U.ι ≫ j) p _ hm
  have hSF : (supportedTrace (U.ι ≫ j) p).app F =
      (smallEtalePushforward p).map ((tr_m₀ U.ι j p).app F) ≫ (supportedTrace j p).app F := by
    rw [hS, NatTrans.comp_app, Functor.whiskerRight_app]
  have hI := tr_inner U.ι j p n F (transferCoeff u jY j p h n) (transferCoeff (U.ι ≫ u) jY (U.ι ≫ j) p hU n)
    (tr_sheaf u jY j p h U hU c n hn)
  have e1 : (compactH j 2).map (inv (transferCoeff u jY j p h n)) (Sheaf.H.map (q2OpenSheafMap U.ι j n) 2 w) =
      Sheaf.H.map (q2OpenSheafMap U.ι j n ≫ (shriek j).map (inv (transferCoeff u jY j p h n))) 2 w :=
    (Sheaf.H.map_comp_apply _ _ w).symm
  have e2 : (compactH (U.ι ≫ j) 2).map (inv (transferCoeff (U.ι ≫ u) jY (U.ι ≫ j) p hU n)) w =
      Sheaf.H.map ((shriek (U.ι ≫ j)).map (inv (transferCoeff (U.ι ≫ u) jY (U.ι ≫ j) p hU n))) 2 w := rfl
  rw [e1, e2, tr_read, tr_read, hSF, hI, Functor.map_comp, Category.assoc]

end WeilConjectures.CurveTrace.Nonreduced
end

end
