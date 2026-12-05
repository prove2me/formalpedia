-- Prove2me | solution 1 for WeilConjectures.Etale.RSts.stalkBaseChange_germ_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:19:51.390249+00:00
-- url     : https://prove2.me/submissions/26a64239-cd42-41db-bc4b-c3e6e4d938c2

import Mathlib
import Theorems.hex_f2.hex_31.Thm_WeilConjectures_CurveTrace_FrameClass_Monodromy_stalkPullback_comp
import Theorems.hex_31.hex_1a.Thm_WeilConjectures_Etale_RSts_germ_relHBaseChange_diagSec
import Theorems.hex_04.hex_59.Thm_WeilConjectures_Etale_RSts_germ_baseChange_globalSection_coeff
import Theorems.hex_95.hex_a8.Thm_WeilConjectures_Etale_higherDirectImageBaseChange_paste
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSts.stalkBaseChange_germ_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

open WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.CompactTrace

namespace WeilConjectures.Etale.RSts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp

set_option backward.isDefEq.respectTransparency.types false in

theorem ts_hgs {Z W : Scheme.{0}} (p : W ⟶ Z) (q : ℕ) {F : SmallEtaleAbelianSheaf W}
    (ξ : Abelian.Ext (freeSheaf (smallEtaleSiteTopology W) ((smallEtaleBaseChange p).obj (topEtale Z))) F q) :
    WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection p q
        ((Abelian.Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology W)).map (GabberAffine.tZ p))).comp ξ
          (zero_add q)) =
      (toHigherDirectImage p q F).app (op (topEtale Z)) ξ := by
  have h' : ((bcTopIsTerminal p).uniqueUpToIso (termIsTerminal W)).hom = inv (GabberAffine.tZ p) :=
    (termIsTerminal W).hom_ext _ _
  change (toHigherDirectImage p q F).app (op (topEtale Z))
    ((Abelian.Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology W)).map
      ((bcTopIsTerminal p).uniqueUpToIso (termIsTerminal W)).hom)).comp _ (zero_add q)) = _
  rw [h']
  congr 1
  rw [← Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, ← Functor.map_comp,
    IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Abelian.Ext.mk₀_id_comp]

set_option backward.isDefEq.respectTransparency.types false in

theorem ts_sbc {P S : Scheme.{0}} (f : P ⟶ S) {Omega : Type} [Field Omega] [IsSepClosed Omega]
    (s : Spec (.of Omega) ⟶ S) (q : ℕ) (F : SmallEtaleAbelianSheaf P) :
    stalkBaseChange f s q F =
      (stalkToPulledStalkIso s).hom.app ((higherDirectImage f q).obj F) ≫
        (Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).sheafFiber.map
          (higherDirectImageBaseChange (IsPullback.of_hasPullback f s) q F) := by
  simp [stalkBaseChange, stalkBaseChangeNat, higherDirectImageBaseChangeNat]

set_option backward.isDefEq.respectTransparency.types false in

theorem ts_sfpT {S S' : Scheme.{0}} (σ : S' ⟶ S) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (t u : Spec (.of Ω) ⟶ S') (h : t = u) (R : SmallEtaleAbelianSheaf S)
    (e₁ : (Scheme.pointSmallEtale (t ≫ σ)).sheafFiber.obj R = (Scheme.pointSmallEtale (u ≫ σ)).sheafFiber.obj R)
    (e₂ : (Scheme.pointSmallEtale t).sheafFiber.obj ((smallEtalePullback σ).obj R) =
      (Scheme.pointSmallEtale u).sheafFiber.obj ((smallEtalePullback σ).obj R)) :
    eqToHom e₁ ≫ (sheafFiberPullbackIso σ u).hom.app R =
      (sheafFiberPullbackIso σ t).hom.app R ≫ eqToHom e₂ := by
  subst h
  simp

set_option backward.isDefEq.respectTransparency.types false in

theorem ts_stPS {S S' : Scheme.{0}} (σ : S' ⟶ S) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s' : Spec (.of Ω) ⟶ S') (R : SmallEtaleAbelianSheaf S) :
    (stalkToPulledStalkIso (s' ≫ σ)).hom.app R ≫
        (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber.map ((smallEtalePullbackComp s' σ).hom.app R) =
      (sheafFiberPullbackIso σ s').hom.app R ≫
        (stalkToPulledStalkIso s').hom.app ((smallEtalePullback σ).obj R) := by
  have hc := WeilConjectures.CurveTrace.FrameClass.Monodromy.stalkPullback_comp σ s'
    (𝟙 (Spec (.of Ω))) R
  have ht := ts_sfpT σ s' (𝟙 (Spec (.of Ω)) ≫ s') (Category.id_comp s').symm R
    (by rw [Category.id_comp]) (by rw [Category.id_comp])
  simp only [stalkToPulledStalkIso, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
    Category.assoc]
  rw [← reassoc_of% ht, ← hc]
  simp only [eqToHom_trans_assoc]

set_option backward.isDefEq.respectTransparency.types false in

theorem ts_cri {X Y X' Y' X'' Y'' : Scheme.{0}} {f : Y ⟶ X} {f' : Y' ⟶ X'} {f'' : Y'' ⟶ X''}
    {g₂ : X' ⟶ X} {g₂' : Y' ⟶ Y} {g₁ : X'' ⟶ X'} {g₁' : Y'' ⟶ Y'}
    (h₂ : IsPullback g₂' f' f g₂) (h₁ : IsPullback g₁' f'' f' g₁) {k : Y'' ⟶ Y} (hk : g₁' ≫ g₂' = k)
    (h : IsPullback k f'' f (g₁ ≫ g₂)) (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    higherDirectImageBaseChange h q G =
      (smallEtalePullbackComp g₁ g₂).hom.app ((higherDirectImage f q).obj G) ≫
        (smallEtalePullback g₁).map (higherDirectImageBaseChange h₂ q G) ≫
        higherDirectImageBaseChange h₁ q ((smallEtalePullback g₂').obj G) ≫
        (higherDirectImage f'' q).map ((smallEtalePullbackComp g₁' g₂').inv.app G ≫
          eqToHom (congrArg (fun m : Y'' ⟶ Y => (smallEtalePullback m).obj G) hk)) := by
  subst hk
  rw [eqToHom_refl, Category.comp_id]
  exact WeilConjectures.Etale.higherDirectImageBaseChange_paste h₂ h₁ q G

set_option backward.isDefEq.respectTransparency.types false in

/-- The stalk base change of a germ at an étale neighbourhood -/
theorem _root_.solution {S P P' : Scheme.{0}} (W : S.Etale) {f : P ⟶ S} {f' : P' ⟶ W.left} {vP : P' ⟶ P}
    (hPf : IsPullback vP f' f W.hom) [QuasiCompact f] [QuasiSeparated f] (hqc : QuasiCompact f')
    (hqs : QuasiSeparated f')
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ W.left) (G : SmallEtaleAbelianSheaf P)
    (x : Abelian.Ext (freeSheaf (smallEtaleSiteTopology P) ((smallEtaleBaseChange f).obj W)) G 2)
    {iF : pullback f (s' ≫ W.hom) ⟶ P'} (hfst : iF ≫ vP = pullback.fst f (s' ≫ W.hom))
    (hsnd : iF ≫ f' = pullback.snd f (s' ≫ W.hom) ≫ s')
    (c : (smallEtalePullback iF).obj ((smallEtalePullback vP).obj G) ⟶
      (smallEtalePullback (pullback.fst f (s' ≫ W.hom))).obj G)
    (hc : c = (smallEtalePullbackComp iF vP).inv.app G ≫
      eqToHom (congrArg (fun m : pullback f (s' ≫ W.hom) ⟶ P => (smallEtalePullback m).obj G) hfst)) :
    stalkBaseChange f (s' ≫ W.hom) 2 G
      ((Scheme.pointSmallEtale (s' ≫ W.hom)).toPresheafFiber W (Over.homMk s' rfl)
        ((higherDirectImage f 2).obj G).obj ((toHigherDirectImage f 2 G).app (op W) x)) =
    cohomologyToStalk (pullback.snd f (s' ≫ W.hom)) 2 _
      (WeilConjectures.P1Proper.ElemFib.extTopEquiv _ 2
        ((GabberAffine.res iF ((smallEtalePullback vP).obj G) 2
          ((Abelian.Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology P')).map (GabberAffine.tZ f'))).comp
            ((relHPre f' 2 ((smallEtalePullback vP).obj G)).map (diagSec W : topEtale W.left ⟶ _).op
              (relHBaseChange hPf 2 G W x)) (zero_add 2))).comp (Abelian.Ext.mk₀ c) (add_zero 2))) := by
  haveI := hqc
  haveI := hqs
  have h₀ : IsPullback (iF ≫ vP) (pullback.snd f (s' ≫ W.hom)) f (s' ≫ W.hom) := by
    rw [hfst]; exact IsPullback.of_hasPullback f (s' ≫ W.hom)
  have h₁ : IsPullback iF (pullback.snd f (s' ≫ W.hom)) f' s' := IsPullback.of_right h₀ hsnd hPf
  have hD := ts_cri hPf h₁ hfst (IsPullback.of_hasPullback f (s' ≫ W.hom)) 2 G
  rw [← hc] at hD
  have hW := WeilConjectures.Etale.RSts.germ_relHBaseChange_diagSec W hPf hqc hqs s' 2 G x
  have hS := ConcreteCategory.congr_hom (ts_stPS W.hom s' ((higherDirectImage f 2).obj G))
    ((Scheme.pointSmallEtale (s' ≫ W.hom)).toPresheafFiber W (Over.homMk s' rfl)
      ((higherDirectImage f 2).obj G).obj ((toHigherDirectImage f 2 G).app (op W) x))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hS
  have hN := fun y => ConcreteCategory.congr_hom
    ((stalkToPulledStalkIso s').hom.naturality (higherDirectImageBaseChange hPf 2 G)) y
  simp only [ConcreteCategory.comp_apply, Functor.comp_map] at hN
  rw [ts_sbc, ConcreteCategory.comp_apply, hD]
  simp only [Functor.map_comp, ConcreteCategory.comp_apply]
  rw [hS, ← hN, hW, ← ts_hgs f' 2 _]
  exact WeilConjectures.Etale.RSts.germ_baseChange_globalSection_coeff h₁ 2 _ c _

end WeilConjectures.Etale.RSts
end

end
