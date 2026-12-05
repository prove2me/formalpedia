-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.trFree_terminal_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:17:06.635087+00:00
-- url     : https://prove2.me/submissions/ea086418-43cc-42be-92e1-4d8763b61621

import Mathlib
import Definitions.hex_05.hex_93.Def_WeilConjectures_Etale_HigherDirectImageDerived
import Definitions.hex_2e.hex_21.Def_WeilConjectures_Etale_PullbackDeg0
import Definitions.hex_18.hex_d9.Def_WeilConjectures_HigherDirectImage_CurveMVPullback
import Definitions.hex_71.hex_d4.Def_WeilConjectures_HigherDirectImage_CurveResBC
import Theorems.hex_28.hex_15.Thm_WeilConjectures_HigherDirectImage_Curve_equiv0_mk0_freeTerminal
import Theorems.hex_35.hex_42.Thm_WeilConjectures_PoincareDuality_TraceFK_betaConst_unit_tZ
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.trFree_terminal_transfer`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

theorem freeTerminalIso_generator (X : Scheme.{0}) :
    homFreeSheafEquiv (smallEtaleSiteTopology X) (termObj X)
      (const X (AddCommGrpCat.of (ULift.{1} ℤ)))
      (freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X)).hom =
    (constantSheafAdj (smallEtaleSiteTopology X) Ab.{1}
      (termIsTerminal X)).unit.app (AddCommGrpCat.of (ULift.{1} ℤ)) (ULift.up 1) := by
  have h := WeilConjectures.HigherDirectImage.Curve.equiv0_mk0_freeTerminal
    (const X (AddCommGrpCat.of (ULift.{1} ℤ)))
    (freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X)).hom
  rw [Iso.inv_hom_id, equiv₀_mk₀, Adjunction.homEquiv_id] at h
  exact h.symm

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex Opposite
open WeilConjectures.Etale
open WeilConjectures.Etale.CohPb (bcComp)
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)
namespace WeilConjectures.PoincareDuality.TraceFK

private theorem trFree_terminal_constant
    {P Q : Scheme.{0}} (p : P ⟶ Q) :
    let a := (bcTopIsTerminal p).uniqueUpToIso (termIsTerminal P)
    trFree (smallEtaleSiteTopology Q) (smallEtaleBaseChange p) (topEtale Q)
      (const P (AddCommGrpCat.of (ULift.{1} ℤ)))
      ((freeSheafFunctor (smallEtaleSiteTopology P)).map a.hom ≫
        (freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)).hom) =
    (freeSheafTerminalIso (smallEtaleSiteTopology Q) (termIsTerminal Q)).hom ≫
      betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) := by
  intro a
  let Z : Ab.{1} := AddCommGrpCat.of (ULift.{1} ℤ)
  have ha : a.hom ≫ GabberAffine.tZ p = 𝟙 _ := (bcTopIsTerminal p).hom_ext _ _
  have hm : (const P Z).obj.map (GabberAffine.tZ p).op ≫
      (const P Z).obj.map a.hom.op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, ha, op_id,
      CategoryTheory.Functor.map_id]
  have h := congrArg (fun x ↦ (const P Z).obj.map a.hom.op x) (betaConst_unit_tZ p)
  change ((const P Z).obj.map (GabberAffine.tZ p).op ≫ (const P Z).obj.map a.hom.op)
      (((betaConst p Z).hom.app (op (topEtale Q)))
        ((constantSheafAdj (smallEtaleSiteTopology Q) Ab.{1} (termIsTerminal Q)).unit.app Z
          (ULift.up 1))) = _ at h
  rw [hm] at h
  apply (homFreeSheafEquiv (smallEtaleSiteTopology Q) (topEtale Q) _).injective
  rw [homFreeSheafEquiv_trFree, homFreeSheafEquiv_naturality, homFreeSheafEquiv_comp,
    freeTerminalIso_generator, freeTerminalIso_generator]
  exact h.symm

private theorem trFree_composite_hom
    {P Q S : Scheme.{0}} (p : P ⟶ Q) (q : Q ⟶ S)
    (A : SmallEtaleAbelianSheaf P) (U : S.Etale)
    (c : freeSheaf (smallEtaleSiteTopology P)
      ((smallEtaleBaseChange p).obj ((smallEtaleBaseChange q).obj U)) ⟶ A) :
    trFree (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) U A
      ((freeSheafFunctor (smallEtaleSiteTopology P)).map ((bcComp p q).hom.app U) ≫ c) =
    trFree (smallEtaleSiteTopology S) (smallEtaleBaseChange q) U
      ((smallEtalePushforward p).obj A)
      (trFree (smallEtaleSiteTopology Q) (smallEtaleBaseChange p)
        ((smallEtaleBaseChange q).obj U) A c) ≫ (smallEtalePushforwardComp p q).hom.app A := by
  let b : (smallEtaleBaseChange (p ≫ q)).obj U ⟶
      (smallEtaleBaseChange p).obj ((smallEtaleBaseChange q).obj U) :=
    (bcComp p q).hom.app U
  let cp : freeSheaf (smallEtaleSiteTopology Q) ((smallEtaleBaseChange q).obj U) ⟶
      (smallEtalePushforward p).obj A :=
    trFree (smallEtaleSiteTopology Q) (smallEtaleBaseChange p)
      ((smallEtaleBaseChange q).obj U) A c
  let cq : freeSheaf (smallEtaleSiteTopology S) U ⟶
      (smallEtalePushforward q).obj ((smallEtalePushforward p).obj A) :=
    trFree (smallEtaleSiteTopology S) (smallEtaleBaseChange q) U
      ((smallEtalePushforward p).obj A) cp
  let x := homFreeSheafEquiv (smallEtaleSiteTopology P)
    ((smallEtaleBaseChange p).obj ((smallEtaleBaseChange q).obj U)) A c
  have hp : homFreeSheafEquiv (smallEtaleSiteTopology Q)
      ((smallEtaleBaseChange q).obj U) ((smallEtalePushforward p).obj A) cp = x :=
    homFreeSheafEquiv_trFree (smallEtaleSiteTopology Q) (smallEtaleBaseChange p) c
  have hq : homFreeSheafEquiv (smallEtaleSiteTopology S) U
      ((smallEtalePushforward q).obj ((smallEtalePushforward p).obj A)) cq =
      homFreeSheafEquiv (smallEtaleSiteTopology Q) ((smallEtaleBaseChange q).obj U)
        ((smallEtalePushforward p).obj A) cp :=
    homFreeSheafEquiv_trFree (smallEtaleSiteTopology S) (smallEtaleBaseChange q) cp
  have hleft : homFreeSheafEquiv (smallEtaleSiteTopology S) U
      ((smallEtalePushforward (p ≫ q)).obj A)
      (trFree (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) U A
        ((freeSheafFunctor (smallEtaleSiteTopology P)).map b ≫ c)) =
      A.obj.map b.op x := by
    calc
      _ = homFreeSheafEquiv (smallEtaleSiteTopology P)
          ((smallEtaleBaseChange (p ≫ q)).obj U) A
          ((freeSheafFunctor (smallEtaleSiteTopology P)).map b ≫ c) :=
        homFreeSheafEquiv_trFree (smallEtaleSiteTopology S)
          (smallEtaleBaseChange (p ≫ q)) _
      _ = A.obj.map b.op x :=
        homFreeSheafEquiv_naturality (smallEtaleSiteTopology P) b c
  have hright : homFreeSheafEquiv (smallEtaleSiteTopology S) U
      ((smallEtalePushforward (p ≫ q)).obj A)
      (cq ≫ (smallEtalePushforwardComp p q).hom.app A) = A.obj.map b.op x := by
    calc
      _ = ((smallEtalePushforwardComp p q).hom.app A).hom.app (op U)
          (homFreeSheafEquiv (smallEtaleSiteTopology S) U
            ((smallEtalePushforward q).obj ((smallEtalePushforward p).obj A)) cq) :=
        homFreeSheafEquiv_comp (smallEtaleSiteTopology S) cq
          ((smallEtalePushforwardComp p q).hom.app A)
      _ = A.obj.map b.op
          (homFreeSheafEquiv (smallEtaleSiteTopology S) U
            ((smallEtalePushforward q).obj ((smallEtalePushforward p).obj A)) cq) := by
        rw [HigherDirectImage.Res.pushforwardComp_hom_app p q A U]
        rfl
      _ = A.obj.map b.op x := congrArg (A.obj.map b.op) (hq.trans hp)
  apply (homFreeSheafEquiv (smallEtaleSiteTopology S) U
    ((smallEtalePushforward (p ≫ q)).obj A)).injective
  exact hleft.trans hright.symm

/-- Transfer of global classes along composite maps -/
theorem _root_.solution
    {P Q S : Scheme.{0}} (p : P ⟶ Q) (q : Q ⟶ S)
    (A : SmallEtaleAbelianSheaf P)
    (c : const P (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ A) :
    let ap := (bcTopIsTerminal p).uniqueUpToIso (termIsTerminal P)
    let aq := (bcTopIsTerminal q).uniqueUpToIso (termIsTerminal Q)
    let apq := (bcTopIsTerminal (p ≫ q)).uniqueUpToIso (termIsTerminal P)
    let eP := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let eQ := freeSheafTerminalIso (smallEtaleSiteTopology Q) (termIsTerminal Q)
    trFree (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) (topEtale S) A
        ((freeSheafFunctor (smallEtaleSiteTopology P)).map apq.hom ≫ eP.hom ≫ c) ≫
      (smallEtalePushforwardComp p q).inv.app A =
    trFree (smallEtaleSiteTopology S) (smallEtaleBaseChange q) (topEtale S)
      ((smallEtalePushforward p).obj A)
      ((freeSheafFunctor (smallEtaleSiteTopology Q)).map aq.hom ≫ eQ.hom ≫
        betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ (smallEtalePushforward p).map c) := by
  intro ap aq apq eP eQ
  let Z : Ab.{1} := AddCommGrpCat.of (ULift.{1} ℤ)
  let FP := freeSheafFunctor (smallEtaleSiteTopology P)
  let FQ := freeSheafFunctor (smallEtaleSiteTopology Q)
  let cI := FP.map ((smallEtaleBaseChange p).map aq.hom) ≫ FP.map ap.hom ≫ eP.hom ≫ c
  have ht : (((bcComp p q).hom.app (topEtale S)) ≫
      (smallEtaleBaseChange p).map aq.hom) ≫ ap.hom = apq.hom :=
    (termIsTerminal P).hom_ext _ _
  have hf : FP.map ((bcComp p q).hom.app (topEtale S)) ≫ cI =
      FP.map apq.hom ≫ eP.hom ≫ c := by
    dsimp only [cI]
    rw [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc, ht]
  have hi : trFree (smallEtaleSiteTopology Q) (smallEtaleBaseChange p)
      ((smallEtaleBaseChange q).obj (topEtale S)) A cI =
      FQ.map aq.hom ≫ eQ.hom ≫ betaConst p Z ≫ (smallEtalePushforward p).map c := by
    have hc : trFree (smallEtaleSiteTopology Q) (smallEtaleBaseChange p)
        (topEtale Q) A ((FP.map ap.hom ≫ eP.hom) ≫ c) =
        trFree (smallEtaleSiteTopology Q) (smallEtaleBaseChange p)
          (topEtale Q) (const P Z) (FP.map ap.hom ≫ eP.hom) ≫
            (smallEtalePushforward p).map c :=
      trFree_comp (smallEtaleSiteTopology Q) (smallEtaleBaseChange p)
        (FP.map ap.hom ≫ eP.hom) c
    have htop : trFree (smallEtaleSiteTopology Q) (smallEtaleBaseChange p)
        (topEtale Q) (const P Z) (FP.map ap.hom ≫ eP.hom) =
        eQ.hom ≫ betaConst p Z :=
      trFree_terminal_constant p
    calc
      _ = FQ.map aq.hom ≫
          trFree (smallEtaleSiteTopology Q) (smallEtaleBaseChange p)
            (topEtale Q) A (FP.map ap.hom ≫ eP.hom ≫ c) :=
        trFree_naturality (smallEtaleSiteTopology Q) (smallEtaleBaseChange p)
          aq.hom (FP.map ap.hom ≫ eP.hom ≫ c)
      _ = FQ.map aq.hom ≫
          trFree (smallEtaleSiteTopology Q) (smallEtaleBaseChange p)
            (topEtale Q) A ((FP.map ap.hom ≫ eP.hom) ≫ c) :=
        congrArg (fun d ↦ FQ.map aq.hom ≫
          trFree (smallEtaleSiteTopology Q) (smallEtaleBaseChange p) (topEtale Q) A d)
          (Category.assoc (FP.map ap.hom) eP.hom c).symm
      _ = FQ.map aq.hom ≫
          (trFree (smallEtaleSiteTopology Q) (smallEtaleBaseChange p)
            (topEtale Q) (const P Z) (FP.map ap.hom ≫ eP.hom) ≫
              (smallEtalePushforward p).map c) :=
        congrArg (FQ.map aq.hom ≫ ·) hc
      _ = _ := by
        rw [htop]
        simp only [Category.assoc]
  let t : freeSheaf (smallEtaleSiteTopology S) (topEtale S) ⟶
      (smallEtalePushforward (p ≫ q)).obj A :=
    trFree (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) (topEtale S) A
      (FP.map apq.hom ≫ eP.hom ≫ c)
  apply (cancel_mono ((smallEtalePushforwardComp p q).hom.app A)).mp
  calc
    _ = t := by
      change (t ≫ (smallEtalePushforwardComp p q).inv.app A) ≫
        (smallEtalePushforwardComp p q).hom.app A = t
      calc
        _ = t ≫ ((smallEtalePushforwardComp p q).inv.app A ≫
            (smallEtalePushforwardComp p q).hom.app A) :=
          Category.assoc _ _ _
        _ = t ≫ 𝟙 ((smallEtalePushforward (p ≫ q)).obj A) :=
          congrArg (t ≫ ·) ((smallEtalePushforwardComp p q).inv_hom_id_app A)
        _ = t := Category.comp_id t
    _ = trFree (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) (topEtale S) A
        (FP.map ((bcComp p q).hom.app (topEtale S)) ≫ cI) :=
      congrArg (trFree (smallEtaleSiteTopology S)
        (smallEtaleBaseChange (p ≫ q)) (topEtale S) A) hf.symm
    _ = _ :=
      (trFree_composite_hom p q A (topEtale S) cI).trans
        (congrArg (fun d ↦
          trFree (smallEtaleSiteTopology S) (smallEtaleBaseChange q) (topEtale S)
            ((smallEtalePushforward p).obj A) d ≫
              (smallEtalePushforwardComp p q).hom.app A) hi)

end WeilConjectures.PoincareDuality.TraceFK
end

end
