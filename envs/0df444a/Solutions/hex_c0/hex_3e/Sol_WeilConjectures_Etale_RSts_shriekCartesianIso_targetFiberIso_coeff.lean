-- Prove2me | solution 1 for WeilConjectures.Etale.RSts.shriekCartesianIso_targetFiberIso_coeff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:46:41.491394+00:00
-- url     : https://prove2.me/submissions/c5ea97be-daf4-4363-9624-fad789b1cb83

import Mathlib
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison
import Theorems.hex_c5.hex_88.Thm_WeilConjectures_Etale_shriekCartesianIso_paste
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSts.shriekCartesianIso_targetFiberIso_coeff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.CurveTrace.ParallelComponents.Pasting
namespace WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

variable {U X X' : Scheme.{0}} (j : U ⟶ X) [Etale j] (g : X' ⟶ X)

theorem shriekSiteIso_inv_eq_cartesian (W : SmallEtaleSite U) :
    (shriekSiteIso j g).inv.app W =
      (shriekCartesianSiteIso j g (pullback.fst j g) (pullback.snd j g)
        (IsPullback.of_hasPullback j g)).hom.app W := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · simp [shriekSiteIso, shriekCartesianSiteIso]
  · simp [shriekSiteIso, shriekCartesianSiteIso]

theorem restrPushforwardIso_eq_cartesian :
    restrPushforwardIso j g = restrCartesianPushforwardIso j g (pullback.fst j g) (pullback.snd j g)
      (IsPullback.of_hasPullback j g) := by
  apply Iso.ext
  ext G : 2
  apply Sheaf.hom_ext
  ext V : 1
  have hN : (shriekSiteIso j g).inv = (shriekCartesianSiteIso j g (pullback.fst j g)
      (pullback.snd j g) (IsPullback.of_hasPullback j g)).hom :=
    NatTrans.ext (funext (shriekSiteIso_inv_eq_cartesian j g))
  simp [restrPushforwardIso, restrCartesianPushforwardIso, Functor.sheafPushforwardContinuousComp',
    Functor.sheafPushforwardContinuousIso]
  rw [hN]

theorem shriekBaseChangeIso_eq_cartesian :
    shriekBaseChangeIso j g = shriekCartesianIso j g (pullback.fst j g) (pullback.snd j g)
      (IsPullback.of_hasPullback j g) := by
  unfold shriekBaseChangeIso shriekCartesianIso
  rw [restrPushforwardIso_eq_cartesian]

end WeilConjectures.CurveTrace.Twist
end

end

section

set_option autoImplicit false
set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

open WeilConjectures.CompactTrace

namespace WeilConjectures.Etale.RSts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp

set_option backward.isDefEq.respectTransparency.types false in

theorem ts_sciP {U X Y P : Scheme.{0}} (j : U ⟶ X) [AlgebraicGeometry.Etale j] (f : Y ⟶ X) {p p' : P ⟶ U}
    (j' : P ⟶ Y) [AlgebraicGeometry.Etale j']
    (H : IsPullback p j' j f) (H' : IsPullback p' j' j f) (hp : p = p') (A : Ab.{1}) :
    (shriekCartesianIso j f p j' H).hom.app (const U A) ≫ (shriek j').map (constIso p A).hom =
      (shriekCartesianIso j f p' j' H').hom.app (const U A) ≫ (shriek j').map (constIso p' A).hom := by
  subst hp
  rfl

set_option backward.isDefEq.respectTransparency.types false in

/-- Compatibility of coefficients along two cartesian squares -/
theorem _root_.solution {X P X' P' Ps : Scheme.{0}} (a : X ⟶ P) [IsOpenImmersion a] (a' : X' ⟶ P') [IsOpenImmersion a']
    {vX : X' ⟶ X} {vP : P' ⟶ P} (hJf : IsPullback vX a' a vP) (iF : Ps ⟶ P') {k : Ps ⟶ P} (hk : iF ≫ vP = k)
    {uF : pullback a k ⟶ X'} (hJ' : IsPullback uF (pullback.snd a k) a' iF) (Λ : Ab.{1}) :
    (smallEtalePullback iF).map ((shriekCartesianIso a vP vX a' hJf).hom.app (const X Λ) ≫
        (shriek a').map (constIso vX Λ).hom) ≫
      ((shriekCartesianIso a' iF uF (pullback.snd a k) hJ').hom.app (const X' Λ) ≫
        (shriek (pullback.snd a k)).map (constIso uF Λ).hom) ≫ (targetFiberIso a k Λ).inv =
    (smallEtalePullbackComp iF vP).inv.app (targetCoefficient a Λ) ≫
      eqToHom (congrArg (fun m : Ps ⟶ P => (smallEtalePullback m).obj (targetCoefficient a Λ)) hk) := by
  subst hk
  have hp : uF ≫ vX = pullback.fst a (iF ≫ vP) := by
    rw [← cancel_mono a, Category.assoc, hJf.w, ← Category.assoc, hJ'.w, Category.assoc, pullback.condition]
  have h2 := WeilConjectures.Etale.shriekCartesianIso_paste a hJf hJ' (const X Λ)
  have h3 := WeilConjectures.CurveTrace.Twist.shriekBaseChangeIso_eq_cartesian a (iF ≫ vP)
  have h4 := ts_sciP a (iF ≫ vP) (pullback.snd a (iF ≫ vP)) (hJ'.paste_horiz hJf)
    (IsPullback.of_hasPullback a (iF ≫ vP)) hp Λ
  have hn := (shriekCartesianIso a' iF uF (pullback.snd a (iF ≫ vP)) hJ').hom.naturality (constIso vX Λ).hom
  simp only [Functor.comp_map] at hn
  have hcc := constIso_comp_hom vX uF Λ
  have key : (smallEtalePullback iF).map ((shriekCartesianIso a vP vX a' hJf).hom.app (const X Λ) ≫
        (shriek a').map (constIso vX Λ).hom) ≫
      ((shriekCartesianIso a' iF uF (pullback.snd a (iF ≫ vP)) hJ').hom.app (const X' Λ) ≫
        (shriek (pullback.snd a (iF ≫ vP))).map (constIso uF Λ).hom) =
      (smallEtalePullbackComp iF vP).inv.app (targetCoefficient a Λ) ≫ (targetFiberIso a (iF ≫ vP) Λ).hom := by
    rw [targetFiberIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, h3, ← h4, h2]
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [reassoc_of% hn]
    simp only [← Functor.map_comp, hcc]
  rw [eqToHom_refl, Category.comp_id, ← Category.assoc, key, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end WeilConjectures.Etale.RSts
end

end
