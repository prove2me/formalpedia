-- Prove2me | solution 1 for WeilConjectures.Etale.lerayNativeLevelsNatIso_clopen_degreeZero_proper
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T02:12:53.063876+00:00
-- url     : https://prove2.me/submissions/086df0ae-0d50-4c33-b81d-a5db6ea9e94d

import Mathlib
import Definitions.hex_b5.hex_fb.Def_WeilConjectures_PoincareDuality_TraceFKVerticalPushComp
import Definitions.hex_d9.hex_c1.Def_WeilConjectures_PoincareDuality_TraceFKQfTracePointModelHeavy
import Theorems.hex_27.hex_7e.Thm_WeilConjectures_CurveTrace_Trace_IteratedBaseChange_smallEtalePushforwardComp_assoc
import Theorems.hex_12.hex_d0.Thm_WeilConjectures_Etale_lerayIndependentNatIso_clopenPair_degreeZero_read
import Theorems.hex_26.hex_58.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_eq_shriekCorner
import Theorems.hex_61.hex_0a.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_changeTotal
import Theorems.hex_bc.hex_bb.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_clopen_degreeZero_read
import Theorems.hex_fa.hex_2c.Thm_WeilConjectures_Etale_lerayShriekCorner_proper_zero_app

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayNativeLevelsNatIso_clopen_degreeZero_proper`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

theorem locallyProjective_of_isClosedImmersion (K : Type) [Field K] {X V : Scheme.{0}}
    (g : V ⟶ Spec (.of K)) [LocallyOfFiniteType g] (i : X ⟶ V) [IsClosedImmersion i] :
    LocallyProjective K i := by
  have h := ModEll.PNHc.locallyProjective_of_closed K g 0
    (i ≫ inv (pullback.snd (ProjSpace.π K 0) g))
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h

end WeilConjectures.TraceFormula.Glue
end

end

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
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor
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

private theorem c13_Co {A B C D E : Scheme.{0}} (a : A ⟶ B) [IsOpenImmersion a] [IsClosedImmersion a]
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

private theorem c13_chase {𝒞 : Type*} [Category* 𝒞]
    {O0 O1 O2 RelativeModel O4 O5 O6 O7 O8 O9 O10 O11 O12 O13 O14 O15 O16 : 𝒞}
    {c0 : O0 ⟶ O1} {HAll : O1 ⟶ O2} {Hr : O1 ⟶ RelativeModel} {HPhi : RelativeModel ⟶ O2} {hq' : O2 ⟶ O4} {ckq' : O4 ⟶ O5}
    {pckq' : O5 ⟶ O6} {hq : RelativeModel ⟶ O7} {Kφ : O7 ⟶ O4} {ckq : O7 ⟶ O8} {Kφ' : O8 ⟶ O5} {pckq : O8 ⟶ O9}
    {KQφ : O9 ⟶ O6} {hp0 : O0 ⟶ O10} {Ψ : O10 ⟶ O7} {cjp : O10 ⟶ O11} {pcjp : O11 ⟶ O12}
    {a1 : O12 ⟶ O13} {a2 : O13 ⟶ O14} {a3 : O14 ⟶ O15} {a4 : O15 ⟶ O16} {a5 : O16 ⟶ O8}
    {ckinv : O8 ⟶ O7} {E2PC : O12 ⟶ O6}
    (hL : HAll = Hr ≫ HPhi) (CR : c0 ≫ Hr ≫ hq = hp0 ≫ Ψ) (N1 : HPhi ≫ hq' = hq ≫ Kφ)
    (N2 : Kφ ≫ ckq' = ckq ≫ Kφ') (N3 : Kφ' ≫ pckq' = pckq ≫ KQφ)
    (hΨ : Ψ = (cjp ≫ pcjp ≫ a1 ≫ a2 ≫ a3) ≫ (a4 ≫ a5 ≫ ckinv))
    (hck : ckinv ≫ ckq = 𝟙 O8) (Co : a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ pckq ≫ KQφ = E2PC) :
    c0 ≫ HAll ≫ hq' ≫ ckq' ≫ pckq' = hp0 ≫ cjp ≫ pcjp ≫ E2PC := by
  subst hL hΨ
  simp only [Category.assoc]
  rw [reassoc_of% N1, reassoc_of% N2, N3, reassoc_of% CR, reassoc_of% hck, Co]

private theorem zc_readΨ {𝒞 ℰ : Type*} [Category* 𝒞] [Category* ℰ] (Hh : 𝒞 ⥤ ℰ) {O0 O1 O2 RelativeModel O6 O9 : 𝒞}
    {V1 V2 V3 E1 E2 E3 : ℰ}
    {L : O0 ⟶ O1} {I : O0 ⟶ O2} {L0 : O2 ⟶ O1} {R1 : O1 ⟶ RelativeModel} {b1 : O2 ⟶ O6} {a1 : O0 ⟶ O9}
    {ρq₁ : Hh.obj RelativeModel ⟶ V1} {ρq₂ : V1 ⟶ E1} {ρt₁ : Hh.obj O6 ⟶ V2} {ρt₂ : V2 ⟶ E2}
    {ρp₁ : Hh.obj O9 ⟶ V3} {ρp₂ : V3 ⟶ E3} {St : E2 ⟶ E1} {Sn : E3 ⟶ E2} {SΨ : E3 ⟶ E1}
    (hx : L = I ≫ L0) (Rt : Hh.map (L0 ≫ R1) ≫ ρq₁ ≫ ρq₂ = Hh.map b1 ≫ ρt₁ ≫ ρt₂ ≫ St)
    (Rn : Hh.map (I ≫ b1) ≫ ρt₁ ≫ ρt₂ = Hh.map a1 ≫ ρp₁ ≫ ρp₂ ≫ Sn) (hS : Sn ≫ St = SΨ) :
    Hh.map (L ≫ R1) ≫ ρq₁ ≫ ρq₂ = Hh.map a1 ≫ ρp₁ ≫ ρp₂ ≫ SΨ := by
  subst hx hS
  simp only [Hh.map_comp, Category.assoc] at Rt Rn ⊢
  rw [Rt, reassoc_of% Rn]

private theorem c13_oFM_app {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] [IsClosedImmersion j]
    [IsFinite p] (Λ : SmallEtaleAbelianSheaf U) :
    (openFiniteModelHigherZeroIso j p).hom.app Λ = (higherDirectImageZeroIso p).hom.app ((shriek j).obj Λ) ≫
      (PF p).map ((ShriekFin.clopenIso j).hom.app Λ) ≫ (PC j p).hom.app Λ := by
  simp [openFiniteModelHigherZeroIso]

set_option backward.isDefEq.respectTransparency.types false in

/-- The Leray composition isomorphism in degrees $(0,0)$ for open and closed sections and proper models -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] [IsClosedImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] [IsClosedImmersion i] (r : M ⟶ Y) [IsFinite r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S] [IsLocallyNoetherian Y]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (hrk : LocallyProjective K (r ≫ k)) (hp₀ : LocallyProjective K ((r ≫ k) ≫ q))
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (ℓ : ℕ) [Fact ℓ.Prime]
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ (0 : ℕ))
    (he : ∀ y : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(Y, ⊤))) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    [∀ x, ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ X ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x)).IsLE
      ((2 * 0 : ℕ) : ℤ)] (ν : ℕ) :
    (lerayNativeLevelsNatIso w j p k q i r hp hq hr h 0 0 ℓ hd he hY hS).hom.app ν ≫
      (RfShriek.higher k q (2 * 0)).map
        (((openFiniteModelHigherZeroIso i r).hom.app ((CurveTr.Dsh ℓ X).obj ν) :
          (higher (openFiniteModel i r) 0).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) :
          (RfShriek.higher i r (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) ≫
      (((higherDirectImageZeroIso q).hom.app ((shriek k).obj ((smallEtalePushforward (i ≫ r)).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
          (smallEtalePushforward q).map ((ShriekFin.clopenIso k).hom.app
            ((smallEtalePushforward (i ≫ r)).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
          (smallEtalePushforwardComp k q).hom.app ((smallEtalePushforward (i ≫ r)).obj ((CurveTr.Dsh ℓ X).obj ν)) :
          (RfShriek.higher k q (2 * 0)).obj ((smallEtalePushforward (i ≫ r)).obj ((CurveTr.Dsh ℓ X).obj ν)) ⟶ _)) =
    (((higherDirectImageZeroIso p).hom.app ((shriek j).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
        (smallEtalePushforward p).map ((ShriekFin.clopenIso j).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
        (smallEtalePushforwardComp j p).hom.app ((CurveTr.Dsh ℓ X).obj ν) :
        (RfShriek.higher j p (2 * (0 + 0))).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _)) ≫
      eqToHom (congrArg (fun f => (smallEtalePushforward f).obj ((CurveTr.Dsh ℓ X).obj ν))
        (h.trans (Category.assoc (i ≫ r) k q))) ≫
      (smallEtalePushforwardComp (i ≫ r) (k ≫ q)).inv.app ((CurveTr.Dsh ℓ X).obj ν) := by
  have h₀ : i ≫ (r ≫ k) ≫ q = ((i ≫ r) ≫ k) ≫ q := by simp only [Category.assoc]
  have : LocallyOfFiniteType (((r ≫ k) ≫ q) ≫ w) := by
    rw [show ((r ≫ k) ≫ q) ≫ w = (r ≫ k) ≫ (q ≫ w) by simp only [Category.assoc]]; infer_instance
  have : LocallyOfFiniteType ((j ≫ p) ≫ w) := by
    rw [show (j ≫ p) ≫ w = j ≫ (p ≫ w) by simp only [Category.assoc]]; infer_instance
  have : LocallyOfFiniteType ((i ≫ (r ≫ k) ≫ q) ≫ w) := by
    rw [show (i ≫ (r ≫ k) ≫ q) ≫ w = i ≫ (((r ≫ k) ≫ q) ≫ w) by simp only [Category.assoc]]; infer_instance
  have h1 : LocallyProjective K (𝟙 M) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K (((r ≫ k) ≫ q) ≫ w) (𝟙 M)
  have Rn := lerayIndependentNatIso_clopenPair_degreeZero_read ℓ w j p i ((r ≫ k) ≫ q) hp hp₀ (h.trans h₀.symm) ν
  have Rt := lerayProjectiveCompositionNatIso_clopen_degreeZero_read ℓ w i r k q hp₀ hq hr h1 hrk h₀ ν
  dsimp only at Rn Rt
  have cj := lerayProjectiveCompositionNatIso_changeTotal w i ((r ≫ k) ≫ q) j p k q i r hp₀ hp hq hr h₀ h
    (constantLevelComplex ℓ X) (constantLevelComplex_isLevel ℓ X)
  have hx := congrArg (fun φ => φ.hom.app ν) cj
  simp only [Iso.trans_hom, NatTrans.comp_app] at hx

  rw [show WeilConjectures.PoincareDuality.TraceFK.instPreservesFiniteLimitsSmallEtaleAbelianSheafShriek i =
      c13rShriekLimits i from rfl] at Rn
  rw [show zniShriekLimits i = c13rShriekLimits i from rfl] at Rn
  rw [show zniShriekLimits j = c13rShriekLimits j from rfl] at Rn
  rw [show WeilConjectures.PoincareDuality.TraceFK.instPreservesFiniteLimitsSmallEtaleAbelianSheafShriek i =
      c13rShriekLimits i from rfl] at Rt
  rw [show ztShriekLimits i = c13rShriekLimits i from rfl] at Rt
  rw [show ztShriekLimits k =
      WeilConjectures.PoincareDuality.TraceFK.instPreservesFiniteLimitsSmallEtaleAbelianSheafShriek k from rfl] at Rt
  have hΨ := zc_readΨ (DerivedCategory.Plus.homologyFunctor _ ((0 : ℕ) : ℤ)) hx Rt Rn rfl
  rw [show lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h (constantLevelComplex ℓ X)
      (constantLevelComplex_isLevel ℓ X) = lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h
      (CurveTr.Dsh ℓ X ⋙ Sp _ 0) (constantLevelComplex_isLevel ℓ X) from rfl] at hΨ
  have CR := lerayShriekCorner_proper_zero_app w j p k q i r hp hq hr h ℓ hd hS (CurveTr.Dsh ℓ X)
    (constantLevelComplex_isLevel ℓ X) (fun x a => constantLevelShriek_isPrimary ℓ i r x a) ν
    (((PF p).map ((ShriekFin.clopenIso j).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (PC j p).hom.app ((CurveTr.Dsh ℓ X).obj ν) ≫
      eqToHom (congrArg (fun f => (PF f).obj ((CurveTr.Dsh ℓ X).obj ν)) (h.trans h₀.symm)) ≫
      (PC i ((r ≫ k) ≫ q)).inv.app ((CurveTr.Dsh ℓ X).obj ν) ≫
      (PF ((r ≫ k) ≫ q)).map ((ShriekFin.clopenIso i).inv.app ((CurveTr.Dsh ℓ X).obj ν))) ≫
    ((PC (r ≫ k) q).inv.app ((shriek i).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (PF q).map ((PC r k).inv.app ((shriek i).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
      (PF q).map ((ShriekFin.clopenIso k).inv.app ((PF r).obj ((shriek i).obj ((CurveTr.Dsh ℓ X).obj ν)))))) hΨ
  rw [lerayNativeLevelsNatIso_eq_shriekCorner w j p k q i r hp hq hr h 0 0 ℓ hd he hY hS]
  rw [c13_oFM_app i r]
  simp only [Category.assoc]
  have hck : (PF q).map ((ShriekFin.clopenIso k).inv.app ((PF r).obj ((shriek i).obj ((CurveTr.Dsh ℓ X).obj ν)))) ≫
      (PF q).map ((ShriekFin.clopenIso k).hom.app ((PF r).obj ((shriek i).obj ((CurveTr.Dsh ℓ X).obj ν)))) =
      𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  refine c13_chase (Functor.map_comp _ _ _) CR ((higherDirectImageZeroIso q).hom.naturality _) ?_
    ((PC k q).hom.naturality _) rfl hck
    (c13_Co i r k q (h.trans h₀.symm) (h.trans (Category.assoc (i ≫ r) k q)) ((CurveTr.Dsh ℓ X).obj ν))
  rw [← Functor.map_comp]
  erw [(ShriekFin.clopenIso k).hom.naturality]
  rw [Functor.map_comp]
  rfl

end WeilConjectures.Etale
end

end
