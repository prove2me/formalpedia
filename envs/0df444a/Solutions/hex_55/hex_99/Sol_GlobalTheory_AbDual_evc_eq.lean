-- Prove2me | solution 1 for GlobalTheory.AbDual.evc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:57:03.363466+00:00
-- url     : https://prove2.me/submissions/d62c8fdb-02b1-4bbf-bf86-ff1688b301f8

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Theorems.hex_91.hex_64.Thm_GlobalTheory_AbDual_lift_comp_eq
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDual
variable {S S' : Scheme.{0}} {b : S' ⟶ S}
variable {A B : Over S} [GrpObj A] [GrpObj B] {A' B' : Over S'} [GrpObj A'] [GrpObj B']
  {f : A'.left ⟶ A.left} {g : B'.left ⟶ B.left} {h : (A' ⊗ B').left ⟶ (A ⊗ B).left}
namespace GlobalTheory.AbDual
theorem _root_.solution (h₁ : h ≫ (fst A B).left = (fst A' B').left ≫ f)
    (h₂ : h ≫ (snd A B).left = (snd A' B').left ≫ g) {P : LB (A ⊗ B).left} {P' : LB (A' ⊗ B').left}
    (hP : P.IsLB) (hP' : P'.IsLB) (e : LBIso (P.pull h) P') {X : Scheme.{0}} {s : X ⟶ S'} {s₀ : X ⟶ S}
    (a : Over.mk s ⟶ A') (t : Over.mk s ⟶ B') (a₀ : Over.mk s₀ ⟶ A) (t₀ : Over.mk s₀ ⟶ B)
    (ha : a.left ≫ f = a₀.left) (ht : t.left ≫ g = t₀.left) : evc hP' a t = evc hP a₀ t₀ := by
  rw [evc, evc, ← (cls_eq_iff (pull_isLB hP h) hP').2 e, cls_pull hP, ← pull_comp,
    lift_comp_eq h₁ h₂ a t a₀ t₀ ha ht]
end GlobalTheory.AbDual
