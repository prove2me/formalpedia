-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.q2_muRestriction_square
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:29:58.207765+00:00
-- url     : https://prove2.me/submissions/22b72311-6810-4028-9baf-a53e569e6bd5

import Mathlib
import Theorems.hex_68.hex_08.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_muRestriction_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.q2_muRestriction_square`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

variable {Z X Y Z₂ : Scheme.{0}} (i : Z ⟶ X) (σ : Y ⟶ X) (i₂ : Z₂ ⟶ Y) (τ : Z₂ ⟶ Z)
  (hsq : i₂ ≫ σ = τ ≫ i)

lemma sqPullIso_hom : (sqPullIso i σ i₂ τ hsq).hom = (smallEtalePullbackComp τ i).inv ≫
    (pullbackCongr hsq.symm).hom ≫ (smallEtalePullbackComp i₂ σ).hom := rfl

lemma sqPullIso_hom_app_aux (F : SmallEtaleAbelianSheaf X) : (sqPullIso i σ i₂ τ hsq).hom.app F =
    (smallEtalePullbackComp τ i).inv.app F ≫
      ((pullbackCongr hsq.symm).hom ≫ (smallEtalePullbackComp i₂ σ).hom).app F := by
  rw [sqPullIso_hom]; rfl

lemma sqPullIso_hom_app (F : SmallEtaleAbelianSheaf X) : (sqPullIso i σ i₂ τ hsq).hom.app F =
    (smallEtalePullbackComp τ i).inv.app F ≫ (pullbackCongr hsq.symm).hom.app F ≫
      (smallEtalePullbackComp i₂ σ).hom.app F := by
  rw [sqPullIso_hom_app_aux, NatTrans.comp_app]

variable [IsClosedImmersion i] [IsClosedImmersion i₂]

end WeilConjectures.TraceFormula.Additivity
end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso pullbackCongr sqPullIso_hom_app)

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem muRestriction_congr {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (n : ℕ) :
    (pullbackCongr h).hom.app (mu Y n) ≫ muRestriction g n =
      muRestriction f n := by
  subst g
  simp [pullbackCongr]

private theorem compare_paths
    {C : Type*} [Category C] {X Y R S T : C}
    (a : R ⟶ X) (b : Y ⟶ S) (bi : S ⟶ Y) (e : X ⟶ Y)
    (d : X ⟶ T) (d' : Y ⟶ T) (r : R ⟶ T) (r' : S ⟶ T)
    (u : R ⟶ S) (hu : u = a ≫ e ≫ b)
    (hb : b ≫ bi = 𝟙 Y)
    (h : a ≫ d = r) (h' : bi ≫ d' = r')
    (he : e ≫ d' = d) : u ≫ r' = r := by
  rw [hu, ← h', Category.assoc, Category.assoc, reassoc_of% hb, he, h]

set_option backward.isDefEq.respectTransparency false in

/-- Restriction of $\mu_n$ along the two paths of a commutative square -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k]
    {U P U' P' : Scheme.{0}} (j : U ⟶ P) (i : P' ⟶ P) (u : U' ⟶ U) (j' : U' ⟶ P')
    (h : j' ≫ i = u ≫ j) (p : P ⟶ Spec (.of k))
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    (sqPullIso j i j' u h).hom.app (mu P n) ≫
      (smallEtalePullback j').map (muRestriction i n) ≫ muRestriction j' n =
      (smallEtalePullback u).map (muRestriction j n) ≫ muRestriction u n :=
  compare_paths ((smallEtalePullbackComp u j).inv.app (mu P n))
    ((smallEtalePullbackComp j' i).hom.app (mu P n))
    ((smallEtalePullbackComp j' i).inv.app (mu P n))
    ((pullbackCongr h.symm).hom.app (mu P n))
    (muRestriction (u ≫ j) n) (muRestriction (j' ≫ i) n)
    ((smallEtalePullback u).map (muRestriction j n) ≫ muRestriction u n)
    ((smallEtalePullback j').map (muRestriction i n) ≫ muRestriction j' n)
    ((sqPullIso j i j' u h).hom.app (mu P n))
    (sqPullIso_hom_app j i j' u h (mu P n))
    (Iso.hom_inv_id_app (smallEtalePullbackComp j' i) (mu P n))
    (q2_muRestriction_comp j u p n hn) (q2_muRestriction_comp i j' p n hn)
    (muRestriction_congr h.symm n)

end WeilConjectures.CurveTrace.Nonreduced
end

end
