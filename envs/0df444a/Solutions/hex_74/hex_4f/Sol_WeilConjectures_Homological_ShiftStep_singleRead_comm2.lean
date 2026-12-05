-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.singleRead_comm2
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T04:28:40.229195+00:00
-- url     : https://prove2.me/submissions/bfe66565-396a-488b-8d6a-0c238ae3b752

import Mathlib
import Theorems.hex_36.hex_ac.Thm_WeilConjectures_Homological_ShiftStep_singleRead_succ_heq
import Theorems.hex_0b.hex_74.Thm_WeilConjectures_Homological_ShiftStep_singleRead_zero_heq
import Theorems.hex_a4.hex_51.Thm_WeilConjectures_Homological_ShiftStep_singleStep_hom_app
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.singleRead_comm2`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory


local notation "𝐒" => DerivedCategory.Plus.singleFunctor
local notation "𝐇" => DerivedCategory.Plus.homologyFunctor

namespace WeilConjectures.Homological

namespace ShiftStep

variable {A A' B : Type*} [Category* A] [Category* A'] [Category* B] [Abelian A] [Abelian A'] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B]

set_option maxHeartbeats 400000 in
private theorem step₂ {Φ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}
    {Ψ : DerivedCategory.Plus A' ⥤ DerivedCategory.Plus B} (σΦ : ShiftStep Φ) (σΨ : ShiftStep Ψ) [IsIso σΦ]
    [IsIso σΨ] (N : A) (W : A')
    (f : ∀ n : ℕ, Φ.obj ((𝐒 A n).obj N) ⟶ Ψ.obj ((𝐒 A' n).obj W)) (n : ℕ) (k : ℤ)
    (h : Φ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 (n : ℤ) ((n : ℤ) + 1)
          (by omega)).hom.app N) ≫ f n ≫
        Ψ.map (((DerivedCategory.Plus.singleFunctors A').shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).inv.app W) ≫
        σΨ.app ((𝐒 A' ((n : ℤ) + 1)).obj W) =
      σΦ.app ((𝐒 A ((n : ℤ) + 1)).obj N) ≫ (f (n + 1))⟦(1 : ℤ)⟧') :
    (𝐇 B k).map (f n) ≫ (σΨ.singleStep n k).hom.app W =
      (σΦ.singleStep n k).hom.app N ≫ (𝐇 B (k + 1)).map (f (n + 1)) := by
  have e1 : Φ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).inv.app N) ≫
      Φ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).hom.app N) =
      𝟙 _ := by
    rw [← Φ.map_comp, Iso.inv_hom_id_app, Φ.map_id]
  have h2 := Φ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).inv.app N)
    ≫= h
  rw [reassoc_of% e1] at h2
  have h3 := congrArg (𝐇 B k).map h2
  simp only [Functor.map_comp] at h3
  have hn : (𝐇 B k).map ((f (n + 1))⟦(1 : ℤ)⟧') ≫
      ((𝐇 B 0).shiftIso 1 k (k + 1) (by omega)).hom.app (Ψ.obj ((𝐒 A' ((n : ℤ) + 1)).obj W)) =
      ((𝐇 B 0).shiftIso 1 k (k + 1) (by omega)).hom.app (Φ.obj ((𝐒 A ((n : ℤ) + 1)).obj N)) ≫
        (𝐇 B (k + 1)).map (f (n + 1)) :=
    ((𝐇 B 0).shiftIso 1 k (k + 1) (by omega)).hom.naturality _
  rw [singleStep_hom_app, singleStep_hom_app]
  simp only [Category.assoc]
  rw [reassoc_of% h3, hn]

private theorem tr2 {Φ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}
    {Ψ : DerivedCategory.Plus A' ⥤ DerivedCategory.Plus B} (N : A) (W : A') {j q k k' : ℤ} (hk : k = k')
    (fj : Φ.obj ((𝐒 A j).obj N) ⟶ Ψ.obj ((𝐒 A' j).obj W))
    (f0 : Φ.obj ((𝐒 A 0).obj N) ⟶ Ψ.obj ((𝐒 A' 0).obj W))
    (e : 𝐒 A' j ⋙ Ψ ⋙ 𝐇 B k ≅ 𝐒 A' 0 ⋙ Ψ ⋙ 𝐇 B q) (e₁ : 𝐒 A' j ⋙ Ψ ⋙ 𝐇 B k' ≅ 𝐒 A' 0 ⋙ Ψ ⋙ 𝐇 B q)
    (he : HEq e e₁)
    (g : 𝐒 A j ⋙ Φ ⋙ 𝐇 B k ≅ 𝐒 A 0 ⋙ Φ ⋙ 𝐇 B q) (g₁ : 𝐒 A j ⋙ Φ ⋙ 𝐇 B k' ≅ 𝐒 A 0 ⋙ Φ ⋙ 𝐇 B q)
    (hg : HEq g g₁)
    (h : (𝐇 B k).map fj ≫ e.hom.app W = g.hom.app N ≫ (𝐇 B q).map f0) :
    (𝐇 B k').map fj ≫ e₁.hom.app W = g₁.hom.app N ≫ (𝐇 B q).map f0 := by
  subst hk
  cases eq_of_heq he
  cases eq_of_heq hg
  exact h

/-- Naturality of the shifted reading along compatible transformations -/
theorem _root_.solution {Φ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}
    {Ψ : DerivedCategory.Plus A' ⥤ DerivedCategory.Plus B} (σΦ : ShiftStep Φ) (σΨ : ShiftStep Ψ) [IsIso σΦ]
    [IsIso σΨ] (N : A) (W : A')
    (f : ∀ n : ℕ, Φ.obj ((DerivedCategory.Plus.singleFunctor A n).obj N) ⟶
      Ψ.obj ((DerivedCategory.Plus.singleFunctor A' n).obj W))
    (h : ∀ n : ℕ, Φ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 (n : ℤ) ((n : ℤ) + 1)
          (by omega)).hom.app N) ≫ f n ≫
        Ψ.map (((DerivedCategory.Plus.singleFunctors A').shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).inv.app W) ≫
        σΨ.app ((DerivedCategory.Plus.singleFunctor A' ((n : ℤ) + 1)).obj W) =
      σΦ.app ((DerivedCategory.Plus.singleFunctor A ((n : ℤ) + 1)).obj N) ≫ (f (n + 1))⟦(1 : ℤ)⟧')
    (n m : ℕ) :
    (DerivedCategory.Plus.homologyFunctor B ((n : ℤ) + (m : ℤ))).map (f n) ≫ (σΨ.singleRead n m).hom.app W =
      (σΦ.singleRead n m).hom.app N ≫ (DerivedCategory.Plus.homologyFunctor B (m : ℤ)).map (f 0) := by
  induction n with
  | zero =>
    refine tr2 N W (j := 0) (k := (m : ℤ)) (by simp) (f 0) (f 0) (Iso.refl _) _
      (singleRead_zero_heq σΨ m).symm (Iso.refl _) _ (singleRead_zero_heq σΦ m).symm ?_
    simp
  | succ n ih =>
    have key : (𝐇 B ((n : ℤ) + (m : ℤ) + 1)).map (f (n + 1)) ≫
          (σΨ.singleStep (n : ℤ) ((n : ℤ) + (m : ℤ))).inv.app W =
        (σΦ.singleStep (n : ℤ) ((n : ℤ) + (m : ℤ))).inv.app N ≫ (𝐇 B ((n : ℤ) + (m : ℤ))).map (f n) := by
      rw [← cancel_epi ((σΦ.singleStep (n : ℤ) ((n : ℤ) + (m : ℤ))).hom.app N),
        ← reassoc_of% (step₂ σΦ σΨ N W f n ((n : ℤ) + (m : ℤ)) (h n)),
        Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc]
      erw [Category.comp_id]
    refine tr2 N W (j := (n : ℤ) + 1) (k := (n : ℤ) + (m : ℤ) + 1) (by push_cast; ring) (f (n + 1)) (f 0)
      _ _ (singleRead_succ_heq σΨ n m).symm _ _ (singleRead_succ_heq σΦ n m).symm ?_
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
    rw [reassoc_of% key, ih]

end ShiftStep

end WeilConjectures.Homological
end

end
