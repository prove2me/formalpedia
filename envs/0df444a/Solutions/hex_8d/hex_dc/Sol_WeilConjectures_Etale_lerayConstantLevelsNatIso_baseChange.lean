-- Prove2me | solution 1 for WeilConjectures.Etale.lerayConstantLevelsNatIso_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:10:06.082711+00:00
-- url     : https://prove2.me/submissions/3b3c2b81-2664-46e9-9692-d64e4ad365ed

import Mathlib
import Definitions.hex_b1.hex_d6.Def_WeilConjectures_Etale_LerayConstantLevelsNatIsoBaseChangeDefs
import Definitions.hex_6c.hex_05.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelsNatHeavy
import Theorems.hex_e0.hex_b8.Thm_WeilConjectures_Etale_lerayProjectiveEdgeNatIso_baseChange
import Theorems.hex_6d.hex_e7.Thm_WeilConjectures_Etale_lerayProjectiveEdgeNatIso_crossNat
import Theorems.hex_b3.hex_c3.Thm_WeilConjectures_Homological_plusSquareIso_single

attribute [local instance] WeilConjectures.Etale.bc5e10ShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayConstantLevelsNatIso_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb)


namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.o3bc5gDefShriekLimits

variable {X P S X' P' S' : Scheme.{0}} {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S}
  {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} {vX : X' ⟶ X} {vP : P' ⟶ P} {v : S' ⟶ S}

set_option backward.isDefEq.respectTransparency.types false in
theorem lerayShriekBaseChange_app (hj : IsPullback vX j' j vP) (wP : vP ≫ p = p' ≫ v)
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (lerayShriekBaseChange hj wP).app K =
      (derivedBaseChange wP).app ((pullPlus (shriek j)).obj K) ≫
        (derivedPush p').map ((shriekBaseChangePlus hj).hom.app K) := by
  simp [lerayShriekBaseChange]
  erw [Category.comp_id]
  rfl

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso lerayShriekAb LerayLevelDiagram lerayProjectiveEdgeNatIso lerayConstantLevelsNatIso derivedShriekHigher constantLevelComplex constantLevelComplex_isLevel constantLevelShriek_isPrimary constantLevelShriek_isLE)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
open WeilConjectures.PoincareDuality (CurveTr.Dsh CurveTr.Lseq)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

private lemma nsmul_id_of_iso {C : Type*} [Category* C] [Preadditive C]
    {A B : C} (e : A ≅ B) (n : ℕ) (h : n • 𝟙 B = 0) : n • 𝟙 A = 0 := by
  have h' : e.hom ≫ (n • 𝟙 B) ≫ e.inv = n • 𝟙 A := by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Iso.hom_inv_id]
  rw [← h', h, Limits.zero_comp, Limits.comp_zero]

private theorem qcore_abstract {𝒜' ℬ' 𝒟Y' 𝒟Q' 𝒟Q : Type*} [Category* 𝒜'] [Category* ℬ'] [Category* 𝒟Y']
    [Category* 𝒟Q'] [Category* 𝒟Q] (S0Y : 𝒜' ⥤ 𝒟Y') (Kf : 𝒟Y' ⥤ 𝒟Q') (shk : 𝒜' ⥤ ℬ') (S0Q : ℬ' ⥤ 𝒟Q')
    (VQ : 𝒟Q ⥤ 𝒟Q') (b' : S0Y ⋙ Kf ≅ shk ⋙ S0Q) {u u' : 𝒟Q} (βZ : u ≅ u') {y : 𝒟Y'} (P : Kf.obj y ≅ VQ.obj u)
    {z w z' : 𝒜'} (εYZ : y ⟶ S0Y.obj z) {t : ℬ'} (εQ : VQ.obj u' ⟶ S0Q.obj t) (s : t ≅ shk.obj z)
    (ρ₁ : z ⟶ w) (ρ₂ : w ⟶ z')
    (E2 : P.hom ≫ VQ.map βZ.hom ≫ εQ = Kf.map εYZ ≫ b'.hom.app z ≫ S0Q.map s.inv) :
    VQ.map βZ.inv ≫ P.inv ≫ Kf.map εYZ ≫ Kf.map (S0Y.map (ρ₁ ≫ ρ₂)) =
      εQ ≫ S0Q.map (s.hom ≫ shk.map ρ₁) ≫ S0Q.map (shk.map ρ₂) ≫ b'.inv.app z' := by
  have hE : Kf.map εYZ = P.hom ≫ VQ.map βZ.hom ≫ εQ ≫ S0Q.map s.hom ≫ b'.inv.app z := by
    rw [reassoc_of% E2, ← S0Q.map_comp_assoc, s.inv_hom_id, S0Q.map_id, Category.id_comp]
    erw [Iso.hom_inv_id_app, Category.comp_id]
  have nb := b'.inv.naturality (ρ₁ ≫ ρ₂)
  simp only [Functor.comp_map] at nb
  rw [hE]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← VQ.map_comp_assoc, Iso.inv_hom_id, VQ.map_id,
    Category.id_comp]
  rw [← nb, ← S0Q.map_comp_assoc, ← S0Q.map_comp_assoc, shk.map_comp, Category.assoc]

private theorem tail_abstract {𝒮' 𝒟S' 𝒟Q' : Type*} [Category* 𝒮'] [Category* 𝒟S'] [Category* 𝒟Q']
    (H' : 𝒟S' ⥤ 𝒮') (Pq' : 𝒟Q' ⥤ 𝒟S') {a0 a1 : 𝒮'} {m0 m1 : 𝒟S'} {q0 q1 q2 q3 q4 q5 q6 : 𝒟Q'}
    (v0 : a0 ⟶ a1) (i1 : a1 ⟶ H'.obj m1) (i0 : a0 ⟶ H'.obj m0) (g : m0 ⟶ m1)
    (lsbc : m1 ⟶ Pq'.obj q2) (dK : m1 ⟶ Pq'.obj q1) (dX : m0 ⟶ Pq'.obj q0)
    (gq : q0 ⟶ q1) (σ : q1 ⟶ q2) (e1 : q2 ⟶ q3) (e2 : q3 ⟶ q4)
    (r1 : q0 ⟶ q5) (r2 : q5 ⟶ q6) (r3 : q6 ⟶ q4)
    (hn1 : v0 ≫ i1 = i0 ≫ H'.map g) (hlsbc : lsbc = dK ≫ Pq'.map σ)
    (hn2 : g ≫ dK = dX ≫ Pq'.map gq) (hq : gq ≫ σ ≫ e1 ≫ e2 = r1 ≫ r2 ≫ r3) :
    v0 ≫ i1 ≫ H'.map (lsbc ≫ Pq'.map e1) ≫ H'.map (Pq'.map e2) =
      (i0 ≫ H'.map (dX ≫ Pq'.map r1)) ≫ H'.map (Pq'.map r2) ≫ H'.map (Pq'.map r3) := by
  subst hlsbc
  have hq' : H'.map (g ≫ dK ≫ Pq'.map (σ ≫ e1 ≫ e2)) = H'.map (dX ≫ Pq'.map (r1 ≫ r2 ≫ r3)) := by
    rw [reassoc_of% hn2, ← Pq'.map_comp, hq]
  simp only [Functor.map_comp, Category.assoc] at hq' ⊢
  rw [reassoc_of% hn1, hq']

set_option backward.isDefEq.respectTransparency.types false in

private theorem tail_baseChange {Y S Q Y' S' Q' : Scheme.{0}} {k : Y ⟶ Q} [IsOpenImmersion k] {q : Q ⟶ S}
    {k' : Y' ⟶ Q'} [IsOpenImmersion k'] {q' : Q' ⟶ S'} {vY : Y' ⟶ Y} {vQ : Q' ⟶ Q} {vS : S' ⟶ S}
    (hk : IsPullback vY k' k vQ) (wQ : vQ ≫ q = q' ≫ vS) (n : ℤ) (Z : SmallEtaleAbelianSheaf Y)
    {W₁ Z' : SmallEtaleAbelianSheaf Y'} (ρ : (smallEtalePullback vY).obj Z ⟶ Z')
    (ρ₁ : (smallEtalePullback vY).obj Z ⟶ W₁) (ρ₂ : W₁ ⟶ Z') (hρ : ρ = ρ₁ ≫ ρ₂) :
    (smallEtalePullback vS).map ((DerivedCategory.Plus.homologyFunctor _ n).map
        ((derivedPush q).map ((exactPlusSingleNatIso (shriek k) 0).inv.app Z))) ≫
      (exactPlusHomologyNatIso (smallEtalePullback vS) n).inv.app
        ((lerayShriekAb k q).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj Z)) ≫
      (DerivedCategory.Plus.homologyFunctor _ n).map
        ((lerayShriekBaseChange hk wQ).app ((DerivedCategory.Plus.singleFunctor _ 0).obj Z) ≫
          (lerayShriekAb k' q').map ((exactPlusSingleNatIso (smallEtalePullback vY) 0).hom.app Z)) ≫
      (DerivedCategory.Plus.homologyFunctor _ n).map
        ((lerayShriekAb k' q').map ((DerivedCategory.Plus.singleFunctor _ 0).map ρ)) =
    ((exactPlusHomologyNatIso (smallEtalePullback vS) n).inv.app
        ((derivedPush q).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ((shriek k).obj Z))) ≫
      (DerivedCategory.Plus.homologyFunctor _ n).map
        ((derivedBaseChange wQ).app ((DerivedCategory.Plus.singleFunctor _ 0).obj ((shriek k).obj Z)) ≫
          (derivedPush q').map ((exactPlusSingleNatIso (smallEtalePullback vQ) 0).hom.app ((shriek k).obj Z) ≫
            (DerivedCategory.Plus.singleFunctor _ 0).map
              ((shriekCartesianIso k vQ vY k' hk).hom.app Z ≫ (shriek k').map ρ₁)))) ≫
      (DerivedCategory.Plus.homologyFunctor _ n).map
        ((derivedPush q').map ((DerivedCategory.Plus.singleFunctor _ 0).map ((shriek k').map ρ₂))) ≫
      (DerivedCategory.Plus.homologyFunctor _ n).map
        ((derivedPush q').map ((exactPlusSingleNatIso (shriek k') 0).inv.app Z')) := by
  subst hρ
  have e2 := plusSquareIso_single (shriekCartesianIso k vQ vY k' hk).symm 0 Z
  have hq := qcore_abstract (DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf Y') 0)
    (pullPlus (shriek k')) (shriek k') (DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf Q') 0)
    (pullPlus (smallEtalePullback vQ)) (exactPlusSingleNatIso (shriek k') 0)
    ((exactPlusSingleNatIso (shriek k) 0).app Z)
    ((plusSquareIso (shriekCartesianIso k vQ vY k' hk).symm).app
      ((DerivedCategory.Plus.singleFunctor _ 0).obj Z))
    ((exactPlusSingleNatIso (smallEtalePullback vY) 0).hom.app Z)
    ((exactPlusSingleNatIso (smallEtalePullback vQ) 0).hom.app ((shriek k).obj Z))
    ((shriekCartesianIso k vQ vY k' hk).app Z) ρ₁ ρ₂ e2
  have hσ : (shriekBaseChangePlus hk).hom =
      (plusSquareIso (shriekCartesianIso k vQ vY k' hk).symm).inv := rfl
  have hn1 := (exactPlusHomologyNatIso (smallEtalePullback vS) n).inv.naturality
    ((derivedPush q).map ((exactPlusSingleNatIso (shriek k) 0).inv.app Z))
  have hn2 := (derivedBaseChange wQ).naturality ((exactPlusSingleNatIso (shriek k) 0).inv.app Z)
  simp only [Functor.comp_map] at hn1 hn2

  have hL1 : (lerayShriekAb k' q').map ((exactPlusSingleNatIso (smallEtalePullback vY) 0).hom.app Z) =
      (derivedPush q').map ((pullPlus (shriek k')).map
        ((exactPlusSingleNatIso (smallEtalePullback vY) 0).hom.app Z)) := rfl
  have hL2 : (lerayShriekAb k' q').map ((DerivedCategory.Plus.singleFunctor _ 0).map (ρ₁ ≫ ρ₂)) =
      (derivedPush q').map ((pullPlus (shriek k')).map
        ((DerivedCategory.Plus.singleFunctor _ 0).map (ρ₁ ≫ ρ₂))) := rfl
  rw [hL1, hL2]
  have hq' : (pullPlus (smallEtalePullback vQ)).map ((exactPlusSingleNatIso (shriek k) 0).inv.app Z) ≫
      (shriekBaseChangePlus hk).hom.app ((DerivedCategory.Plus.singleFunctor _ 0).obj Z) ≫
      (pullPlus (shriek k')).map ((exactPlusSingleNatIso (smallEtalePullback vY) 0).hom.app Z) ≫
      (pullPlus (shriek k')).map ((DerivedCategory.Plus.singleFunctor _ 0).map (ρ₁ ≫ ρ₂)) =
      ((exactPlusSingleNatIso (smallEtalePullback vQ) 0).hom.app ((shriek k).obj Z) ≫
        (DerivedCategory.Plus.singleFunctor _ 0).map
          ((shriekCartesianIso k vQ vY k' hk).hom.app Z ≫ (shriek k').map ρ₁)) ≫
      (DerivedCategory.Plus.singleFunctor _ 0).map ((shriek k').map ρ₂) ≫
      (exactPlusSingleNatIso (shriek k') 0).inv.app Z' := by
    rw [hσ, Category.assoc]
    exact hq
  exact tail_abstract (DerivedCategory.Plus.homologyFunctor _ n) (derivedPush q') _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hn1 (lerayShriekBaseChange_app hk wQ _) hn2 hq'

private theorem combine_abstract {𝒞 𝒞' : Type*} [Category* 𝒞] [Category* 𝒞'] (V : 𝒞 ⥤ 𝒞')
    {x y z : 𝒞} {w₁ w₂ w₃ u₁ u₂ u₃ u₄ u₅ u₆ : 𝒞'}
    (a : x ⟶ y) (t0 : y ⟶ z) (c : x ⟶ z) (hc : c = a ≫ t0)
    (tail9 : V.obj y ⟶ w₁) (Tφ : w₁ ⟶ w₂) (t0' : w₂ ⟶ w₃)
    (k₁ : V.obj z ⟶ u₁) (k₂ : u₁ ⟶ u₂) (m : u₂ ⟶ w₃)
    (p₁ : V.obj x ⟶ u₃) (p₂ : u₃ ⟶ u₄) (aX : u₄ ⟶ w₁) (Hφ : u₄ ⟶ u₅) (a' : u₅ ⟶ w₂)
    (j₁ : V.obj x ⟶ u₃) (j₂ : u₃ ⟶ u₆) (n : u₆ ⟶ u₅) (c' : u₅ ⟶ w₃) (hc' : c' = a' ≫ t0')
    (h9 : V.map a ≫ tail9 = p₁ ≫ p₂ ≫ aX) (hnat : aX ≫ Tφ = Hφ ≫ a')
    (htail : V.map t0 ≫ k₁ ≫ k₂ ≫ m = tail9 ≫ Tφ ≫ t0') (hj : j₁ = p₁) (hrhs : j₂ ≫ n = p₂ ≫ Hφ) :
    V.map c ≫ k₁ ≫ k₂ ≫ m = j₁ ≫ j₂ ≫ n ≫ c' := by
  subst hc hc' hj
  rw [V.map_comp, Category.assoc, htail, reassoc_of% h9, reassoc_of% hnat, reassoc_of% hrhs]

set_option backward.isDefEq.respectTransparency.types false in

private theorem constLevels_decomp {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S] [IsLocallyNoetherian Y]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d e ℓ : ℕ) [Fact ℓ.Prime]
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (he : ∀ y : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ e)
    (hY : IsUnit (ℓ : Γ(Y, ⊤))) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    [∀ x, ((lerayShriekAb i r).obj ((constantLevelComplex ℓ X).obj x)).IsLE ((2 * e : ℕ) : ℤ)] :
    ∃ h₁ : constantLevelComplex ℓ X ⋙ lerayShriekAb j p ⋙
        DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (2 * ((d : ℤ) + (e : ℤ))) ≅
      constantLevelComplex ℓ X ⋙ lerayShriekAb i r ⋙
        DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y) (2 * (e : ℤ)) ⋙ shriek k ⋙
        DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedPush q ⋙
        DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (2 * (d : ℤ)),
      HEq h₁ (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (2 * e) ℓ hd hS (constantLevelComplex ℓ X)
        (constantLevelComplex_isLevel ℓ X) (constantLevelShriek_isPrimary ℓ i r)) ∧
      ∀ ν : ℕ, (lerayConstantLevelsNatIso w j p k q i r hp hq hr h d e ℓ hd he hY hS).hom.app ν =
        h₁.hom.app ν ≫ (derivedPush q ⋙
          DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
          ((exactPlusSingleNatIso (shriek k) 0).inv.app
            ((DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y) (2 * (e : ℤ))).obj
              ((lerayShriekAb i r).obj ((constantLevelComplex ℓ X).obj ν)))) :=
  ⟨_, cast_heq _ _, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency.types false in

/-- The constant-level Leray identification commutes with base change -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M X' Y' S' P' Q' M' : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (w' : S' ⟶ Spec (.of K))
    {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S} [IsProper p]
    {k : Y ⟶ Q} [IsOpenImmersion k] {q : Q ⟶ S} [IsProper q]
    {i : X ⟶ M} [IsOpenImmersion i] {r : M ⟶ Y} [IsProper r]
    {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} [IsProper p']
    {k' : Y' ⟶ Q'} [IsOpenImmersion k'] {q' : Q' ⟶ S'} [IsProper q']
    {i' : X' ⟶ M'} [IsOpenImmersion i'] {r' : M' ⟶ Y'} [IsProper r']
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [LocallyOfFiniteType (p' ≫ w')] [LocallyOfFiniteType (q' ≫ w')]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    [IsLocallyNoetherian S] [IsLocallyNoetherian S'] [IsLocallyNoetherian Y] [IsLocallyNoetherian Y']
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q)
    (hp' : LocallyProjective K p') (hq' : LocallyProjective K q') (hr' : LocallyProjective K r')
    (h' : j' ≫ p' = ((i' ≫ r') ≫ k') ≫ q')
    {vX : X' ⟶ X} {vP : P' ⟶ P} {vQ : Q' ⟶ Q} {vY : Y' ⟶ Y} {vM : M' ⟶ M} {vS : S' ⟶ S}
    (hj : IsPullback vX j' j vP) (hk : IsPullback vY k' k vQ) (hi : IsPullback vX i' i vM)
    (wP : vP ≫ p = p' ≫ vS) (wQ : vQ ≫ q = q' ≫ vS) (wR : vM ≫ r = r' ≫ vY)
    (d e ℓ : ℕ) [Fact ℓ.Prime]
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (hd' : ∀ s : S', topologicalKrullDim ↥((k' ≫ q').base ⁻¹' {s}) ≤ d)
    (he : ∀ y : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ e)
    (he' : ∀ y : Y', topologicalKrullDim ↥((i' ≫ r').base ⁻¹' {y}) ≤ e)
    (hY : IsUnit (ℓ : Γ(Y, ⊤))) (hY' : IsUnit (ℓ : Γ(Y', ⊤)))
    (hS : IsUnit (ℓ : Γ(S, ⊤))) (hS' : IsUnit (ℓ : Γ(S', ⊤)))
    (cl : CurveTr.Dsh ℓ X ⋙ derivedShriekHigher j p (2 * ((d : ℤ) + (e : ℤ))) ≅
      CurveTr.Dsh ℓ X ⋙ derivedShriekHigher i r (2 * (e : ℤ)) ⋙ derivedShriekHigher k q (2 * (d : ℤ)))
    (hcl : cl = lerayConstantLevelsNatIso w j p k q i r hp hq hr h d e ℓ hd he hY hS)
    (cl' : CurveTr.Dsh ℓ X' ⋙ derivedShriekHigher j' p' (2 * ((d : ℤ) + (e : ℤ))) ≅
      CurveTr.Dsh ℓ X' ⋙ derivedShriekHigher i' r' (2 * (e : ℤ)) ⋙ derivedShriekHigher k' q' (2 * (d : ℤ)))
    (hcl' : cl' = lerayConstantLevelsNatIso w' j' p' k' q' i' r' hp' hq' hr' h' d e ℓ hd' he' hY' hS')
    (ν : ℕ) :
    (smallEtalePullback vS).map (cl.hom.app ν) ≫
        (exactPlusHomologyNatIso (smallEtalePullback vS) (2 * (d : ℤ))).inv.app
          ((lerayShriekAb k q).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((derivedShriekHigher i r (2 * (e : ℤ))).obj ((CurveTr.Dsh ℓ X).obj ν)))) ≫
        (DerivedCategory.Plus.homologyFunctor _ (2 * (d : ℤ))).map
          ((lerayShriekBaseChange hk wQ).app ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((derivedShriekHigher i r (2 * (e : ℤ))).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
            (lerayShriekAb k' q').map ((exactPlusSingleNatIso (smallEtalePullback vY) 0).hom.app
              ((derivedShriekHigher i r (2 * (e : ℤ))).obj ((CurveTr.Dsh ℓ X).obj ν)))) ≫
        (derivedShriekHigher k' q' (2 * (d : ℤ))).map
          (((exactPlusHomologyNatIso (smallEtalePullback vY) (2 * (e : ℤ))).inv.app
              ((lerayShriekAb i r).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
            (DerivedCategory.Plus.homologyFunctor _ (2 * (e : ℤ))).map
              ((lerayShriekBaseChange hi wR).app
                  ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
                (lerayShriekAb i' r').map ((exactPlusSingleNatIso (smallEtalePullback vX) 0).hom.app
                  ((CurveTr.Dsh ℓ X).obj ν)))) ≫
            (derivedShriekHigher i' r' (2 * (e : ℤ))).map
              ((smallEtalePullbackConstantIso vX).hom.app ((CurveTr.Lseq ℓ).obj ν))) =
      (exactPlusHomologyNatIso (smallEtalePullback vS) (2 * ((d : ℤ) + (e : ℤ)))).inv.app
          ((lerayShriekAb j p).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
        (DerivedCategory.Plus.homologyFunctor _ (2 * ((d : ℤ) + (e : ℤ)))).map
          ((lerayShriekBaseChange hj wP).app ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
            (lerayShriekAb j' p').map ((exactPlusSingleNatIso (smallEtalePullback vX) 0).hom.app
              ((CurveTr.Dsh ℓ X).obj ν))) ≫
        (derivedShriekHigher j' p' (2 * ((d : ℤ) + (e : ℤ)))).map
          ((smallEtalePullbackConstantIso vX).hom.app ((CurveTr.Lseq ℓ).obj ν)) ≫
        cl'.hom.app ν := by
  subst hcl hcl'

  have he₀ : (((2 * e : ℕ) : ℤ)) = 2 * (e : ℤ) := by push_cast; rfl
  have hsum : (((2 * e : ℕ) : ℤ)) + 2 * (d : ℤ) = 2 * ((d : ℤ) + (e : ℤ)) := by rw [he₀]; ring
  have hB : ∀ x, ((lerayShriekAb i r).obj ((constantLevelComplex ℓ X).obj x)).IsLE ((2 * e : ℕ) : ℤ) :=
    fun x => he₀ ▸ constantLevelShriek_isLE i r hr e ℓ he hY x
  have hBc : ∀ x, ((lerayShriekAb i' r').obj ((constantLevelComplex ℓ X').obj x)).IsLE ((2 * e : ℕ) : ℤ) :=
    fun x => he₀ ▸ constantLevelShriek_isLE i' r' hr' e ℓ he' hY' x

  let φ : ∀ x : ℕ, (constantLevelComplex ℓ X ⋙ pullPlus (smallEtalePullback vX)).obj x ≅
      (constantLevelComplex ℓ X').obj x := fun x =>
    (exactPlusSingleNatIso (smallEtalePullback vX) 0).app ((CurveTr.Dsh ℓ X).obj x) ≪≫
      (DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X') 0).mapIso
        ((smallEtalePullbackConstantIso vX).app ((CurveTr.Lseq ℓ).obj x))
  have hB' : ∀ x, ((lerayShriekAb i' r').obj
      ((constantLevelComplex ℓ X ⋙ pullPlus (smallEtalePullback vX)).obj x)).IsLE ((2 * e : ℕ) : ℤ) :=
    fun x => DerivedCategory.Plus.TStructure.t.isLE_of_iso ((lerayShriekAb i' r').mapIso (φ x)).symm _
  have hE' : LerayLevelDiagram (constantLevelComplex ℓ X ⋙ pullPlus (smallEtalePullback vX)) := fun x => by
    obtain ⟨n, hn, L, ⟨a⟩⟩ := constantLevelComplex_isLevel ℓ X' x
    exact ⟨n, hn, L, ⟨φ x ≪≫ a⟩⟩
  have ht' : ∀ (x : ℕ) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ a).obj
      ((lerayShriekAb i' r').obj ((constantLevelComplex ℓ X ⋙ pullPlus (smallEtalePullback vX)).obj x))) = 0 :=
    fun x a => by
      obtain ⟨N, hN⟩ := constantLevelShriek_isPrimary ℓ i' r' x a
      exact ⟨N, nsmul_id_of_iso ((DerivedCategory.Plus.homologyFunctor _ a).mapIso
        ((lerayShriekAb i' r').mapIso (φ x))) _ hN⟩

  let a := lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (2 * e) ℓ hd hS (constantLevelComplex ℓ X)
    (constantLevelComplex_isLevel ℓ X) (constantLevelShriek_isPrimary ℓ i r)
  let a' := lerayProjectiveEdgeNatIso w' j' p' k' q' i' r' hp' hq' hr' h' d (2 * e) ℓ hd' hS'
    (constantLevelComplex ℓ X') (constantLevelComplex_isLevel ℓ X') (constantLevelShriek_isPrimary ℓ i' r')

  obtain ⟨h₁, hh₁, hc₁⟩ := constLevels_decomp w j p k q i r hp hq hr h d e ℓ hd he hY hS
  obtain ⟨h₁', hh₁', hc₁'⟩ := constLevels_decomp w' j' p' k' q' i' r' hp' hq' hr' h' d e ℓ hd' he' hY' hS'
  rw [hc₁ ν, hc₁' ν]

  have key : ∀ (N M : ℤ), (((2 * e : ℕ) : ℤ)) + 2 * (d : ℤ) = N → (((2 * e : ℕ) : ℤ)) = M →
      ∀ (g₁ : constantLevelComplex ℓ X ⋙ lerayShriekAb j p ⋙
          DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) N ≅
        constantLevelComplex ℓ X ⋙ lerayShriekAb i r ⋙
          DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y) M ⋙ shriek k ⋙
          DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedPush q ⋙
          DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))), HEq g₁ a →
      ∀ (g₁' : constantLevelComplex ℓ X' ⋙ lerayShriekAb j' p' ⋙
          DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S') N ≅
        constantLevelComplex ℓ X' ⋙ lerayShriekAb i' r' ⋙
          DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y') M ⋙ shriek k' ⋙
          DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedPush q' ⋙
          DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S') (2 * (d : ℤ))), HEq g₁' a' →
      (smallEtalePullback vS).map (g₁.hom.app ν ≫ (derivedPush q ⋙
          DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
          ((exactPlusSingleNatIso (shriek k) 0).inv.app
            ((DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y) M).obj
              ((lerayShriekAb i r).obj ((constantLevelComplex ℓ X).obj ν))))) ≫
        (exactPlusHomologyNatIso (smallEtalePullback vS) (2 * (d : ℤ))).inv.app
          ((lerayShriekAb k q).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((derivedShriekHigher i r M).obj ((CurveTr.Dsh ℓ X).obj ν)))) ≫
        (DerivedCategory.Plus.homologyFunctor _ (2 * (d : ℤ))).map
          ((lerayShriekBaseChange hk wQ).app ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((derivedShriekHigher i r M).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
            (lerayShriekAb k' q').map ((exactPlusSingleNatIso (smallEtalePullback vY) 0).hom.app
              ((derivedShriekHigher i r M).obj ((CurveTr.Dsh ℓ X).obj ν)))) ≫
        (derivedShriekHigher k' q' (2 * (d : ℤ))).map
          (((exactPlusHomologyNatIso (smallEtalePullback vY) M).inv.app
              ((lerayShriekAb i r).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
            (DerivedCategory.Plus.homologyFunctor _ M).map
              ((lerayShriekBaseChange hi wR).app
                  ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
                (lerayShriekAb i' r').map ((exactPlusSingleNatIso (smallEtalePullback vX) 0).hom.app
                  ((CurveTr.Dsh ℓ X).obj ν)))) ≫
            (derivedShriekHigher i' r' M).map
              ((smallEtalePullbackConstantIso vX).hom.app ((CurveTr.Lseq ℓ).obj ν))) =
      (exactPlusHomologyNatIso (smallEtalePullback vS) N).inv.app
          ((lerayShriekAb j p).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
        (DerivedCategory.Plus.homologyFunctor _ N).map
          ((lerayShriekBaseChange hj wP).app ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
            (lerayShriekAb j' p').map ((exactPlusSingleNatIso (smallEtalePullback vX) 0).hom.app
              ((CurveTr.Dsh ℓ X).obj ν))) ≫
        (derivedShriekHigher j' p' N).map
          ((smallEtalePullbackConstantIso vX).hom.app ((CurveTr.Lseq ℓ).obj ν)) ≫
        (g₁'.hom.app ν ≫ (derivedPush q' ⋙
          DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S') (2 * (d : ℤ))).map
          ((exactPlusSingleNatIso (shriek k') 0).inv.app
            ((DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y') M).obj
              ((lerayShriekAb i' r').obj ((constantLevelComplex ℓ X').obj ν))))) := by
    intro N M hN hM g₁ hg₁ g₁' hg₁'
    subst hN hM
    obtain rfl := eq_of_heq hg₁
    obtain rfl := eq_of_heq hg₁'

    have h9 := lerayProjectiveEdgeNatIso_baseChange w w' hp hq hr h hp' hq' hr' h' hj hk hi wP wQ wR d (2 * e) ℓ
      hd hd' hS hS' (constantLevelComplex ℓ X) (constantLevelComplex_isLevel ℓ X) hE'
      (constantLevelShriek_isPrimary ℓ i r) ht' _ rfl _ rfl ν

    have hnat := lerayProjectiveEdgeNatIso_crossNat w' j' p' k' q' i' r' hp' hq' hr' h' d (2 * e) ℓ hd' hS'
      (constantLevelComplex ℓ X ⋙ pullPlus (smallEtalePullback vX)) hE' (constantLevelComplex ℓ X')
      (constantLevelComplex_isLevel ℓ X') ht' (constantLevelShriek_isPrimary ℓ i' r') (φ ν).hom

    have htail := tail_baseChange hk wQ (2 * (d : ℤ))
      ((DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y) (((2 * e : ℕ) : ℤ))).obj
        ((lerayShriekAb i r).obj ((constantLevelComplex ℓ X).obj ν)))
      (((exactPlusHomologyNatIso (smallEtalePullback vY) (((2 * e : ℕ) : ℤ))).inv.app
          ((lerayShriekAb i r).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
        (DerivedCategory.Plus.homologyFunctor _ (((2 * e : ℕ) : ℤ))).map
          ((lerayShriekBaseChange hi wR).app
              ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
            (lerayShriekAb i' r').map ((exactPlusSingleNatIso (smallEtalePullback vX) 0).hom.app
              ((CurveTr.Dsh ℓ X).obj ν)))) ≫
        (derivedShriekHigher i' r' (((2 * e : ℕ) : ℤ))).map
          ((smallEtalePullbackConstantIso vX).hom.app ((CurveTr.Lseq ℓ).obj ν)))
      ((exactPlusHomologyNatIso (smallEtalePullback vY) (((2 * e : ℕ) : ℤ))).inv.app
          ((lerayShriekAb i r).obj ((constantLevelComplex ℓ X).obj ν)) ≫
        (DerivedCategory.Plus.homologyFunctor _ (((2 * e : ℕ) : ℤ))).map
          ((lerayShriekBaseChange hi wR).app ((constantLevelComplex ℓ X).obj ν)))
      ((DerivedCategory.Plus.homologyFunctor _ (((2 * e : ℕ) : ℤ))).map ((lerayShriekAb i' r').map (φ ν).hom))
      (by simp only [φ, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc]; rfl)
    refine combine_abstract (smallEtalePullback vS) (a.hom.app ν) _ _ rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
      h9 hnat htail rfl ?_
    simp only [φ, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.comp_map, Functor.map_comp,
      Category.assoc]
    rfl
  exact key _ _ hsum he₀ h₁ hh₁ h₁' hh₁'

end WeilConjectures.Etale
end

end
