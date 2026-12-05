-- Prove2me | solution 1 for WeilConjectures.Etale.lerayProjectiveCompositionNatIso_clopen_degreeZero_read
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T20:03:25.860606+00:00
-- url     : https://prove2.me/submissions/dd2a1e02-40e2-4fc8-b460-417c6ce53d18

import Mathlib
import Theorems.hex_58.hex_35.Thm_WeilConjectures_Etale_cTr_lerayProjectiveCompositionNatIso_corner
import Theorems.hex_3e.hex_4c.Thm_WeilConjectures_Etale_lerayDominatedNatIso_id
import Theorems.hex_17.hex_87.Thm_WeilConjectures_Etale_lerayThroughOpenIso_degreeZero_read
import Theorems.hex_51.hex_24.Thm_WeilConjectures_Etale_shriekCompIso_id_right
import Theorems.hex_69.hex_82.Thm_WeilConjectures_Etale_sq10Exchange_clopen_finite
import Theorems.hex_af.hex_ee.Thm_WeilConjectures_Etale_concentratedRead_projective

set_option maxHeartbeats 400000

attribute [local instance] WeilConjectures.Etale.c13tShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayProjectiveCompositionNatIso_clopen_degreeZero_read`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor
local notation "Hp" => DerivedCategory.Plus.homologyFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem zt_transport {X Y S : Scheme.{0}} {i i' : X ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion i']
    (h : i = i') (q : Y ⟶ S) (Λ : SmallEtaleAbelianSheaf X) :
    (Hp _ ((0 : ℕ) : ℤ)).map (eqToHom (by subst h; rfl : (derivedPush q).obj ((pullPlus (shriek i)).obj ((Sp _ 0).obj Λ)) =
        (derivedPush q).obj ((pullPlus (shriek i')).obj ((Sp _ 0).obj Λ))) ≫
        (derivedPush q).map ((exactPlusSingleNatIso (shriek i') 0).hom.app Λ)) ≫
      (rightDerivedPlusReadNatIso (smallEtalePushforward q) 0).hom.app ((shriek i').obj Λ) ≫
      (smallEtalePushforward q).rightDerivedZeroIsoSelf.hom.app ((shriek i').obj Λ) ≫
      (smallEtalePushforward q).map (eqToHom (by subst h; rfl : (shriek i').obj Λ = (shriek i).obj Λ)) =
    (Hp _ ((0 : ℕ) : ℤ)).map ((derivedPush q).map ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ)) ≫
      (rightDerivedPlusReadNatIso (smallEtalePushforward q) 0).hom.app ((shriek i).obj Λ) ≫
      (smallEtalePushforward q).rightDerivedZeroIsoSelf.hom.app ((shriek i).obj Λ) := by
  subst h
  simp

private theorem zt_rho_nat {X S : Scheme.{0}} (p : X ⟶ S) {G G' : SmallEtaleAbelianSheaf X} (g : G ⟶ G') :
    (Hp _ ((0 : ℕ) : ℤ)).map ((derivedPush p).map ((Sp _ 0).map g)) ≫
      (rightDerivedPlusReadNatIso (smallEtalePushforward p) 0).hom.app G' ≫
      (smallEtalePushforward p).rightDerivedZeroIsoSelf.hom.app G' =
    ((rightDerivedPlusReadNatIso (smallEtalePushforward p) 0).hom.app G ≫
      (smallEtalePushforward p).rightDerivedZeroIsoSelf.hom.app G) ≫ (smallEtalePushforward p).map g := by
  have n1 := (rightDerivedPlusReadNatIso (smallEtalePushforward p) 0).hom.naturality g
  have n2 := (smallEtalePushforward p).rightDerivedZeroIsoSelf.hom.naturality g
  rw [Category.assoc, ← n2, reassoc_of% n1]

private theorem cts_eqobj {X Y : Scheme.{0}} {i i' : X ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion i']
    (h : i = i') (Λ : SmallEtaleAbelianSheaf X) : (shriek i).obj Λ = (shriek i').obj Λ := by
  subst h; rfl

private theorem cts_hd {𝒟 𝒜 : Type*} [Category* 𝒟] [Category* 𝒜] {F₀ F₁ F₂ G : 𝒟 ⥤ 𝒜}
    (h1 : F₁ = F₀) (h2 : F₁ = F₂) (T : F₂ ≅ G) (ν : 𝒟) :
    ((eqToIso h1).symm ≪≫ eqToIso h2 ≪≫ T).hom.app ν =
      eqToHom (congrArg (fun F => F.obj ν) (h1.symm.trans h2)) ≫ T.hom.app ν := by
  subst h1 h2
  simp

private theorem cts_ki {𝒞 ℬ ℰ : Type*} [Category* 𝒞] [Category* ℬ] [Category* ℰ]
    {S : ℬ ⥤ 𝒞} {J! : ℰ ⥤ ℬ} {C₀ C₁ : 𝒞} {E₀ E₁ : ℰ} {B₀ B₁ B₃ : ℬ}
    {jΦ : C₀ ⟶ C₁} {conc : C₀ ⟶ S.obj B₀} {e1 : B₀ ⟶ B₁} {e2 : B₁ ⟶ J!.obj E₀} {θ : J!.obj E₀ ⟶ B₃}
    {h : E₀ ⟶ E₁} {g : J!.obj E₁ ⟶ B₃} {hinv : E₁ ⟶ E₀} {ε' : C₁ ⟶ S.obj (J!.obj E₁)}
    (hcds : θ = J!.map h ≫ g) (hi : hinv ≫ h = 𝟙 _)
    (hcr : conc ≫ S.map (e1 ≫ e2) = jΦ ≫ ε' ≫ S.map (J!.map hinv)) :
    (jΦ ≫ ε') ≫ S.map g = conc ≫ S.map (e1 ≫ e2 ≫ θ) := by
  subst hcds
  have hs : S.map (e1 ≫ e2 ≫ J!.map h ≫ g) = S.map (e1 ≫ e2) ≫ S.map (J!.map h) ≫ S.map g := by
    simp only [Functor.map_comp, Category.assoc]
  rw [hs, reassoc_of% hcr, ← S.map_comp_assoc, ← J!.map_comp, hi, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]

private theorem cts_omega {U M : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (Λ : SmallEtaleAbelianSheaf U)
    (e : (shriek (i ≫ 𝟙 M)).obj Λ = (shriek i).obj Λ) :
    eqToHom e ≫ (shriekIdIso M).inv.app ((shriek i).obj Λ) ≫ (shriekCompIso i (𝟙 M)).inv.app Λ = 𝟙 _ := by
  have h := congrArg (fun α => α.app Λ) (shriekCompIso_id_right i)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, eqToHom_app] at h
  have he : eqToHom e = (shriekCompIso i (𝟙 M)).hom.app Λ ≫ (shriekIdIso M).hom.app ((shriek i).obj Λ) := by
    rw [← h]
    simp
  rw [he]
  simp

private theorem cts_sheaf {ℰ 𝒢 ℱ 𝒟 : Type*} [Category* ℰ] [Category* 𝒢] [Category* ℱ] [Category* 𝒟]
    {Pp : ℰ ⥤ ℱ} {Pq : 𝒢 ⥤ ℱ} {Prk : ℰ ⥤ 𝒢} (S : ℱ ⥤ 𝒟) {C : Prk ⋙ Pq ≅ Pp} {Λ' F' : ℰ} {A B : 𝒢}
    {eT : F' ⟶ Λ'} {ω : Λ' ⟶ F'} {c1 : Prk.obj Λ' ⟶ A} {c4 : A ⟶ Prk.obj Λ'} {c2 : A ⟶ B} {c3 : B ⟶ A}
    (h14 : c1 ≫ c4 = 𝟙 _) (h23 : c2 ≫ c3 = 𝟙 _) (hω : eT ≫ ω = 𝟙 _) :
    S.map (Pp.map eT) ≫ S.map (C.inv.app Λ' ≫ Pq.map c1 ≫ Pq.map c2) ≫ S.map (Pq.map (c3 ≫ c4 ≫ Prk.map ω)) =
      S.map (C.inv.app F') := by
  have n := C.inv.naturality ω
  simp only [Functor.comp_map] at n
  simp only [← S.map_comp]
  congr 1
  simp only [Category.assoc]
  rw [← Pq.map_comp, ← Pq.map_comp, reassoc_of% h23, reassoc_of% h14, ← n, ← Pp.map_comp_assoc, hω,
    CategoryTheory.Functor.map_id, Category.id_comp]

private theorem zt_main {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ] {R : 𝒞 ⥤ 𝒟} {Hh : 𝒟 ⥤ ℰ}
    {Z₀ Z₁ Z₁₀ Z₁₃ : 𝒟} {W₂ W₄ W₇ : 𝒞} {Y₁ Y₂ Y₃ Y₄ V₁ V₂ V₃ V₄ : ℰ}
    {Dom : Z₀ ⟶ R.obj W₂} {t0 : Z₀ ⟶ Z₁} {TO : Z₁ ⟶ R.obj W₂} {εJ : W₂ ⟶ W₄} {Sg : W₄ ⟶ W₇} {M : W₂ ⟶ W₇}
    {ρA₁ : Hh.obj (R.obj W₄) ⟶ V₁} {ρA₂ : V₁ ⟶ Y₁} {ρB₁ : Hh.obj (R.obj W₇) ⟶ V₂} {ρB₂ : V₂ ⟶ Y₂} {pg : Y₁ ⟶ Y₂}
    {s1 : Z₁ ⟶ Z₁₀} {ρF₁ : Hh.obj Z₁₀ ⟶ V₃} {ρF₂ : V₃ ⟶ Y₃} {pc : Y₃ ⟶ Y₂} {r1 : Z₀ ⟶ Z₁₃}
    {ρ'₁ : Hh.obj Z₁₃ ⟶ V₄} {ρ'₂ : V₄ ⟶ Y₄} {eT : Y₃ ⟶ Y₄} {ψ : Y₄ ⟶ Y₁}
    (hd : Dom = t0 ≫ TO) (hKI : εJ ≫ Sg = M)
    (hF1 : Hh.map (TO ≫ R.map M) ≫ ρB₁ ≫ ρB₂ = Hh.map s1 ≫ ρF₁ ≫ ρF₂ ≫ pc)
    (hρ : Hh.map (R.map Sg) ≫ ρB₁ ≫ ρB₂ = (ρA₁ ≫ ρA₂) ≫ pg)
    (hF4 : Hh.map (t0 ≫ s1) ≫ ρF₁ ≫ ρF₂ ≫ eT = Hh.map r1 ≫ ρ'₁ ≫ ρ'₂) (hF5 : eT ≫ ψ ≫ pg = pc)
    (hm : Mono pg) :
    Hh.map (Dom ≫ R.map εJ) ≫ ρA₁ ≫ ρA₂ = Hh.map r1 ≫ ρ'₁ ≫ ρ'₂ ≫ ψ := by
  rw [← cancel_mono pg]
  subst hd hKI
  simp only [Hh.map_comp, R.map_comp, Category.assoc] at hF1 hF4 hρ ⊢
  rw [← hρ, hF1, ← reassoc_of% hF4, hF5]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- Degree-zero reading of the Leray projective composition isomorphism with finite middle step -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ)
    [Fact ℓ.Prime] {U M Y Q S : Scheme.{0}} (w : S ⟶ Spec (.of K)) (i : U ⟶ M) [IsOpenImmersion i]
    [QuasiCompact i] (r : M ⟶ Y) [IsFinite r] (k : Y ⟶ Q) [IsOpenImmersion k] [IsClosedImmersion k]
    (q : Q ⟶ S) [IsProper q] [LocallyOfFiniteType (((r ≫ k) ≫ q) ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace U] (hp : LocallyProjective K ((r ≫ k) ≫ q))
    (hq : LocallyProjective K q) (hr : LocallyProjective K r) (h1 : LocallyProjective K (𝟙 M))
    (hrk : LocallyProjective K (r ≫ k)) (h : i ≫ (r ≫ k) ≫ q = ((i ≫ r) ≫ k) ≫ q) (ν : ℕ) :
    let Λ := (CurveTr.Dsh ℓ U).obj ν
    let Z := (smallEtalePushforward r).obj ((shriek i).obj Λ)
    (Hp _ ((0 : ℕ) : ℤ)).map ((lerayProjectiveCompositionNatIso w i ((r ≫ k) ≫ q) k q i r hp hq hr h
        (constantLevelComplex ℓ U) (constantLevelComplex_isLevel ℓ U)).hom.app ν ≫
      (derivedPush q).map ((pullPlus (shriek k)).map ((derivedPush r).map
          ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ) ≫
          (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app ((Sp _ 0).obj ((shriek i).obj Λ)) ≫
          (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app ((shriek i).obj Λ)) ≫
        (exactPlusSingleNatIso (shriek k) 0).hom.app Z)) ≫
      (rightDerivedPlusReadNatIso (smallEtalePushforward q) 0).hom.app ((shriek k).obj Z) ≫
      (smallEtalePushforward q).rightDerivedZeroIsoSelf.hom.app ((shriek k).obj Z) =
    (Hp _ ((0 : ℕ) : ℤ)).map ((derivedPush ((r ≫ k) ≫ q)).map ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ)) ≫
      (rightDerivedPlusReadNatIso (smallEtalePushforward ((r ≫ k) ≫ q)) 0).hom.app ((shriek i).obj Λ) ≫
      (smallEtalePushforward ((r ≫ k) ≫ q)).rightDerivedZeroIsoSelf.hom.app ((shriek i).obj Λ) ≫
      ((smallEtalePushforwardComp (r ≫ k) q).inv.app ((shriek i).obj Λ) ≫
        (smallEtalePushforward q).map ((smallEtalePushforwardComp r k).inv.app ((shriek i).obj Λ)) ≫
        (smallEtalePushforward q).map ((ShriekFin.clopenIso k).inv.app Z)) := by
  intro Λ Z
  have Hu : IsPullback i (𝟙 U) (𝟙 M) i := IsPullback.of_vert_isIso ⟨by simp⟩
  have Ht : IsPullback (𝟙 M) r (r ≫ k) k := by
    simpa using (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 M) r r (𝟙 Y)).paste_vert
      (IsKernelPair.id_of_mono k)
  have hck := cTr.lerayProjectiveCompositionNatIso_corner w i ((r ≫ k) ≫ q) k q i r hp hq hr h i (𝟙 M)
    (r ≫ k) (by simp) (by simp) (by simp) Hu h1 hrk (𝟙 M) Ht (by simp) (constantLevelComplex ℓ U)
    (constantLevelComplex_isLevel ℓ U)
  rw [lerayDominatedNatIso_id i ((r ≫ k) ≫ q) h1 Hu] at hck
  have hd := (congrArg (fun e => e.hom.app ν) hck).trans (cts_hd _ _ _ ν)
  have hcts := sq10Exchange_clopen_finite i r k Ht Λ
  have hcr := WeilConjectures.Etale.concentratedRead_projective ℓ i r k ν
  have hcdo := lerayThroughOpenIso_degreeZero_read ℓ i (𝟙 M) r (r ≫ k) hrk k Ht q ν
  have hKI := cts_ki (S := Sp _ 0) (J! := shriek k) hcts
    (Iso.inv_hom_id_app (higherDirectImageZeroIso r) ((shriek i).obj Λ)) hcr
  have hρ := zt_rho_nat q ((ShriekFin.clopenIso k).hom.app Z ≫ (smallEtalePushforwardComp r k).hom.app ((shriek i).obj Λ) ≫
      (smallEtalePushforward (r ≫ k)).map ((shriekIdIso M).inv.app ((shriek i).obj Λ) ≫
        (shriekCompIso i (𝟙 M)).inv.app Λ))
  have hF4 := zt_transport (Category.comp_id i).symm ((r ≫ k) ≫ q) Λ
  have hF5 := cts_sheaf (C := smallEtalePushforwardComp (r ≫ k) q) (𝟭 _)
    (Iso.inv_hom_id_app (smallEtalePushforwardComp r k) ((shriek i).obj Λ))
    (Iso.inv_hom_id_app (ShriekFin.clopenIso k) Z) (cts_omega i Λ (cts_eqobj (Category.comp_id i) Λ))
  simp only [Functor.id_map] at hF5
  exact zt_main (R := derivedPush q) hd hKI hcdo hρ hF4 hF5 inferInstance

end WeilConjectures.Etale
end

end
