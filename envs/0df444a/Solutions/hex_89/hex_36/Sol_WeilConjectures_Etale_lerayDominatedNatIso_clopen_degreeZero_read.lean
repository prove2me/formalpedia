-- Prove2me | solution 1 for WeilConjectures.Etale.lerayDominatedNatIso_clopen_degreeZero_read
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T20:03:24.68903+00:00
-- url     : https://prove2.me/submissions/d38aceda-b502-4b9d-a026-77b620cfd49f

import Mathlib
import Theorems.hex_8b.hex_c0.Thm_WeilConjectures_Etale_lerayDominatedNatIso_eq_through
import Theorems.hex_17.hex_87.Thm_WeilConjectures_Etale_lerayThroughOpenIso_degreeZero_read
import Theorems.hex_a5.hex_89.Thm_WeilConjectures_Etale_shriekPushId_single
import Theorems.hex_a7.hex_1b.Thm_WeilConjectures_Etale_sq10Exchange_clopen_trivial
import Theorems.hex_d5.hex_05.Thm_WeilConjectures_Etale_shriekIdIso_comp_eqToHom_eq_id
import Theorems.hex_01.hex_8c.Thm_WeilConjectures_Etale_concentratedRead_dominated

set_option maxHeartbeats 400000

attribute [local instance] WeilConjectures.Etale.c13deShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayDominatedNatIso_clopen_degreeZero_read`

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

private theorem cde_hd {𝒟 𝒜 ℬ : Type*} [Category* 𝒟] [Category* 𝒜] [Category* ℬ] {E : 𝒟 ⥤ 𝒜}
    {F F' : 𝒜 ⥤ ℬ} {G : 𝒜 ⥤ 𝒜} (L : 𝒜 ⥤ ℬ) (h : E ⋙ F = E ⋙ F') (T : E ⋙ F' ≅ E ⋙ (G ⋙ L))
    (σ : G ≅ 𝟭 𝒜) (ν : 𝒟) :
    (eqToIso h ≪≫ T ≪≫ Functor.isoWhiskerLeft E (Functor.isoWhiskerRight σ L ≪≫ Functor.leftUnitor L)).hom.app ν =
      eqToHom (by rw [h]) ≫ T.hom.app ν ≫ L.map (σ.hom.app (E.obj ν)) := by
  simp [eqToHom_app]

private theorem cde_ki {𝒜 𝒞 ℬ ℰ : Type*} [Category* 𝒜] [Category* 𝒞] [Category* ℬ] [Category* ℰ]
    {J : 𝒜 ⥤ 𝒞} {S : ℬ ⥤ 𝒞} {J! : ℰ ⥤ ℬ}
    {A₀ A₁ A₂ A₃ A₄ : 𝒜} {E₀ E₁ E₂ : ℰ} {B₀ B₁ B₃ : ℬ}
    {spi : A₀ ⟶ A₄} {a : A₀ ⟶ A₁} {b : A₁ ⟶ A₂} {c : A₂ ⟶ A₃} {d : A₃ ⟶ A₄}
    {conc : J.obj A₀ ⟶ S.obj B₀} {e1 : B₀ ⟶ B₁} {e2 : B₁ ⟶ J!.obj E₀} {θ : J!.obj E₀ ⟶ B₃}
    {h : E₀ ⟶ E₁} {ψ0 : E₁ ⟶ E₂} {g : J!.obj E₂ ⟶ B₃} {hinv : E₁ ⟶ E₀}
    {ε' : J.obj A₃ ⟶ S.obj (J!.obj E₁)} {εΛ : J.obj A₄ ⟶ S.obj (J!.obj E₂)}
    (hcdi : spi = a ≫ b ≫ c ≫ d) (hcds : θ = J!.map (h ≫ ψ0) ≫ g) (hi : hinv ≫ h = 𝟙 _)
    (hcr : conc ≫ S.map (e1 ≫ e2) = J.map (a ≫ b ≫ c) ≫ ε' ≫ S.map (J!.map hinv))
    (hnat : J.map d ≫ εΛ = ε' ≫ S.map (J!.map ψ0)) :
    J.map spi ≫ εΛ ≫ S.map g = conc ≫ S.map (e1 ≫ e2 ≫ θ) := by
  subst hcdi hcds
  have hS : S.map (J!.map hinv) ≫ S.map (J!.map h) = 𝟙 _ := by
    rw [← S.map_comp, ← J!.map_comp, hi, J!.map_id, S.map_id]
  simp only [Functor.map_comp, Category.assoc] at hcr hnat ⊢
  rw [reassoc_of% hcr, reassoc_of% hnat, reassoc_of% hS]

private theorem zne_transport {X Y S : Scheme.{0}} {i i' : X ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion i']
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

private theorem zne_rho_nat {X S : Scheme.{0}} (p : X ⟶ S) {G G' : SmallEtaleAbelianSheaf X} (g : G ⟶ G') :
    (Hp _ ((0 : ℕ) : ℤ)).map ((derivedPush p).map ((Sp _ 0).map g)) ≫
      (rightDerivedPlusReadNatIso (smallEtalePushforward p) 0).hom.app G' ≫
      (smallEtalePushforward p).rightDerivedZeroIsoSelf.hom.app G' =
    ((rightDerivedPlusReadNatIso (smallEtalePushforward p) 0).hom.app G ≫
      (smallEtalePushforward p).rightDerivedZeroIsoSelf.hom.app G) ≫ (smallEtalePushforward p).map g := by
  have n1 := (rightDerivedPlusReadNatIso (smallEtalePushforward p) 0).hom.naturality g
  have n2 := (smallEtalePushforward p).rightDerivedZeroIsoSelf.hom.naturality g
  rw [Category.assoc, ← n2, reassoc_of% n1]

private theorem cde_eqobj {X Y : Scheme.{0}} {i i' : X ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion i']
    (h : i = i') (Λ : SmallEtaleAbelianSheaf X) : (shriek i).obj Λ = (shriek i').obj Λ := by
  subst h; rfl

private theorem cde_sheaf {ℰ ℬ ℱ 𝒟 : Type*} [Category* ℰ] [Category* ℬ] [Category* ℱ] [Category* 𝒟]
    {Pjp : ℰ ⥤ ℱ} {Pp : ℬ ⥤ ℱ} {Pj : ℰ ⥤ ℬ} (S : ℱ ⥤ 𝒟) {C : Pj ⋙ Pp ≅ Pjp} {Λ F' L1 : ℰ} {Jl : ℬ}
    {eT : F' ⟶ L1} {s : L1 ⟶ Λ} {ω : Λ ⟶ F'} {ci : Pj.obj Λ ⟶ Jl} {ch : Jl ⟶ Pj.obj Λ}
    (hci : ci ≫ ch = 𝟙 _) (hω : eT ≫ s ≫ ω = 𝟙 _) :
    S.map (Pjp.map eT) ≫ S.map (Pjp.map s ≫ C.inv.app Λ ≫ Pp.map ci) ≫ S.map (Pp.map (ch ≫ Pj.map ω)) =
      S.map (C.inv.app F') := by
  have n := C.inv.naturality ω
  simp only [Functor.comp_map] at n
  simp only [← S.map_comp]
  congr 1
  rw [Pp.map_comp]
  simp only [Category.assoc]
  rw [← Pp.map_comp_assoc, hci, Pp.map_id, Category.id_comp, ← n, ← Pjp.map_comp_assoc,
    ← Pjp.map_comp_assoc, Category.assoc, hω, Pjp.map_id, Category.id_comp]

private theorem zne_main {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ] {R : 𝒞 ⥤ 𝒟} {Hh : 𝒟 ⥤ ℰ}
    {Z₀ Z₁ Z₁₀ Z₁₃ : 𝒟} {W₂ W₃ W₄ W₇ : 𝒞} {Y₁ Y₂ Y₃ Y₄ V₁ V₂ V₃ V₄ : ℰ}
    {Dom : Z₀ ⟶ R.obj W₃} {t0 : Z₀ ⟶ Z₁} {TO : Z₁ ⟶ R.obj W₂} {spiJ : W₂ ⟶ W₃} {εΛ : W₃ ⟶ W₄}
    {Sg : W₄ ⟶ W₇} {M : W₂ ⟶ W₇}
    {ρA₁ : Hh.obj (R.obj W₄) ⟶ V₁} {ρA₂ : V₁ ⟶ Y₁} {ρB₁ : Hh.obj (R.obj W₇) ⟶ V₂} {ρB₂ : V₂ ⟶ Y₂} {pg : Y₁ ⟶ Y₂}
    {s1 : Z₁ ⟶ Z₁₀} {ρF₁ : Hh.obj Z₁₀ ⟶ V₃} {ρF₂ : V₃ ⟶ Y₃} {pc : Y₃ ⟶ Y₂} {r1 : Z₀ ⟶ Z₁₃}
    {ρ'₁ : Hh.obj Z₁₃ ⟶ V₄} {ρ'₂ : V₄ ⟶ Y₄} {eT : Y₃ ⟶ Y₄} {ψ : Y₄ ⟶ Y₁}
    (hd : Dom = t0 ≫ TO ≫ R.map spiJ) (hKI : spiJ ≫ εΛ ≫ Sg = M)
    (hF1 : Hh.map (TO ≫ R.map M) ≫ ρB₁ ≫ ρB₂ = Hh.map s1 ≫ ρF₁ ≫ ρF₂ ≫ pc)
    (hρ : Hh.map (R.map Sg) ≫ ρB₁ ≫ ρB₂ = (ρA₁ ≫ ρA₂) ≫ pg)
    (hF4 : Hh.map (t0 ≫ s1) ≫ ρF₁ ≫ ρF₂ ≫ eT = Hh.map r1 ≫ ρ'₁ ≫ ρ'₂) (hF5 : eT ≫ ψ ≫ pg = pc)
    (hm : Mono pg) :
    Hh.map (Dom ≫ R.map εΛ) ≫ ρA₁ ≫ ρA₂ = Hh.map r1 ≫ ρ'₁ ≫ ρ'₂ ≫ ψ := by
  rw [← cancel_mono pg]
  subst hd hKI
  simp only [Hh.map_comp, R.map_comp, Category.assoc] at hF1 hF4 hρ ⊢
  rw [← hρ, hF1, ← reassoc_of% hF4, hF5]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- Degree-zero reading of the dominated comparison along an open and closed section -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j] (hj : LocallyProjective K j)
    (p : P ⟶ S) (H : IsPullback (𝟙 X) (𝟙 X) j j) (ν : ℕ) :
    let Λ := (CurveTr.Dsh ℓ X).obj ν
    (Hp _ ((0 : ℕ) : ℤ)).map ((lerayDominatedNatIso j p j hj (𝟙 X) H (constantLevelComplex ℓ X)
        (constantLevelComplex_isLevel ℓ X)).hom.app ν ≫
      (derivedPush p).map ((exactPlusSingleNatIso (shriek j) 0).hom.app Λ)) ≫
      (rightDerivedPlusReadNatIso (smallEtalePushforward p) 0).hom.app ((shriek j).obj Λ) ≫
      (smallEtalePushforward p).rightDerivedZeroIsoSelf.hom.app ((shriek j).obj Λ) =
    (Hp _ ((0 : ℕ) : ℤ)).map ((derivedPush (j ≫ p)).map ((exactPlusSingleNatIso (shriek (𝟙 X)) 0).hom.app Λ)) ≫
      (rightDerivedPlusReadNatIso (smallEtalePushforward (j ≫ p)) 0).hom.app ((shriek (𝟙 X)).obj Λ) ≫
      (smallEtalePushforward (j ≫ p)).rightDerivedZeroIsoSelf.hom.app ((shriek (𝟙 X)).obj Λ) ≫
      ((smallEtalePushforward (j ≫ p)).map ((shriekIdIso X).hom.app Λ) ≫
        (smallEtalePushforwardComp j p).inv.app Λ ≫
        (smallEtalePushforward p).map ((ShriekFin.clopenIso j).inv.app Λ)) := by
  intro Λ
  have hck := lerayDominatedNatIso_eq_through (𝟙 X) j hj j H p (constantLevelComplex ℓ X)
    (constantLevelComplex_isLevel ℓ X)
  have hd := (congrArg (fun e => e.hom.app ν) hck).trans (cde_hd _ _ _ _ ν)
  have hcdi := shriekPushId_single X 0 Λ
  have hcds := sq10Exchange_clopen_trivial j H Λ
  have hcr := WeilConjectures.Etale.concentratedRead_dominated ℓ (𝟙 X) (𝟙 X) j ν
  have hcdo := lerayThroughOpenIso_degreeZero_read ℓ (𝟙 X) (𝟙 X) (𝟙 X) j hj j H p ν
  have hnat := (exactPlusSingleNatIso (shriek j) 0).hom.naturality
    ((smallEtalePushforwardId X).hom.app ((shriek (𝟙 X)).obj Λ) ≫ (shriekIdIso X).hom.app Λ)
  simp only [Functor.comp_map, Functor.id_obj] at hnat
  have hKI := cde_ki (J := pullPlus (shriek j)) (S := Sp _ 0) (J! := shriek j) hcdi hcds (Iso.inv_hom_id_app (higherDirectImageZeroIso (𝟙 X)) ((shriek (𝟙 X)).obj Λ))
    hcr hnat
  have hρ := zne_rho_nat p ((ShriekFin.clopenIso j).hom.app Λ ≫ (smallEtalePushforward j).map
      ((shriekIdIso X).inv.app Λ ≫ (shriekIdIso X).inv.app ((shriek (𝟙 X)).obj Λ) ≫
        (shriekCompIso (𝟙 X) (𝟙 X)).inv.app Λ))
  have hF4 := zne_transport (Category.id_comp (𝟙 X)).symm (j ≫ p) Λ
  have hF5 := cde_sheaf (C := smallEtalePushforwardComp j p) (𝟭 _)
    (Iso.inv_hom_id_app (ShriekFin.clopenIso j) Λ) (WeilConjectures.Etale.shriekIdIso_comp_eqToHom_eq_id X Λ (cde_eqobj (Category.id_comp (𝟙 X)) Λ))
  simp only [Functor.id_map] at hF5
  exact zne_main (R := derivedPush p) hd hKI hcdo hρ hF4 hF5 inferInstance

end WeilConjectures.Etale
end

end
