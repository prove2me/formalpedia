-- Prove2me | solution 1 for WeilConjectures.Etale.finiteFirst_isLE_second
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:04:53.776043+00:00
-- url     : https://prove2.me/submissions/e4603372-7f6f-4cc3-8958-578ad3f7ea3a

import Mathlib
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Theorems.hex_21.hex_1c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelShriek_isPrimary
import Theorems.hex_b4.hex_9c.Thm_WeilConjectures_PoincareDuality_TraceFK_lerayShriekAb_single_bound

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteFirst_isLE_second`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance a48vShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

private lemma v_nsmul_of_iso {C : Type*} [Category* C] [Preadditive C]
    {A B : C} (e : A ≅ B) (n : ℕ) (h : n • 𝟙 B = 0) : n • 𝟙 A = 0 := by
  have h' : e.hom ≫ (n • 𝟙 B) ≫ e.inv = n • 𝟙 A := by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Iso.hom_inv_id]
  rw [← h', h, Limits.zero_comp, Limits.comp_zero]

private def v_finSingleIso {U M Y : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r]
    (F : SmallEtaleAbelianSheaf U) :
    (lerayShriekAb i r).obj ((Sp _ 0).obj F) ≅
      (Sp (SmallEtaleAbelianSheaf Y) 0).obj ((RfShriek.higher i r (2 * 0)).obj F) :=
  (derivedPush r).mapIso ((exactPlusSingleNatIso (shriek i) 0).app F) ≪≫
    (rightDerivedExactNatIso (smallEtalePushforward r)).app
      ((Sp _ 0).obj ((shriek i).obj F)) ≪≫
    (exactPlusSingleNatIso (smallEtalePushforward r) 0).app ((shriek i).obj F) ≪≫
    (Sp (SmallEtaleAbelianSheaf Y) 0).mapIso ((higherDirectImageZeroIso r).app ((shriek i).obj F)).symm

private lemma v_single_isLE {K : Type} [Field K] [PerfectField K]
    {X Y P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y) [IsProper p]
    [IsLocallyNoetherian Y] (hp : LocallyProjective K p)
    (e ℓ : ℕ) (he : ∀ y : Y, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {y}) ≤ e)
    (hℓ : IsUnit (ℓ : Γ(Y, ⊤))) (G : SmallEtaleAbelianSheaf X) (hG : ∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) :
    ((lerayShriekAb j p).obj ((Sp _ 0).obj G)).IsLE ((2 * e : ℕ) : ℤ) := by
  have b := lerayShriekAb_single_bound j p hp e ℓ he hℓ G hG 0
  have hB : ((derivedPush p).obj ((Sp _ 0).obj ((shriek j).obj G))).IsLE ((2 * e : ℕ) : ℤ) := by
    simpa only [zero_add, Nat.cast_mul, Nat.cast_ofNat] using b
  let S := Sp (SmallEtaleAbelianSheaf P) 0
  let : DerivedCategory.Plus.TStructure.t.IsLE
      ((derivedPush p).obj ((shriek j ⋙ S).obj G)) ((2 * e : ℕ) : ℤ) := hB
  exact DerivedCategory.Plus.TStructure.t.isLE_of_iso
    ((derivedPush p).mapIso ((exactPlusSingleNatIso (shriek j) 0).app G).symm) _

private def v_singleHomology (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory A] :
    Sp A 0 ⋙ Hp A 0 ≅ 𝟭 A :=
  Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso A 0)
    (DerivedCategory.homologyFunctor A 0) ≪≫ DerivedCategory.singleFunctorCompHomologyFunctorIso A 0

private lemma v_higher_torsion (ℓ : ℕ) [Fact ℓ.Prime] {U M Y : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (r : M ⟶ Y) [IsFinite r] (ν : ℕ) :
    ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((RfShriek.higher i r (2 * 0)).obj ((CurveTr.Dsh ℓ U).obj ν)) = 0 := by
  obtain ⟨N, hN⟩ := constantLevelShriek_isPrimary ℓ i r ν 0
  let a : (RfShriek.higher i r (2 * 0)).obj ((CurveTr.Dsh ℓ U).obj ν) ≅
      (Hp _ 0).obj ((constantLevelComplex ℓ U ⋙ lerayShriekAb i r).obj ν) :=
    ((v_singleHomology (SmallEtaleAbelianSheaf Y)).app _).symm ≪≫
      (Hp _ 0).mapIso (v_finSingleIso i r ((CurveTr.Dsh ℓ U).obj ν)).symm
  exact ⟨N, v_nsmul_of_iso a _ hN⟩

/-- Boundedness of a second step applied to the degree-zero image of a finite first step -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {U M T M₂ E : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ T) [IsFinite r]
    (i₂ : T ⟶ M₂) [IsOpenImmersion i₂] (r₂ : M₂ ⟶ E) [IsProper r₂] [IsLocallyNoetherian E]
    (hr₂ : LocallyProjective K r₂) (e : ℕ) (he : ∀ s : E, topologicalKrullDim ↥((i₂ ≫ r₂).base ⁻¹' {s}) ≤ e)
    (hE : IsUnit (ℓ : Γ(E, ⊤))) (x : ℕ) :
    ((lerayShriekAb i₂ r₂).obj (((CurveTr.Dsh ℓ U ⋙ RfShriek.higher i r (2 * 0)) ⋙ Sp _ 0).obj x)).IsLE
      ((2 * e : ℕ) : ℤ) :=
  v_single_isLE i₂ r₂ hr₂ e ℓ he hE _ (v_higher_torsion ℓ i r x)

end WeilConjectures.Etale
end

end
