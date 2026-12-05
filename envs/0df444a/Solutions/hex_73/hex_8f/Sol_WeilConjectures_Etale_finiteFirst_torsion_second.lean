-- Prove2me | solution 1 for WeilConjectures.Etale.finiteFirst_torsion_second
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:25:58.821507+00:00
-- url     : https://prove2.me/submissions/c36bba76-df5d-4fa8-b2a5-b83732f2d5bd

import Mathlib
import Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Theorems.hex_4d.hex_8c.Thm_WeilConjectures_Etale_finiteFirst_torsion_composite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteFirst_torsion_second`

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

/-- $\ell$-primary torsion of a second step applied to the degree-zero image of a finite first step -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {U M T M₂ M₃ E : Scheme.{0}} (wE : E ⟶ Spec (.of K)) (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ T)
    [IsFinite r] (i₂ : T ⟶ M₂) [IsOpenImmersion i₂] (r₂ : M₂ ⟶ E) [IsProper r₂]
    (i₃ : U ⟶ M₃) [IsOpenImmersion i₃] (r₃ : M₃ ⟶ E) [IsProper r₃]
    [LocallyOfFiniteType (r₃ ≫ wE)] [LocallyOfFiniteType (r₂ ≫ wE)] [TopologicalSpace.NoetherianSpace U]
    (hr : LocallyProjective K r) (hr₂ : LocallyProjective K r₂)
    (hr₃ : LocallyProjective K r₃) (h₄ : i₃ ≫ r₃ = ((i ≫ r) ≫ i₂) ≫ r₂) (x : ℕ) (a : ℤ) :
    ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i₂ r₂).obj
      (((CurveTr.Dsh ℓ U ⋙ RfShriek.higher i r (2 * 0)) ⋙ Sp _ 0).obj x))) = 0 := by
  obtain ⟨N, hN⟩ := finiteFirst_torsion_composite wE i r i₂ r₂ i₃ r₃ hr hr₂ hr₃ h₄ x a (ℓ := ℓ)
  exact ⟨N, v_nsmul_of_iso ((Hp _ a).mapIso
    ((lerayShriekAb i₂ r₂).mapIso (v_finSingleIso i r ((CurveTr.Dsh ℓ U).obj x)).symm)) _ hN⟩

end WeilConjectures.Etale
end

end
