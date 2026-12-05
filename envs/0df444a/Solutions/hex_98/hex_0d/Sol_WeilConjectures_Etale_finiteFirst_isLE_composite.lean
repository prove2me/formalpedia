-- Prove2me | solution 1 for WeilConjectures.Etale.finiteFirst_isLE_composite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:11:05.930919+00:00
-- url     : https://prove2.me/submissions/c15bb633-7554-47be-b5db-d6e66dde854f

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Theorems.hex_bc.hex_3b.Thm_WeilConjectures_Etale_finiteFirst_isLE_second

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteFirst_isLE_composite`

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

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance a48vShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

private def v_finSingleIso {U M Y : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r]
    (F : SmallEtaleAbelianSheaf U) :
    (lerayShriekAb i r).obj ((Sp _ 0).obj F) ≅
      (Sp (SmallEtaleAbelianSheaf Y) 0).obj ((RfShriek.higher i r (2 * 0)).obj F) :=
  (derivedPush r).mapIso ((exactPlusSingleNatIso (shriek i) 0).app F) ≪≫
    (rightDerivedExactNatIso (smallEtalePushforward r)).app
      ((Sp _ 0).obj ((shriek i).obj F)) ≪≫
    (exactPlusSingleNatIso (smallEtalePushforward r) 0).app ((shriek i).obj F) ≪≫
    (Sp (SmallEtaleAbelianSheaf Y) 0).mapIso ((higherDirectImageZeroIso r).app ((shriek i).obj F)).symm

/-- Boundedness of the compactly supported image of a finite first step followed by a step of fibre dimension $e$ -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {U M T M₂ E : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ T) [IsFinite r]
    (i₂ : T ⟶ M₂) [IsOpenImmersion i₂] (r₂ : M₂ ⟶ E) [IsProper r₂] [IsLocallyNoetherian E]
    (hr₂ : LocallyProjective K r₂) (e : ℕ) (he : ∀ s : E, topologicalKrullDim ↥((i₂ ≫ r₂).base ⁻¹' {s}) ≤ e)
    (hE : IsUnit (ℓ : Γ(E, ⊤))) (x : ℕ) :
    ((lerayShriekAb i₂ r₂).obj ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj x))).IsLE
      ((2 * e : ℕ) : ℤ) :=
  have : DerivedCategory.Plus.TStructure.t.IsLE ((lerayShriekAb i₂ r₂).obj ((Sp _ 0).obj
      ((RfShriek.higher i r (2 * 0)).obj ((CurveTr.Dsh ℓ U).obj x)))) ((2 * e : ℕ) : ℤ) :=
    finiteFirst_isLE_second ℓ i r i₂ r₂ hr₂ e he hE x
  DerivedCategory.Plus.TStructure.t.isLE_of_iso
    ((lerayShriekAb i₂ r₂).mapIso (v_finSingleIso i r ((CurveTr.Dsh ℓ U).obj x)).symm) _

end WeilConjectures.Etale
end

end
