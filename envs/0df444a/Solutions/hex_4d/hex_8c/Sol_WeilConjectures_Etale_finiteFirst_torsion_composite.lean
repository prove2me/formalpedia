-- Prove2me | solution 1 for WeilConjectures.Etale.finiteFirst_torsion_composite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:56:56.047276+00:00
-- url     : https://prove2.me/submissions/7f6927b7-f71a-4c56-b4b1-a18e149d6047

import Mathlib
import Definitions.hex_6f.hex_5f.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNatHeavy
import Theorems.hex_98.hex_53.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelComplex_isLevel
import Theorems.hex_21.hex_1c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelShriek_isPrimary

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteFirst_torsion_composite`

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
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma v_nsmul_of_iso {C : Type*} [Category* C] [Preadditive C]
    {A B : C} (e : A ≅ B) (n : ℕ) (h : n • 𝟙 B = 0) : n • 𝟙 A = 0 := by
  have h' : e.hom ≫ (n • 𝟙 B) ≫ e.inv = n • 𝟙 A := by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Iso.hom_inv_id]
  rw [← h', h, Limits.zero_comp, Limits.comp_zero]

/-- $\ell$-primary torsion of the iterated compactly supported image of constant levels -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {U M T M₂ M₃ E : Scheme.{0}} (wE : E ⟶ Spec (.of K)) (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ T)
    [IsProper r] (i₂ : T ⟶ M₂) [IsOpenImmersion i₂] (r₂ : M₂ ⟶ E) [IsProper r₂]
    (i₃ : U ⟶ M₃) [IsOpenImmersion i₃] (r₃ : M₃ ⟶ E) [IsProper r₃]
    [LocallyOfFiniteType (r₃ ≫ wE)] [LocallyOfFiniteType (r₂ ≫ wE)] [TopologicalSpace.NoetherianSpace U]
    (hr : LocallyProjective K r) (hr₂ : LocallyProjective K r₂)
    (hr₃ : LocallyProjective K r₃) (h₄ : i₃ ≫ r₃ = ((i ≫ r) ≫ i₂) ≫ r₂) (x : ℕ) (a : ℤ) :
    ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i₂ r₂).obj ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj x)))) = 0 := by
  obtain ⟨N, hN⟩ := constantLevelShriek_isPrimary ℓ i₃ r₃ x a
  exact ⟨N, v_nsmul_of_iso ((Hp _ a).mapIso ((lerayProjectiveCompositionNatIso wE i₃ r₃ i₂ r₂ i r hr₃ hr₂ hr h₄
    (constantLevelComplex ℓ U) (constantLevelComplex_isLevel ℓ U)).app x).symm) _ hN⟩

end WeilConjectures.Etale
end

end
