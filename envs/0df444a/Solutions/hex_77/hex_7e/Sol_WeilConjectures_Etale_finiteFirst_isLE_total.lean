-- Prove2me | solution 1 for WeilConjectures.Etale.finiteFirst_isLE_total
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:15:48.652615+00:00
-- url     : https://prove2.me/submissions/5c72f07c-ae03-4074-b4be-9b6162c84ccf

import Mathlib
import Definitions.hex_6f.hex_5f.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNatHeavy
import Theorems.hex_98.hex_53.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelComplex_isLevel
import Theorems.hex_98.hex_0d.Thm_WeilConjectures_Etale_finiteFirst_isLE_composite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteFirst_isLE_total`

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

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Boundedness of the compactly supported image along a composite with a finite first step -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {U M T M₂ M₃ E : Scheme.{0}} (wE : E ⟶ Spec (.of K)) (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ T)
    [IsFinite r] (i₂ : T ⟶ M₂) [IsOpenImmersion i₂] (r₂ : M₂ ⟶ E) [IsProper r₂]
    (i₃ : U ⟶ M₃) [IsOpenImmersion i₃] (r₃ : M₃ ⟶ E) [IsProper r₃]
    [LocallyOfFiniteType (r₃ ≫ wE)] [LocallyOfFiniteType (r₂ ≫ wE)] [TopologicalSpace.NoetherianSpace U]
    [IsLocallyNoetherian E] (hr : LocallyProjective K r) (hr₂ : LocallyProjective K r₂)
    (hr₃ : LocallyProjective K r₃) (h₄ : i₃ ≫ r₃ = ((i ≫ r) ≫ i₂) ≫ r₂)
    (e : ℕ) (he : ∀ s : E, topologicalKrullDim ↥((i₂ ≫ r₂).base ⁻¹' {s}) ≤ e)
    (hE : IsUnit (ℓ : Γ(E, ⊤))) (x : ℕ) :
    ((lerayShriekAb i₃ r₃).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ) :=
  have : DerivedCategory.Plus.TStructure.t.IsLE
      ((constantLevelComplex ℓ U ⋙ lerayShriekAb i r ⋙ lerayShriekAb i₂ r₂).obj x) ((2 * e : ℕ) : ℤ) :=
    finiteFirst_isLE_composite ℓ i r i₂ r₂ hr₂ e he hE x
  DerivedCategory.Plus.TStructure.t.isLE_of_iso
    ((lerayProjectiveCompositionNatIso wE i₃ r₃ i₂ r₂ i r hr₃ hr₂ hr h₄ (constantLevelComplex ℓ U)
      (constantLevelComplex_isLevel ℓ U)).app x).symm _

end WeilConjectures.Etale
end

end
