-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.phiR_iotaLam
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:23:27.933444+00:00
-- url     : https://prove2.me/submissions/6ebab63f-6f5f-4c16-af8e-08b073702e90

import Mathlib
import Definitions.hex_f3.hex_4b.Def_WeilConjectures_PoincareDuality_TraceFKKummerLevelInclusion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.phiR_iotaLam`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.muInclusion WeilConjectures.PoincareDuality.TraceFK.muInclusion_ι WeilConjectures.PoincareDuality.TraceFK.n WeilConjectures.PoincareDuality.TraceFK.psiR_iotaLam from Definitions.hex_f3.hex_4b.Def_WeilConjectures_PoincareDuality_TraceFKKummerLevelInclusion

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.TraceFormula.Assembly (iotaLam)

namespace WeilConjectures.PoincareDuality.TraceFK
open private muInclusion muInclusion_ι n psiR_iotaLam from Definitions.hex_f3.hex_4b.Def_WeilConjectures_PoincareDuality_TraceFKKummerLevelInclusion

variable {X : Scheme.{0}} (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)

variable {R : Type} [CommRing R] (s : X ⟶ Spec (.of R))
  {ζ η : R} (hζ : ζ ^ n ℓ ν = 1) (hη : η ^ n ℓ (ν + 1) = 1)

set_option backward.isDefEq.respectTransparency.types false in

/-- The identification Λ_ν ≅ μ across levels -/
theorem _root_.solution (h : η ^ ℓ = ζ) :
    phiR s (n ℓ ν) hζ ≫ (kummerInclusion (X := X) ℓ ν).τ₁ =
      (constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map (iotaLam.{0} ℓ ν) ≫
        phiR s (n ℓ (ν + 1)) hη := by
  rw [← cancel_mono (kernel.ι (n ℓ (ν + 1) • 𝟙 (Gm X))), Category.assoc,
    show (kummerInclusion (X := X) ℓ ν).τ₁ = muInclusion ℓ ν from rfl,
    muInclusion_ι, phiR_comp_ι]
  erw [Category.assoc, phiR_comp_ι]
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ (Gm X).property
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  change _ = toSheafify _ _ ≫ sheafifyMap _ ((Functor.const X.Etaleᵒᵖ).map
    (iotaLam.{0} ℓ ν)) ≫ _
  rw [toSheafify_phiGmR, ← toSheafify_naturality_assoc]
  exact (psiR_iotaLam ℓ ν s hζ hη h).trans
    (congrArg (fun f ↦ (Functor.const X.Etaleᵒᵖ).map (iotaLam.{0} ℓ ν) ≫ f)
      (toSheafify_phiGmR s (n ℓ (ν + 1)) hη).symm)

end WeilConjectures.PoincareDuality.TraceFK
end

end
