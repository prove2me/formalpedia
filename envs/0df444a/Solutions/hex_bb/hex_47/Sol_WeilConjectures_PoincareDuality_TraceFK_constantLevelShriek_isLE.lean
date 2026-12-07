-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.constantLevelShriek_isLE
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:05:07.166043+00:00
-- url     : https://prove2.me/submissions/4442732b-3cba-423e-986e-780bc1144e92

import Mathlib
import Definitions.hex_a6.hex_16.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelData
import Theorems.hex_b4.hex_9c.Thm_WeilConjectures_PoincareDuality_TraceFK_lerayShriekAb_single_bound

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.constantLevelShriek_isLE`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsConstantLevel

open private WeilConjectures.PoincareDuality.TraceFK.nsmul_id_of_iso from Definitions.hex_a6.hex_16.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelData

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale WeilConjectures.TraceFormula.Glue
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal

namespace WeilConjectures.PoincareDuality.TraceFK
open private nsmul_id_of_iso from Definitions.hex_a6.hex_16.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelData

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

set_option backward.isDefEq.respectTransparency.types false in

/-- Compactly supported pushforward of constants is bounded -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y) [IsProper p]
    [IsLocallyNoetherian Y] (hp : LocallyProjective K p)
    (e ℓ : ℕ) [Fact ℓ.Prime] (he : ∀ y : Y, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {y}) ≤ e)
    (hℓ : IsUnit (ℓ : Γ(Y, ⊤))) (ν : ℕ) :
    ((constantLevelComplex ℓ X ⋙ lerayShriekAb j p).obj ν).IsLE (2 * (e : ℤ)) := by
  let n := ℓ ^ (ν + 1)
  let G := (CurveTr.Dsh ℓ X).obj ν
  have hG : n • 𝟙 G = 0 :=
    nsmul_id_of_iso (levelC0 (X := X) n).symm n (Coefficients.forget_killed X n _)
  have b := lerayShriekAb_single_bound j p hp e ℓ he hℓ G ⟨ν + 1, hG⟩ 0
  have hB : ((derivedPush p).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
    ((shriek j).obj G))).IsLE (2 * (e : ℤ)) := by simpa only [zero_add] using b
  let S := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0
  let : DerivedCategory.Plus.TStructure.t.IsLE
      ((derivedPush p).obj ((shriek j ⋙ S).obj G)) (2 * (e : ℤ)) := hB
  exact DerivedCategory.Plus.TStructure.t.isLE_of_iso
    ((derivedPush p).mapIso ((exactPlusSingleNatIso (shriek j) 0).app G).symm) _

end WeilConjectures.PoincareDuality.TraceFK
end

end
