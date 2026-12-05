-- Prove2me | solution 1 for WeilConjectures.Etale.lerayLevelDiagram_comp_homology_single_deg
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:34:55.60018+00:00
-- url     : https://prove2.me/submissions/d585d4d2-cf86-4106-b9e3-249caa6ed80b

import Mathlib
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayLevelDiagram_comp_homology_single_deg`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Glue
open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open WeilConjectures.CurveTrace.CoefficientComplex WeilConjectures.CurveTrace.CoefficientComplex.Coefficients
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram exactPlusHomologyNatIso exactPlusSingleNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Leray level diagrams are stable under taking a cohomology sheaf placed in any degree -/
theorem _root_.solution {X : Scheme.{0}} {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) (m a : ℤ) :
    LerayLevelDiagram (E ⋙ DerivedCategory.Plus.homologyFunctor _ m ⋙
      DerivedCategory.Plus.singleFunctor _ a) := by
  intro x
  obtain ⟨n, hn, L, ⟨e⟩⟩ := hE x
  let M := (DerivedCategory.Plus.homologyFunctor (Sheaves X n) m).obj L
  exact ⟨n, hn, (DerivedCategory.Plus.singleFunctor (Sheaves X n) a).obj M,
    ⟨(DerivedCategory.Plus.singleFunctor _ a).mapIso
      ((DerivedCategory.Plus.homologyFunctor _ m).mapIso e ≪≫
        (exactPlusHomologyNatIso (forgetFunctor X n) m).app L) ≪≫
      ((exactPlusSingleNatIso (forgetFunctor X n) a).app M).symm⟩⟩

end WeilConjectures.Etale
end

end
