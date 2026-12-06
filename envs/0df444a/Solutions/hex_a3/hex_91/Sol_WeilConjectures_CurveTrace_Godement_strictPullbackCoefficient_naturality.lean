-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_naturality
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T17:03:19.155834+00:00
-- url     : https://prove2.me/submissions/2a2d2886-0558-4ce6-babe-783479901345

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Theorems.hex_5f.hex_c9.Thm_WeilConjectures_CurveTrace_Godement_Normalized_plusCoefficientMap_comp
import Theorems.hex_0d.hex_46.Thm_WeilConjectures_CurveTrace_Godement_strictSectionsPullback_naturality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_naturality`

SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the sheaf and in the site when the families of points are, pp. 211-213 of the PDF. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  {F F' : SmallEtaleAbelianSheaf Y} {H H' : SmallEtaleAbelianSheaf X}
  (u : F ⟶ F') (v : H ⟶ H')
  (a : (smallEtalePullback f).obj F ⟶ H) (a' : (smallEtalePullback f).obj F' ⟶ H')
  (h : (smallEtalePullback f).map u ≫ a' = a ≫ v)
include h in
/-- The strict pullback of Godement sections with coefficients is natural in a commutative coefficient square. -/
theorem _root_.solution :
    CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map (Normalized.plusCoefficientMap Y u) ≫
      strictPullbackCoefficient f F' a' =
    strictPullbackCoefficient f F a ≫ CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map
      (Normalized.plusCoefficientMap X v) := by
  unfold strictPullbackCoefficient
  rw [← Category.assoc, strictSectionsPullback_naturality]
  simp only [Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp,
    ← Normalized.plusCoefficientMap_comp, ← Normalized.plusCoefficientMap_comp, h]
end WeilConjectures.CurveTrace.Godement
