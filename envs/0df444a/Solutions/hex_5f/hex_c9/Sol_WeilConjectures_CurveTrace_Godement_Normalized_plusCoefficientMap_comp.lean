-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Godement.Normalized.plusCoefficientMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T17:02:21.330807+00:00
-- url     : https://prove2.me/submissions/fd198f85-3ecf-44b7-91e2-9efaee4217ce

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Godement.Normalized.plusCoefficientMap_comp`

Elementary (functoriality of the Godement resolution in the coefficient sheaf); no published statement was used. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section
open CategoryTheory HomologicalComplex AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.Godement.Normalized
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) {A B C : SmallEtaleAbelianSheaf X} (a : A ⟶ B) (b : B ⟶ C)
/-- The map of normalized Godement resolutions induced by a composite is the composite of the induced maps. -/
theorem _root_.solution : plusCoefficientMap X (a ≫ b) =
    plusCoefficientMap X a ≫ plusCoefficientMap X b := by
  apply ObjectProperty.hom_ext
  change extendMap ((complexFunctor X).map (a ≫ b)) ComplexShape.embeddingUpNat =
    extendMap ((complexFunctor X).map a) ComplexShape.embeddingUpNat ≫
      extendMap ((complexFunctor X).map b) ComplexShape.embeddingUpNat
  rw [Functor.map_comp, extendMap_comp]
end WeilConjectures.CurveTrace.Godement.Normalized
