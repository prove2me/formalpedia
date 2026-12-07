-- Prove2me | solution 1 for WeilConjectures.Homological.topKappa_naturality
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:25.543048+00:00
-- url     : https://prove2.me/submissions/063d8601-c8a6-4184-a938-5f0090e5fc4b

import Mathlib
import Theorems.hex_0d.hex_60.Thm_WeilConjectures_Homological_homology_injective_isLE
import Theorems.hex_ce.hex_79.Thm_WeilConjectures_Homological_topKappa_homology
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.topKappa_naturality`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
open WeilConjectures.PoincareDuality.TraceFK (topTruncationNatIso)

namespace WeilConjectures.Homological

section ShortComplexSingle

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]


end ShortComplexSingle

section DerivedSingle

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]


end DerivedSingle

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology

variable {D : Type*} [Category* D]

/-- Naturality of the top truncation across diagrams -/
theorem _root_.solution {D' : Type*} [Category* D'] (L : D ⥤ DerivedCategory.Plus A)
    (L' : D' ⥤ DerivedCategory.Plus A) (e : ℤ) [∀ x, (L.obj x).IsLE e] [∀ x, (L'.obj x).IsLE e]
    (x : D) (x' : D') (f : L.obj x ⟶ L'.obj x') :
    ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app (L.obj x) ≫ (topTruncationNatIso L e).hom.app x) ≫
        (DerivedCategory.Plus.singleFunctor A e).map ((DerivedCategory.Plus.homologyFunctor A e).map f) =
      f ≫ (DerivedCategory.Plus.TStructure.t.truncGEπ e).app (L'.obj x') ≫
        (topTruncationNatIso L' e).hom.app x' := by
  have : ((𝟭 (DerivedCategory.Plus A)).obj (L.obj x)).IsLE e := inferInstanceAs ((L.obj x).IsLE e)
  apply homology_injective_isLE e
  refine (cancel_mono ((sH e : _ ≅ 𝟭 A).hom.app
    ((DerivedCategory.Plus.homologyFunctor A e).obj (L'.obj x')))).1 ?_
  have hn := (sH e : _ ≅ 𝟭 A).hom.naturality ((DerivedCategory.Plus.homologyFunctor A e).map f)
  simp only [Functor.comp_map, Functor.id_map] at hn
  rw [Functor.map_comp, Category.assoc]
  erw [hn, reassoc_of% (topKappa_homology L e x)]
  rw [Functor.map_comp, Category.assoc, topKappa_homology L' e x']
  exact (Category.comp_id _).symm

end Plus

end WeilConjectures.Homological
end

end
