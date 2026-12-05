-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.sc_map_liftCycles_homologypi
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:49.776715+00:00
-- url     : https://prove2.me/submissions/00087b78-6487-4569-a568-c3a12fd18d42

import Mathlib
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.sc_map_liftCycles_homologypi`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Pi

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (G : C ⥤ D)
  [G.Additive] [G.PreservesHomology]

/-- Exact functors and cycles of a short complex -/
theorem _root_.solution (S : ShortComplex C) {A : C} (k : A ⟶ S.X₂)
    (hk : k ≫ S.g = 0) :
    G.map (S.liftCycles k hk ≫ S.homologyπ) ≫ (S.mapHomologyIso G).inv =
      (S.map G).liftCycles (G.map k) (by
        rw [ShortComplex.map_g, ← G.map_comp, hk, G.map_zero]) ≫ (S.map G).homologyπ := by
  rw [Iso.comp_inv_eq, ShortComplex.LeftHomologyData.mapHomologyIso_eq S.leftHomologyData G]
  set hl := S.leftHomologyData
  have e1 : S.liftCycles k hk ≫ S.homologyπ = hl.liftK k hk ≫ hl.π ≫ hl.homologyIso.inv := by
    rw [ShortComplex.LeftHomologyData.π_comp_homologyIso_inv, ← Category.assoc]
    congr 1
    rw [← cancel_mono S.iCycles, Category.assoc,
      ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles,
      ShortComplex.LeftHomologyData.liftK_i, ShortComplex.liftCycles_i]
  have e2 : (S.map G).liftCycles (G.map k) (by
        rw [ShortComplex.map_g, ← G.map_comp, hk, G.map_zero]) ≫ (S.map G).homologyπ ≫
        (hl.map G).homologyIso.hom = G.map (hl.liftK k hk) ≫ G.map hl.π := by
    rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom, ← Category.assoc]
    congr 1
    rw [← cancel_mono (hl.map G).i, Category.assoc,
      ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i, ShortComplex.liftCycles_i,
      ShortComplex.LeftHomologyData.map_i, ← G.map_comp, ShortComplex.LeftHomologyData.liftK_i]
  rw [e1, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  erw [reassoc_of% e2]
  simp only [Functor.map_comp]

end Pi

section Square

end Square

end WeilConjectures.TraceFormula.Proj
end

end
