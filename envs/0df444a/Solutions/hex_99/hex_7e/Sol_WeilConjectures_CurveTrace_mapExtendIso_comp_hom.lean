-- Prove2me | solution 1 for WeilConjectures.CurveTrace.mapExtendIso_comp_hom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:42:43.54857+00:00
-- url     : https://prove2.me/submissions/c5cdb05c-ae14-4cfd-9ba1-19d61b422665

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.mapExtendIso_comp_hom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  [HasZeroObject C] [HasZeroObject D] [HasZeroObject E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] (K : CochainComplex C ℕ)

/-- Extension of complexes from $\mathbb N$ to $\mathbb Z$ commutes with composite functors -/
theorem _root_.solution :
    (mapExtendIso (F ⋙ G) K).hom =
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (mapExtendIso F K).hom ≫
        (mapExtendIso G ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K)).hom := by
  ext i : 1
  cases i with
  | ofNat i =>
    simp only [comp_f, Functor.mapHomologicalComplex_map_f, mapExtendIso,
      Hom.isoOfComponents_hom_f, mapExtendComponent, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, Functor.comp_map, Functor.map_comp, Category.assoc]
    simp only [← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id,
      Functor.map_id, Category.comp_id]
    rfl
  | negSucc i =>
    exact ((F ⋙ G).map_isZero (K.isZero_extend_X ComplexShape.embeddingUpNat (.negSucc i)
      (by intro n; simp))).eq_of_src _ _

end WeilConjectures.CurveTrace
end

end
