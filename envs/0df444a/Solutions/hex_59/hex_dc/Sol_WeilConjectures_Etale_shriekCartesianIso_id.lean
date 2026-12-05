-- Prove2me | solution 1 for WeilConjectures.Etale.shriekCartesianIso_id
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:09:00.987898+00:00
-- url     : https://prove2.me/submissions/67a5067d-f67e-461a-a3b8-b8b1d00222c8

import Mathlib
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Theorems.hex_0e.hex_be.Thm_WeilConjectures_Etale_TraceFlat_shriekCartesian_counit
import Theorems.hex_ec.hex_bb.Thm_WeilConjectures_Etale_restrCartesianMate_id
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
# Solution of `WeilConjectures.Etale.shriekCartesianIso_id`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback

theorem shriekIdIso_hom_counit (X : Scheme.{0}) (B : SmallEtaleAbelianSheaf X) :
    (shriekIdIso X).hom.app B =
      (shriek (𝟙 X)).map ((restrIdIso X).inv.app B) ≫ (shriekAdj (𝟙 X)).counit.app B := by
  let A := shriekAdj (𝟙 X)
  let C := Adjunction.id.ofNatIsoRight (restrIdIso X).symm
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app A C B
  have hC : C.unit.app B = (restrIdIso X).inv.app B := by
    exact (TraceFormula.Glue.unit_ofNatIsoRight_app Adjunction.id (restrIdIso X).symm B).trans
      (Category.id_comp _)
  rw [hC] at h
  exact ((A.homEquiv B B).symm_apply_apply _).symm.trans
    ((congrArg (A.homEquiv B B).symm h).trans (A.homEquiv_counit B B _))

end WeilConjectures.Etale.TraceFlat
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
open WeilConjectures.Etale.TraceFlat (shriekCartesian_counit shriekIdIso_hom_counit)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

local notation "PB" => smallEtalePullback

section Faisceaux

variable {X Y X' : Scheme.{0}}

/-- Base change of $j_!$ for the identity square is normalized on sheaves -/
theorem _root_.solution (vX : X' ⟶ X) (h : IsPullback vX (𝟙 X') (𝟙 X) vX)
    (F : SmallEtaleAbelianSheaf X) :
    (shriekCartesianIso (𝟙 X) vX vX (𝟙 X') h).hom.app F ≫
        (shriekIdIso X').hom.app ((PB vX).obj F) =
      (PB vX).map ((shriekIdIso X).hom.app F) := by
  rw [shriekIdIso_hom_counit, shriekIdIso_hom_counit, Functor.map_comp,
    ← shriekCartesian_counit (𝟙 X) vX vX (𝟙 X') h F]
  have n := (shriekCartesianIso (𝟙 X) vX vX (𝟙 X') h).hom.naturality ((restrIdIso X).inv.app F)
  simp only [Functor.comp_map] at n
  rw [reassoc_of% n, ← Functor.map_comp_assoc, restrCartesianMate_id]

end Faisceaux

end WeilConjectures.Etale
end

end
