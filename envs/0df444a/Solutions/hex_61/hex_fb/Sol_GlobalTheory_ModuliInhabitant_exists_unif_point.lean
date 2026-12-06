-- Prove2me | solution 1 for GlobalTheory.ModuliInhabitant.exists_unif_point
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:02:55.161249+00:00
-- url     : https://prove2.me/submissions/0c7d74cb-ccab-470b-b45a-f10a46b9e616

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsPrimitiveRootArcRoot
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TypeFnPeriodExistModuliNonempty
import Definitions.hex_e9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModuliConsequenceOfAbelianSchemeLaws
import Definitions.hex_8a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevelStatement
import Definitions.hex_5f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliNonemptyPositiveDim
import Theorems.hex_6f.hex_5f.Thm_GlobalTheory_ModuliInhabitant_exists_not_mem_of_discrete
import Theorems.hex_6d.hex_0b.Thm_GlobalTheory_ModuliInhabitant_half_finrank_pos
import Theorems.hex_48.hex_ab.Thm_GlobalTheory_PeriodExists_typeFn_period_exist
import Theorems.hex_e2.hex_f9.Thm_GlobalTheory_T_exists_moduli_scheme_polarized_abelian_level
import Theorems.hex_bf.hex_63.Thm_GlobalTheory_closing_of_abelianSchemeLaws
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.ModuliInhabitant
theorem solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H)
    (hr : 1 ≤ D.p + D.q) (l : Level H) :
    ∃ (Xo : Moduli D l) (g : ℕ) (ty : Fin g → (E →+* ℂ)), 0 < g ∧ IsTypeFn H D.p D.q ty ∧
      Nonempty (FamilyUnif Xo (KA l).val.toRingHom ty) ∧
      ∃ (y : Sp ℂ ⟶ Xo.X), y ≫ Xo.s = spMap (KA l).val.toRingHom ∧ ∃ x : Over.mk y ⟶ Xo.univ.t.G, x ≠ 1 := by
  obtain ⟨Xo⟩ := GlobalTheory.T.exists_moduli_scheme_polarized_abelian_level E H D l hr
  obtain ⟨⟨g, ty, h⟩, h2, -⟩ := GlobalTheory.PeriodExists.typeFn_period_exist E H D
  have hg : 0 < g := by
    rw [(h2 g ty h).1]
    exact Nat.mul_pos (half_finrank_pos E) hr
  obtain ⟨U⟩ := GlobalTheory.closing_of_abelianSchemeLaws E H D l Xo (KA l).val.toRingHom g ty hr rfl h
  let i : Fin U.n := ⟨0, U.n_pos⟩
  obtain ⟨-, P, hP⟩ := (GlobalTheory.PeriodExists.typeFn_period_exist E H (U.Di i)).2.1 g ty
    (by rw [(U.sig i).1, (U.sig i).2]; exact h)
  haveI := hP.2.2.1
  obtain ⟨z, hz⟩ := exists_not_mem_of_discrete hg P.range
  exact ⟨Xo, g, ty, hg, h, ⟨U⟩, U.u i P, U.over_σ i P hP, U.ex i P z, fun hx => hz ((U.ex_ker i P hP z).1 hx)⟩
