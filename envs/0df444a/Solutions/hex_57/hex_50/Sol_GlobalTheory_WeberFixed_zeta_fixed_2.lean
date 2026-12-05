-- Prove2me | solution 2 for GlobalTheory.WeberFixed.zeta_fixed
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:56:36.599782+00:00
-- url     : https://prove2.me/submissions/83638191-2005-426e-b0da-c053241cbcff

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_ef.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmHostRootComplexEqPmSqrt
import Definitions.hex_65.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CyclotomicCharacterEqCmMultiplierNorm
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_4e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmCurveTorsionDefinedOverOfWeberValues
import Definitions.hex_23.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberValuesFiniteAlgebraicPermuted
import Definitions.hex_9c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsMonHomOfMapLattice
import Definitions.hex_3b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FixesRootOfActsTorsion
import Definitions.hex_47.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLatticeCoord
import Theorems.hex_58.hex_04.Thm_GlobalTheory_CurveConjCompare_fixes_root_of_acts_torsion
import Theorems.hex_e6.hex_af.Thm_GlobalTheory_MultiplierNorm_map_zeta_eq_zpow_norm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.WeberFixed
open GlobalTheory.WeierstrassCurve GlobalTheory.UnifCoord GlobalTheory.PeriodicWeierstrass PeriodPair GlobalTheory.CompRat.Weber GlobalTheory.FieldSize
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution (H : Host E) {τ : ℂ ≃+* ℂ} {n : ℕ} (hn : 2 ≤ n) (hτ : FixesCurve H τ n) : τ (zeta n) = zeta n := by
  obtain ⟨C, io, h⟩ := hτ
  simpa using MultiplierNorm.map_zeta_eq_zpow_norm E H C τ (CurveConjCompare.fixes_root_of_acts_torsion hn h) io n (1, 0)
    (by omega) h
