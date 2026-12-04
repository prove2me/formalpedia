-- Prove2me | solution 1 for GlobalTheory.WeberFixed.weber_homothetic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:23:40.780093+00:00
-- url     : https://prove2.me/submissions/06acbdbf-5dd1-46f6-b85f-f87791ce9d94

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
import Theorems.hex_0f.hex_c4.Thm_GlobalTheory_IsHomothetic_weierstrassP_mul
import Theorems.hex_a1.hex_87.Thm_P2M_GlobalTheory_IsHomothetic_g__eq_8571fef95872
import Theorems.hex_c3.hex_3a.Thm_P2M_GlobalTheory_IsHomothetic_g__eq_dbfeb170147e
import Theorems.hex_f3.hex_12.Thm_P2M_GlobalTheory_g__cube_sub_g__sq_ne_zero_9f5991ca482c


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
namespace GlobalTheory.WeberFixed
theorem _root_.solution {L L' : PeriodPair} {m : ℂ} (hm : m ≠ 0) (h : IsHomothetic m L L') :
    L'.g₂ ^ 3 / (L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2) = L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ∧
      ∀ z, L'.g₂ * L'.g₃ / (L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2) * ℘[L'] (m * z) =
        L.g₂ * L.g₃ / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) * ℘[L] z := by
  have hD := g₂_cube_sub_g₃_sq_ne_zero L
  have e : L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2 = (m ^ 12)⁻¹ * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by
    rw [h.g₂_eq, h.g₃_eq]; field_simp
  refine ⟨?_, fun z => ?_⟩
  · rw [e, h.g₂_eq]; field_simp
  · rw [e, h.g₂_eq, h.g₃_eq, h.weierstrassP_mul]; field_simp
end GlobalTheory.WeberFixed
