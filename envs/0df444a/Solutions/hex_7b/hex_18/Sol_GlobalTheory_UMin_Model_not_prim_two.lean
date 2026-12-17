-- Prove2me | solution 1 for GlobalTheory.UMin.Model.not_prim_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:12:59.011665+00:00
-- url     : https://prove2.me/submissions/e03a68ea-80fa-4a47-a482-4803f6230773

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_0d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeneratorThetaPointNormalisedThetaConstant
import Definitions.hex_18.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeneratorThetaConstantsOverAlgClosedExtens
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_b3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionPointsFieldExtension
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGrpObjPolarised
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_e8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomExtOfSecCoord
import Definitions.hex_52.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymAtOfThList
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.Ex.OneGen GlobalTheory.ThetaPtMove
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UMin GlobalTheory.UMin.Model
namespace GlobalTheory.UMin.Model
theorem _root_.solution : ¬ Prim (Int.castRingHom ℚ) ![(2 : ℚ)] := by
  rintro ⟨-, a, -, h⟩
  fin_cases a
  have : IsIntegral ℤ ((2 : ℚ)⁻¹) := h
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  have h2 : (2 * y : ℚ) = 1 := by rw [show (y : ℚ) = 2⁻¹ from hy]; norm_num
  have : 2 * y = 1 := by exact_mod_cast h2
  omega
end GlobalTheory.UMin.Model
