-- Prove2me | solution 2 for GlobalTheory.HTSummand.Corep.mat_sand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:31:47.792799+00:00
-- url     : https://prove2.me/submissions/ecbd3642-195f-4f91-bf3b-fb9dc4479643

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorModOfTmul
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenCoordinatesIdempotentRangeQuotientStatement
import Definitions.hex_9c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSigmaStableSummandFromLiftedEigenCoordsStatement
import Definitions.hex_9b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoritaSpreadStableSummandLieDecompositionStatement
import Definitions.hex_e3.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixActionOfPadicOrderSplittingStatement
import Definitions.hex_c0.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieConditionSummandResidueCharP
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar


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
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
open IsLocalRing
namespace GlobalTheory.HTSummand.Corep
theorem _root_.solution (n : ℕ) (α : Type) [CommRing α] (i j z : Fin n) (M : Matrix (Fin n) (Fin n) α) :
    Matrix.single z i 1 * M * Matrix.single j z 1 = Matrix.scalar _ (M i j) * Matrix.single z z 1 := by
  rw [Matrix.single_mul_mul_single, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, Matrix.smul_single,
    smul_eq_mul, _root_.mul_one, _root_.mul_one, _root_.one_mul]
end GlobalTheory.HTSummand.Corep
