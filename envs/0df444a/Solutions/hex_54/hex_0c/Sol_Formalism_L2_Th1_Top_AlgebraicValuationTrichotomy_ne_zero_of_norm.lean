-- Prove2me | solution 1 for Formalism.L2.Th1.Top.AlgebraicValuationTrichotomy.ne_zero_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:37:53.546053+00:00
-- url     : https://prove2.me/submissions/e81f1a8c-8525-403e-a163-c6e846c9bdfe

import Definitions.hex_a3.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_UniformGaussModelConditionEquivalent
import Definitions.hex_b7.hex_be.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThetaAdditiveHomogeneousHomothety
import Definitions.hex_f1.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OrthogonalShapeOneLetter
import Definitions.hex_d3.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_FourthPowerStandardLattice
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_4a.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThetaKappaShapeOfTransferIntegrality
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual Th alphaQ kernel4
  LocalStandard KappaExists TransInt)
open Formalism.L2.Th1.Top.AlgebraicValuationTrichotomy
namespace Formalism.L2.Th1.Top.AlgebraicValuationTrichotomy
theorem _root_.solution {l : ℕ} [Fact l.Prime] {ε : MaximalUnramifiedExtension l} (hε : ‖ε‖ = 1) : (ε : ℂ_[l]) ≠ 0 := by
  intro h
  have h0 : ‖ε‖ = 0 := by
    rw [show ‖ε‖ = ‖(ε : ℂ_[l])‖ from rfl, h, norm_zero]
  rw [hε] at h0
  exact one_ne_zero h0
end Formalism.L2.Th1.Top.AlgebraicValuationTrichotomy
