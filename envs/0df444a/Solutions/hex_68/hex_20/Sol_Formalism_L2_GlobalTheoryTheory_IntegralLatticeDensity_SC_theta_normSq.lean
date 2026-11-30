-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SC.theta_normSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T10:19:29.581585+00:00
-- url     : https://prove2.me/submissions/6db0980b-ad13-4fd3-a38c-ecc075d94790

import Mathlib
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_f7.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlockFirstBlockEmb
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Theorems.hex_b0.hex_05.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SC_theta_re
import Theorems.hex_0a.hex_17.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SC_theta_im
import Theorems.hex_78.hex_a2.Thm_Formalism_L2_Th1_F_Cm1_theta_im
import Theorems.hex_ff.hex_dd.Thm_Formalism_L2_Th1_F_Cm1_theta_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SC
open Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmTheta thetaZeroCharacter semiChar herm)
variable (L : PeriodPair) (d : ℕ)
local notation "EE" => Formalism.L2.Th1.F.altE L
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SC
theorem _root_.solution : Complex.normSq (cmTheta 1 d) = (1 + (d : ℝ)) / 4 := by
  rw [Complex.normSq_apply, theta_re, theta_im]
  have h := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) d)
  linear_combination h / 4
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SC
