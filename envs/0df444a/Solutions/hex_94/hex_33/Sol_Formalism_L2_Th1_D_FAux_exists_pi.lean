-- Prove2me | solution 1 for Formalism.L2.Th1.D.FAux.exists_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:01:35.4808+00:00
-- url     : https://prove2.me/submissions/d6898ff3-c7b7-46e6-b703-f3a4e348522d

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_d3.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementF
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le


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
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension cW wpNum wpDen uSer)
open Formalism.L2.Th1.D.FAux
variable (l : ℕ) [hl : Fact l.Prime]
namespace Formalism.L2.Th1.D.FAux
theorem _root_.solution : ∃ ϖ : ℂ_[l], ϖ ^ (l ^ 2 - 1) = (l : ℂ_[l]) := by
  have h1 : 1 < l ^ 2 := by have := hl.out.two_le; nlinarith
  exact IsAlgClosed.exists_pow_nat_eq _ (by omega)
end Formalism.L2.Th1.D.FAux
