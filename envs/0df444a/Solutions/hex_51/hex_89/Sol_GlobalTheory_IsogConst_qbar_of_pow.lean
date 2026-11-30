-- Prove2me | solution 1 for GlobalTheory.IsogConst.qbar_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:31:05.981132+00:00
-- url     : https://prove2.me/submissions/2a555b54-e7d8-4bba-892d-082c3d56fffa

import Mathlib
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_d8.hex_50.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_HasSecondLogDeriv
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_28.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicIsogenyConstantOfIsogenyFormula
import Theorems.hex_c7.hex_25.Thm_GlobalTheory_IsogConst_qbar_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsogConst
namespace GlobalTheory.IsogConst
theorem _root_.solution {x : ℂ} {n : ℕ} (hn : 0 < n) (h : x ^ n ∈ Formalism.MainNotions.TaylorLogMetric.Qbar) : x ∈ Formalism.MainNotions.TaylorLogMetric.Qbar :=
  (qbar_iff x).2 (IsAlgebraic.of_pow hn ((qbar_iff _).1 h))
end GlobalTheory.IsogConst
