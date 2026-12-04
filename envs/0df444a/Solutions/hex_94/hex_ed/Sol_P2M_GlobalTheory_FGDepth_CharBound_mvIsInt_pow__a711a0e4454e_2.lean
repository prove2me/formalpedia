-- Prove2me | solution 2 for P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_pow__a711a0e4454e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:38:29.941998+00:00
-- url     : https://prove2.me/submissions/85e2c8ba-176e-48cd-aa39-c125b0d3c91a

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntProdRename
import Theorems.hex_e6.hex_a2.Thm_P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_mul__928d570806b8
import Theorems.hex_d3.hex_8a.Thm_P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_one__2a37037ac0ef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.CharBound
noncomputable section
variable {C : Type} [Field C]
namespace GlobalTheory.FGDepth.CharBound
theorem _root_.solution {v : AddValuation C (WithTop ℝ)} {σ : Type} {F : MvPowerSeries σ C}
    (hF : MvIsInt v F) (n : ℕ) : MvIsInt v (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact mvIsInt_one'
  | succ n ih => rw [pow_succ]; exact mvIsInt_mul' ih hF
end GlobalTheory.FGDepth.CharBound
