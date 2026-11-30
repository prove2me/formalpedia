-- Prove2me | solution 1 for GlobalTheory.DepthLow.exists_least_exponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:24:14.049988+00:00
-- url     : https://prove2.me/submissions/df217ef4-a39e-4320-bdfd-8b008e8f6ec0

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_b4.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_EqZeroOfVecMulTmat
import Definitions.hex_7c.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtBasisMapGood
import Definitions.hex_c7.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CauchyBinet
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_aa.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TypicalBasisCoordinates
import Definitions.hex_71.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBasisChangeInvariaStatement
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthIntegralCoordinatesStatement
import Definitions.hex_a0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeFormalGroupDeterminantPowDepthOfRadiiStatement
import Definitions.hex_66.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerContentValuationDetPowBoundsStatement
import Definitions.hex_df.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowAStatement
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
import Definitions.hex_92.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowCountAllBoundsStatement
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasis
import Definitions.hex_f1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypicalCurvesTangentAndBases
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowEqZeroOfDegreeLt
import Definitions.hex_f8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDepthLowerBoundSaturatedEvenType
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthLow
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}
namespace GlobalTheory.DepthLow
theorem _root_.solution {p c : ℕ} (hp : 3 ≤ p) :
    ∃ K : ℕ, c ≤ p ^ (2 * K + 1) ∧ (K = 0 ∨ p ^ (2 * K - 1) < c) := by
  classical
  have hex : ∃ K : ℕ, c ≤ p ^ (2 * K + 1) :=
    ⟨c, le_trans (Nat.lt_pow_self (by omega : 1 < p)).le
      (Nat.pow_le_pow_right (by omega) (by omega))⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · exact Or.inl h0
  · right
    have h1 := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show 2 * (Nat.find hex - 1) + 1 = 2 * Nat.find hex - 1 by omega] at h1
    exact not_le.1 h1
end GlobalTheory.DepthLow
