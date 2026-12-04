-- Prove2me | solution 1 for GlobalTheory.ThetaSplit.pt_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:29:11.436838+00:00
-- url     : https://prove2.me/submissions/0d2e4500-1716-4bc3-ac70-db1ee215f4fd

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_66.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaPointsIntegralNormConjugateLawsStatement
import Definitions.hex_c0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_CoeffSubstInvMemOfTwoLeOrder
import Definitions.hex_dd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaValuesVanishAtOddSplitPrime
import Theorems.hex_f4.hex_68.Thm_GlobalTheory_ThetaSplit_const_l
import Theorems.hex_e7.hex_e7.Thm_GlobalTheory_ThetaSplit_ex_l
import Theorems.hex_cc.hex_02.Thm_GlobalTheory_CMEndo_const_l
import Theorems.hex_fa.hex_e6.Thm_GlobalTheory_CMEndo_ex_l
import Theorems.hex_a5.hex_68.Thm_GlobalTheory_SerTransport_const_l
import Theorems.hex_e3.hex_e0.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_ex_l
import Theorems.hex_94.hex_24.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_ex_l


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaSplit
variable {p : ℕ} [Fact p.Prime] (g : GL3Theta.G1 p) {σ : Type*}
namespace GlobalTheory.ThetaSplit
theorem _root_.solution (h : g.Ok) {a : MvPowerSeries σ ℂ_[p]} (ha : MvPowerSeries.constantCoeff a = 0) :
    g.pt (g.lg a) = a := by
  have ha' := PowerSeries.HasSubst.of_constantCoeff_zero ha
  rw [GL3Theta.G1.pt, GL3Theta.G1.lg, ← PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero' (const_l g)) ha', ex_l g h, PowerSeries.subst_X ha']
end GlobalTheory.ThetaSplit
