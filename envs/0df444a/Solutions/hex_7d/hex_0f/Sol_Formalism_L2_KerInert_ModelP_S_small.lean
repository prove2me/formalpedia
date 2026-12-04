-- Prove2me | solution 1 for Formalism.L2.KerInert.ModelP.S_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:41:34.465949+00:00
-- url     : https://prove2.me/submissions/62f44faf-7606-45dc-9b98-fc4e2758bbc9

import Mathlib
import Definitions.hex_d6.hex_2d.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementModel
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_b1.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Points
import Definitions.hex_2a.hex_6e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveEndoAll
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_12.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FormalGroupLawFirstHalfHolds
import Definitions.hex_b3.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupCommon_ExpLog
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneWittExistsOf
import Theorems.hex_25.hex_8b.Thm_Formalism_L2_KerInert_ModelP_integral_psubst
import Theorems.hex_38.hex_ef.Thm_P2M_PI_FglShared_expMv_subst__fa51dcff15ff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ModelP
open NumberField Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.L2.Th1.A
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.ModelP
theorem _root_.solution {σ : Type} {y : MvPowerSeries σ ℂ_[p]} (hy0 : MvPowerSeries.constantCoeff y = 0) (hyI : IntegralMv y)
    {h : PowerSeries ℂ_[p]} (hh0 : constantCoeff h = 0) (hhI : IntegralMv (expMv (h : MvPowerSeries Unit ℂ_[p]))) :
    Simeq (PowerSeries.subst y h) 0 := by
  refine ⟨?_, ?_⟩
  · rw [sub_zero]; exact PowerSeries.constantCoeff_subst_eq_zero hy0 _ hh0
  · rw [sub_zero]
    show IntegralMv (PI.FglPhSplit.expMv (PowerSeries.subst y h))
    rw [PI.FglShared.expMv_subst' hy0 hh0]
    exact integral_psubst hy0 hyI hhI
end Formalism.L2.KerInert.ModelP
