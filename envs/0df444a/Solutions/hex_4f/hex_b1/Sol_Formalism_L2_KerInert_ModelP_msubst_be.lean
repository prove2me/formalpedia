-- Prove2me | solution 1 for Formalism.L2.KerInert.ModelP.msubst_be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:18:08.807497+00:00
-- url     : https://prove2.me/submissions/faccc2b9-f4f9-4cc9-98e2-1738697e3cce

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
import Theorems.hex_64.hex_4c.Thm_Formalism_L2_KerInert_ModelP_add_cc
import Theorems.hex_0c.hex_b7.Thm_Formalism_L2_KerInert_ModelP_msubst_phAt
import Theorems.hex_77.hex_0b.Thm_Formalism_L2_KerInert_ModelP_msubst_add
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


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
variable {σ κ : Type} [Finite σ] (s : σ → MvPowerSeries κ ℂ_[p]) (hs : ∀ i, MvPowerSeries.constantCoeff (s i) = 0)
include hs
namespace Formalism.L2.KerInert.ModelP
theorem _root_.solution (g : G1 p) (hOk : g.Ok) {a b : MvPowerSeries σ ℂ_[p]} (ha : MvPowerSeries.constantCoeff a = 0)
    (hb : MvPowerSeries.constantCoeff b = 0) :
    MvPowerSeries.subst s (g.be a b) = g.be (MvPowerSeries.subst s a) (MvPowerSeries.subst s b) := by
  have hS : MvPowerSeries.HasSubst s := MvPowerSeries.hasSubst_of_constantCoeff_zero hs
  unfold G1.be
  rw [← MvPowerSeries.coe_substAlgHom hS, map_sub, map_sub, MvPowerSeries.coe_substAlgHom hS,
    msubst_phAt s hs g hOk (add_cc g hOk ha hb), msubst_phAt s hs g hOk ha, msubst_phAt s hs g hOk hb,
    msubst_add s hs g hOk ha hb]
end Formalism.L2.KerInert.ModelP
