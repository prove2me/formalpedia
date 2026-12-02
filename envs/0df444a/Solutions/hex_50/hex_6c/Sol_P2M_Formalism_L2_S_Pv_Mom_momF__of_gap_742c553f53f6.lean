-- Prove2me | solution 1 for P2M_Formalism_L2_S_Pv_Mom_momF__of_gap_742c553f53f6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:56:54.385941+00:00
-- url     : https://prove2.me/submissions/3b225ba6-2e25-4b97-875c-09a4f2491898

import Definitions.hex_d2.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomFinal
import Definitions.hex_00.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_d5.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchur
import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
import Theorems.hex_dc.hex_fe.Thm_P2M_Formalism_L2_S_Pv_Mom_besselSchurF__of_gap_98bc08f4c885
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_6e.hex_61.Thm_P2M_Formalism_L2_S_Pv_Mom_momF__a498c872a2cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.CayleySignature
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.S.Pv.Mom
theorem _root_.solution (hI : Formalism.FourierDecayAlt.ThreeDimData.Inputs) (hAt : Formalism.FourierDecayAlt.ThreeDimData.AtFormAdmOne)
    (hBP : Formalism.L2.SG.BesselSplit.BesselBranching) (hPC : Formalism.L2.SG.BesselSplit.PeriodCont)
    (hSI : Formalism.L2.SG.BesselSplit.SmoothIrred) (hM1 : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne)
    {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cg cb Cu cT CT C0 : ℝ) (hT : ParamTieGF Fm Cg cb Cu cT CT C0) :
    Formalism.MainNotions.S.Pv.Mom.MomF' Fm Cg cb Cu cT CT C0 :=
  momF' Fm Cg cb Cu cT CT C0 (besselSchurF'_of_gap hI hAt hBP hPC hSI Fm Cg cb Cu cT CT C0 hT) hM1
end Formalism.L2.S.Pv.Mom
