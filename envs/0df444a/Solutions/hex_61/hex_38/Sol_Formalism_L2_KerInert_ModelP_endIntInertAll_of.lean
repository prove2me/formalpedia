-- Prove2me | solution 1 for Formalism.L2.KerInert.ModelP.endIntInertAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:59:15.270567+00:00
-- url     : https://prove2.me/submissions/afd89a69-605c-44e0-bcc2-0f41078bed12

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
import Theorems.hex_a0.hex_e4.Thm_Formalism_L2_KerInert_MC_endInt_varChange
import Theorems.hex_34.hex_b1.Thm_Formalism_L2_KerInert_ModelP_mulBy_g
import Theorems.hex_d7.hex_d1.Thm_Formalism_L2_KerInert_ModelP_coeffIn_g
import Theorems.hex_6b.hex_66.Thm_Formalism_L2_KerInert_ModelP_g_W_eq
import Theorems.hex_5f.hex_55.Thm_Formalism_L2_KerInert_ModelP_vc_pair
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a8.hex_96.Thm_Formalism_L2_Th1_C_Pts_intMv_of_intPS
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_00.hex_8e.Thm_PI_RayBoundIQW_HData_le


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.ModelP
theorem _root_.solution (hE : EndIntInert) (hG : GenusOneWittExists) : EndIntInertAll := by
  intro D p _ cc δ g hA h5 hIn α hα
  obtain ⟨hcurve, hcop, hδ, hLam, hOk⟩ := hA
  obtain ⟨g', hl, hA', hW'⟩ := hG D cc δ hcurve hδ p hcop h5 hIn g.lam
  have hOk' : g'.Ok := hA'.2.2.2.2
  have hL : g.abelian₂ = g'.abelian₂ := hLam.trans hA'.2.2.2.1.symm
  have hα' : α ∈ OKp D g'.lam := by rw [hl]; exact hα
  have h1 := hE D p cc δ g' hA' h5 hIn hW' α hα'
  have hE' : Formalism.L2.Th1.C.EndInt (RB p) (Formalism.L2.Th1.A.logSer g'.W) (Formalism.L2.Th1.A.expSer g'.W) α.1 := by
    unfold Formalism.L2.Th1.C.EndInt
    rw [← mulBy_g g' hOk']
    intro n
    exact h1 (Finsupp.single () n)
  obtain ⟨hu, hui, hr, hs, ht⟩ := vc_pair h5 g g' hOk hOk' hl.symm hL
  have hEg : Formalism.L2.Th1.C.EndInt (RB p) (Formalism.L2.Th1.A.logSer g.W) (Formalism.L2.Th1.A.expSer g.W) α.1 := by
    rw [g_W_eq g g' hl.symm hL]
    exact Formalism.L2.KerInert.MC.endInt_varChange _ (coeffIn_g g' hOk') _ hu.le hui.le hr hs ht _ hE'
  rw [mulBy_g g hOk α.1]
  intro n
  exact Formalism.L2.Th1.C.Pts.intMv_of_intPS hEg n
end Formalism.L2.KerInert.ModelP
