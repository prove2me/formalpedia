-- Prove2me | solution 1 for GlobalTheory.CovHt.BudgetPf.ell_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:48:04.16624+00:00
-- url     : https://prove2.me/submissions/b74eeb2f-594a-42fd-8861-e9b85254e363

import Mathlib
import Definitions.hex_b0.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BudgetAt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_a0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivPredLeReal
import Definitions.hex_4a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDivisionL1Bound
import Definitions.hex_1d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDividedSlopeWeightsBaseHeight
import Definitions.hex_66.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpreadLeAt
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicValNatMulLogLeLog
import Definitions.hex_98.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDivPredMemOfPrime
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BudgetOfSizeAndWeight
import Theorems.hex_ef.hex_38.Thm_GlobalTheory_CovHt_BudgetPf_log_rd
import Theorems.hex_8a.hex_06.Thm_Formalism_FourierDecayAlt_P_A6x7_big
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_de.hex_8e.Thm_Formalism_HC_Der_Rd_log_rd
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_f1.hex_a7.Thm_GlobalTheory_ZH_ClosLift_big
import Theorems.hex_6c.hex_98.Thm_GlobalTheory_ZH_TestMap_big
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_ZH_TorsCrd_big
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.CovHt
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.BudgetPf
namespace GlobalTheory.CovHt.BudgetPf
theorem _root_.solution {D : D7} {L : SizeData₂ D} {PP A M : ℝ} (h : HostNum D L PP A M) (Del h0 : ℕ)
    (ho : |(Formalism.L2.DIV.ofRecord D L Del h0).logOm| ≤ 3 * L.sc.L) : 0 ≤ ell D ∧ ell D ≤ 9 * L.sc.L := by
  obtain ⟨r0, r1⟩ := log_rd h
  refine ⟨add_nonneg r0 (abs_nonneg _), ?_⟩
  have hL := h.big.2.1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrd : 0 < D.host.rdE := Real.rpow_pos_of_pos (abs_pos.2 (by exact_mod_cast discr_ne_zero D.host.E)) _
  have hom : (Formalism.L2.DIV.ofRecord D L Del h0).logOm =
      Real.eulerMascheroniConstant + (Real.log (2 * Real.pi) - Real.log D.host.rdE) - dlogL D 1 := by
    show Real.eulerMascheroniConstant + Real.log (Real.pi / (D.host.rdE / 2)) - dlogL D 1 = _
    rw [div_div_eq_mul_div, Real.log_div (by positivity) hrd.ne', mul_comm Real.pi]
  have g0 := Real.one_half_lt_eulerMascheroniConstant
  have g1 := Real.eulerMascheroniConstant_lt_two_thirds
  have p0 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have p1 : Real.log (2 * Real.pi) ≤ 7 := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 2 * Real.pi by positivity), Real.pi_lt_four]
  rw [hom, abs_le] at ho
  have : |dlogL D 1| ≤ 7 * L.sc.L := by
    rw [abs_le]; constructor <;> linarith [ho.1, ho.2]
  unfold ell
  linarith
end GlobalTheory.CovHt.BudgetPf
