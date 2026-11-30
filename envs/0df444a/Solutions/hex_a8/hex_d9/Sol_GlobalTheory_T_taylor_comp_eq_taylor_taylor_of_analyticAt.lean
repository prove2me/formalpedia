-- Prove2me | solution 1 for GlobalTheory.T.taylor_comp_eq_taylor_taylor_of_analyticAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:35:28.030173+00:00
-- url     : https://prove2.me/submissions/53562559-8f6a-4a2a-bff7-82c3e8c29346

import Mathlib
import Definitions.hex_84.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorCompChain
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_02.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConstantCoeffDpolyOfAdditiveTaylorPts
import Definitions.hex_04.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorCompChainStatement
import Theorems.hex_00.hex_52.Thm_GlobalTheory_PeriodFamily_taylor_comp_chain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {I : Type} [Fintype I] [DecidableEq I] {D : Type} [CommRing D] [Algebra ℂ D] (N : ℕ) (t : I → D), (∀ s : Fin (N + 1) → I, ∏ a, t (s a) = 0) → ∀ {K : Type} [Fintype K] [DecidableEq K] (Φ : (I → ℂ) → K → ℂ) (h : (K → ℂ) → ℂ), AnalyticAt ℂ Φ 0 → Φ 0 = 0 → AnalyticAt ℂ h 0 → GlobalTheory.PeriodFamily.taylor N t (fun z ↦ h (Φ z)) = GlobalTheory.PeriodFamily.taylor N (fun k ↦ GlobalTheory.PeriodFamily.taylor N t fun z ↦ Φ z k) h := by
  first | exact @GlobalTheory.PeriodFamily.taylor_comp_chain | exact GlobalTheory.PeriodFamily.taylor_comp_chain | (intros; apply GlobalTheory.PeriodFamily.taylor_comp_chain <;> assumption)
end _root_.GlobalTheory.T
