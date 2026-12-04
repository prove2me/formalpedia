-- Prove2me | solution 1 for GlobalTheory.DsigSize.dsigHC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:52:19.054495+00:00
-- url     : https://prove2.me/submissions/d959f05a-84b4-4ef6-96b2-3f43a385d84a

import Mathlib
import Definitions.hex_00.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFD
import Definitions.hex_32.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeEqHarishChandraOfGap
import Definitions.hex_4f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThrEAddOneLt
import Theorems.hex_30.hex_83.Thm_GlobalTheory_DsigSize_thrE_add_one_lt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_d9.hex_0b.Thm_Formalism_MainNotions_BridgeLemma_szh_gap
import Theorems.hex_44.hex_98.Thm_Formalism_MainNotions_BridgeLemma_szh_hc
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_c6.hex_c8.Thm_GlobalTheory_dsig_eq_fdegHC_of_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.DsigSize
namespace GlobalTheory.DsigSize
theorem _root_.solution : Formalism.L2.SG.Pf.SzHypFD.DsigHC := by
  intro D large₂ C' Cl Cg cb Cu cT CT hT hH hCL τ
  exact GlobalTheory.dsig_eq_fdegHC_of_gap D hT τ _ (Formalism.MainNotions.BridgeLemma.szh_hc hH τ) (Formalism.MainNotions.BridgeLemma.szh_gap hH τ)
    (thrE_add_one_lt hH hCL)
end GlobalTheory.DsigSize
