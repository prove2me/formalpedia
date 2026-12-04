-- Prove2me | solution 1 for GlobalTheory.CuspGeo.TrReal.pair_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:21:04.204656+00:00
-- url     : https://prove2.me/submissions/6556da1d-2a66-41e2-99e9-eb27b15f8657

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_ea.hex_32.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LogNormEstimates
import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
import Definitions.hex_8a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TraceFormRealCoordinatesIntegralGram
import Theorems.hex_ba.hex_4f.Thm_GlobalTheory_CuspGeo_TrReal_hform_eq_hf
import Theorems.hex_42.hex_31.Thm_CompanionTheory_D_gk_RF_PE_hf_uMat
import Theorems.hex_91.hex_06.Thm_CompanionTheory_D_gk_RF_PE_trace_eq
import Theorems.hex_73.hex_9a.Thm_CompanionTheory_D_gk_RF_hf_atV_atV
import Theorems.hex_2e.hex_f8.Thm_CompanionTheory_D_gk_RF_phi_star
import Theorems.hex_b5.hex_b5.Thm_Formalism_FourierDecayAlt_P_S6x3_trace_eq
import Theorems.hex_2e.hex_31.Thm_Formalism_HermitianLatticeCounting_P_S4aux_trace_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspGeo GlobalTheory.CuspGeo.TrReal
variable (I : AutInst)
namespace GlobalTheory.CuspGeo.TrReal
theorem _root_.solution (y : I.Ginf) (u u' : Fin I.n → I.E) :
    2 * ∑ v, ∑ i, (star (vec I y u v i) * signMap I (vec I y u') v i).re = (trForm I u u' : ℝ) := by
  rw [trForm, CompanionTheory.D.gk.RF.PE.trace_eq I (fun v a => CompanionTheory.D.gk.RF.phi_star I v a), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Complex.re_sum, hform_eq_hf, ← CompanionTheory.D.gk.RF.hf_atV_atV, ← CompanionTheory.D.gk.RF.PE.hf_uMat (y v)⁻¹]
  rfl
end GlobalTheory.CuspGeo.TrReal
