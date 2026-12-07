-- Prove2me | solution 1 for GlobalTheory.T.witt_change_basis_unitary_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:55:07.513146+00:00
-- url     : https://prove2.me/submissions/2804b28a-f9a2-4a25-8298-0a5d0c755fa3

import Mathlib
import Definitions.hex_34.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittChangeBasisUnitaryIso
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittChangeBasisUnitaryIsoStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_3a.hex_a6.Thm_GlobalTheory_SWLinkChart_exists_isChartW
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (n : ℕ) (J₂ : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E) (T : GL (Fin (n + n)) D.host.E), T.1ᵀ * J₂ * T.1.map D.sp.cm.sig = GlobalTheory.StdUnn.Jst D n → ∃ κ : UD D J₂ ≃* GlobalTheory.StdUnn.G D n, IsChartW T κ := by
  first | exact @GlobalTheory.SWLinkChart.exists_isChartW | exact GlobalTheory.SWLinkChart.exists_isChartW | (intros; apply GlobalTheory.SWLinkChart.exists_isChartW <;> assumption)
end _root_.GlobalTheory.T
