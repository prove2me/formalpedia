-- Prove2me | solution 1 for PositivityTheory.ThKEst.W.conj_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:50:21.37269+00:00
-- url     : https://prove2.me/submissions/12d77025-f8b7-4dc7-8a1c-6bb56d5474a7

import Mathlib
import Definitions.hex_e7.hex_a9.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ContinuousMixedSymm
import Definitions.hex_19.hex_cb.Def_Development_WeilBound_ThetaLifts_FrameEstimates_RankIffRight
import Definitions.hex_cf.hex_be.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HermitianFormDetNeZero
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.EmbChart (atPlace atPlace_mul_right evFin_atPlace)
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open PositivityTheory.ThKEst.W
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKEst.W
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hn : ∀ x, ‖ψ x‖ = 1) (a : AF F) : (starRingEnd ℂ) (ψ a) = ψ (-a) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (hn a)]
end PositivityTheory.ThKEst.W
