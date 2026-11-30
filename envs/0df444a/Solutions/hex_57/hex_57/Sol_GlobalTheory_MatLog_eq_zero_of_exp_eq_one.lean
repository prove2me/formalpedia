-- Prove2me | solution 1 for GlobalTheory.MatLog.eq_zero_of_exp_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:36:51.697048+00:00
-- url     : https://prove2.me/submissions/08daa65c-6324-41eb-96ed-beab0c81c807

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Definitions.hex_9f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryNearIdentityEqExpLogBound
import Theorems.hex_1c.hex_43.Thm_GlobalTheory_norm_exp_sub_one_sub_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MatLog
open NormedSpace
namespace GlobalTheory.MatLog
theorem _root_.solution {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {z : A}
    (hz : ‖z‖ ≤ 2 / 3) (he : exp z = 1) : z = 0 := by
  have h1 := GlobalTheory.norm_exp_sub_one_sub_le z
  rw [he, sub_self, zero_sub, norm_neg] at h1
  have h0 := norm_nonneg z
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := ‖z‖) (by rw [abs_of_nonneg h0]; linarith)
  have h3 := le_abs_self (Real.exp ‖z‖ - 1 - ‖z‖)
  have : ‖z‖ = 0 := by nlinarith
  exact norm_eq_zero.1 this
end GlobalTheory.MatLog
