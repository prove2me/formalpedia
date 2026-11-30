-- Prove2me | solution 1 for GlobalTheory.CyclotomicQExpansion.Api.ent_div_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:31:16.431494+00:00
-- url     : https://prove2.me/submissions/77134b3c-8e77-4c27-ba00-cf244bd2a2a2

import Mathlib
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.CyclotomicQExpansion
open GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
open GlobalTheory.CyclotomicQExpansion.Api
attribute [local simp] coeff_cm coeff_qD
namespace GlobalTheory.CyclotomicQExpansion.Api
theorem _root_.solution (g : GQ) (hg : ent g 1 0 = 0) : 0 < ent g 0 0 / ent g 1 1 := by
  have h : 0 < ((g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det := g.2
  rw [Matrix.det_fin_two] at h
  change 0 < ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 at h
  rw [hg, mul_zero, sub_zero] at h
  exact div_pos_iff.2 (mul_pos_iff.1 h)
end GlobalTheory.CyclotomicQExpansion.Api
