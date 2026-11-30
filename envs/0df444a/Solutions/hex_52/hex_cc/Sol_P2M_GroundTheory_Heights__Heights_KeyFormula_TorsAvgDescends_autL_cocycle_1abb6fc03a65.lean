-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_cocycle_1abb6fc03a65
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:15:17.710701+00:00
-- url     : https://prove2.me/submissions/16c2ab80-9f10-4b0d-9b46-0cfd4c80e4d6

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_0c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PTorsAvgDescends
import Theorems.hex_e3.hex_08.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_add_f3bcaccae2d9
import Theorems.hex_63.hex_49.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_dot_2cb8fbbc5734

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
open RigSymForm
variable (P : RigSymForm ℂ)
namespace GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
theorem _root_.solution (N : ℕ) (u₁ v₁ u₂ v₂ : Fin P.g → ℤ) (w : Fin P.g → ℂ) :
    P.autL N (u₁ + u₂) (v₁ + v₂) w = P.autL N u₁ v₁ (w + P.latVec u₂ v₂) * P.autL N u₂ v₂ w := by
  have hsym : intVec u₂ ⬝ᵥ P.pt.τ *ᵥ intVec u₁ = intVec u₁ ⬝ᵥ P.pt.τ *ᵥ intVec u₂ := by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, P.pt.isSymm.eq]
  unfold autL perFactor autFactor latVec
  simp only [← Complex.exp_add, mul_assoc]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨N * (u₁ ⬝ᵥ v₂), ?_⟩
  simp only [intVec_add, mulVec_add, dotProduct_add, add_dotProduct, hsym, intVec_dot]
  push_cast
  ring
end GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
