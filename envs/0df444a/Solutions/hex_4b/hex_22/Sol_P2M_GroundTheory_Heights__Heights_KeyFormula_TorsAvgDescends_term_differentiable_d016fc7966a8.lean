-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_differentiable_d016fc7966a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:26:52.680142+00:00
-- url     : https://prove2.me/submissions/c6f7becf-f4c3-4bf0-84cd-ec6dd500d249

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_0c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PTorsAvgDescends
import Theorems.hex_05.hex_da.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_ne_zero_f638619cb253
import Theorems.hex_33.hex_19.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_differentiable_f035d0c3c95e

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
theorem _root_.solution (N m : ℕ) {F : (Fin P.g → ℂ) → ℂ} (hF : Differentiable ℂ F) (u v : Fin P.g → ℤ) :
    Differentiable ℂ (term P N m F u v) := by
  have h0 := autL_differentiable P N u v
  have h1 : Differentiable ℂ (fun z : Fin P.g → ℂ => P.autL N u v ((m : ℂ) • z)) := by fun_prop
  have h2 : Differentiable ℂ (fun z : Fin P.g → ℂ => F (z + (m : ℂ)⁻¹ • P.latVec u v)) := by fun_prop
  exact (h1.inv fun z => autL_ne_zero P N u v _).mul h2
end GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
