-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_div_dfaaa499de40
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:26:51.847783+00:00
-- url     : https://prove2.me/submissions/55da5308-5155-474a-abd6-9e663e0ed8ad

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_86.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverageBasics
import Theorems.hex_5f.hex_69.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_ne_zero_2a02056a1474
import Theorems.hex_1a.hex_70.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_add_f6287cc15da4
import Theorems.hex_33.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_mul_7a3e24f16247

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
open GroundTheory.Heights₂.Heights.KeyFormula.RigSymForm
variable {K : Type} [Field K] [Algebra K ℂ] (P : RigSymForm K)
namespace GroundTheory.Heights₂.Heights.KeyFormula.RigSymForm
theorem _root_.solution {n d k m : ℕ} {F G Y : P.Fn} {z : Fin P.g → ℂ}
    (hY : ∀ u v : Fin P.g → Fin m, Y (z + (m : ℂ)⁻¹ • P.latVec (torsIdx u) (torsIdx v)) =
      P.autL d (torsIdx u) (torsIdx v) ((m : ℂ) • z) * Y z) (hY0 : Y z ≠ 0)
    (hG : ∀ u v : Fin P.g → Fin m, G (z + (m : ℂ)⁻¹ • P.latVec (torsIdx u) (torsIdx v)) =
      F (z + (m : ℂ)⁻¹ • P.latVec (torsIdx u) (torsIdx v)) /
        Y (z + (m : ℂ)⁻¹ • P.latVec (torsIdx u) (torsIdx v)) ^ k) :
    P.torsAvg n m G z = P.torsAvg (n + d * k) m F z / Y z ^ k := by
  simp only [torsAvg, hG, hY, mul_div_assoc, Finset.sum_div]
  refine congrArg _ (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_)
  rw [autL_add, autL_mul]
  have h1 := P.autL_ne_zero n (torsIdx u) (torsIdx v) ((m : ℂ) • z)
  have h2 := P.autL_ne_zero d (torsIdx u) (torsIdx v) ((m : ℂ) • z)
  field_simp
  ring
end GroundTheory.Heights₂.Heights.KeyFormula.RigSymForm
