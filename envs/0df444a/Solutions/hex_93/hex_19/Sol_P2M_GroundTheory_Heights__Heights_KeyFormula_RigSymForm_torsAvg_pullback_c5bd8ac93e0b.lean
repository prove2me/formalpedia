-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_torsAvg_pullback_c5bd8ac93e0b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:08:46.143498+00:00
-- url     : https://prove2.me/submissions/e1e3b827-ea31-41fd-bcff-16fce40cddf7

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_86.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverageBasics
import Theorems.hex_5f.hex_69.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_ne_zero_2a02056a1474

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
theorem _root_.solution {n m : ℕ} (hm : 1 ≤ m) {G : P.Fn} {w : Fin P.g → ℂ}
    (hG : ∀ u v : Fin P.g → Fin m, G (w + P.latVec (torsIdx u) (torsIdx v)) =
      P.autL n (torsIdx u) (torsIdx v) w * G w) :
    P.torsAvg n m (fun z => G ((m : ℂ) • z)) ((m : ℂ)⁻¹ • w) = G w := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hmw : (m : ℂ) • ((m : ℂ)⁻¹ • w) = w := by rw [smul_smul, mul_inv_cancel₀ hm0, one_smul]
  have hterm : ∀ u v : Fin P.g → Fin m,
      (P.autL n (torsIdx u) (torsIdx v) ((m : ℂ) • ((m : ℂ)⁻¹ • w)))⁻¹ *
        G ((m : ℂ) • ((m : ℂ)⁻¹ • w + (m : ℂ)⁻¹ • P.latVec (torsIdx u) (torsIdx v))) = G w := by
    intro u v
    rw [← smul_add, hmw, smul_smul, mul_inv_cancel₀ hm0, one_smul, hG,
      ← mul_assoc, inv_mul_cancel₀ (P.autL_ne_zero _ _ _ _), one_mul]
  simp only [torsAvg, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  have hg := pow_ne_zero P.g hm0
  rw [two_mul, pow_add]
  field_simp
end GroundTheory.Heights₂.Heights.KeyFormula.RigSymForm
