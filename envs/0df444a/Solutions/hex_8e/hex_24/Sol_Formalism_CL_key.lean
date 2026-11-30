-- Prove2me | solution 1 for Formalism.CL.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:11:14.663137+00:00
-- url     : https://prove2.me/submissions/61c81af2-55ff-4a65-9fd8-e80de55dfa72

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Theorems.hex_21.hex_ce.Thm_Formalism_CL_one_le_p_real
import Theorems.hex_b4.hex_25.Thm_Formalism_CL_natDegree_phiPoly
import Theorems.hex_b8.hex_9b.Thm_Formalism_CL_norm_coeff_phiPoly_pow
import Theorems.hex_ff.hex_a0.Thm_Formalism_CL_cotangentAtUnit_tangentBijection_naturality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL
theorem _root_.solution (g i j : ℕ) :
    (p : ℝ) ^ (i / p ^ g) * ‖((phiPoly p) ^ i).coeff j‖ ≤ (p : ℝ) ^ (j / p ^ (g + 1)) := by
  by_cases hj : p * i < j
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, norm_zero, mul_zero]
    · positivity
    · calc ((phiPoly p) ^ i).natDegree ≤ i * (phiPoly p).natDegree := Polynomial.natDegree_pow_le
        _ ≤ i * p := Nat.mul_le_mul_left _ natDegree_phiPoly
        _ < j := by rw [mul_comm]; exact hj
  · push Not at hj
    have hpos := hp.out.pos
    have hk : j / p ≤ i := Nat.div_le_of_le_mul hj
    have hn := cotangentAtUnit_tangentBijection_naturality i (j / p) (p ^ g) hk (by positivity)
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    calc (p : ℝ) ^ (i / p ^ g) * ‖((phiPoly p) ^ i).coeff j‖
        ≤ (p : ℝ) ^ (i / p ^ g) * (((p : ℝ)⁻¹) ^ i * (p : ℝ) ^ (j / p)) :=
          mul_le_mul_of_nonneg_left (norm_coeff_phiPoly_pow i j) (by positivity)
      _ = ((p : ℝ) ^ (i / p ^ g + j / p)) / (p : ℝ) ^ i := by
          rw [inv_pow, pow_add]; field_simp
      _ ≤ (p : ℝ) ^ (j / p / p ^ g) := by
          rw [div_le_iff₀ (by positivity), ← pow_add]
          exact pow_le_pow_right₀ one_le_p_real hn
end Formalism.CL
