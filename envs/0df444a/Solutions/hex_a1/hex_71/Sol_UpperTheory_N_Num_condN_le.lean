-- Prove2me | solution 1 for UpperTheory.N.Num.condN_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:35:01.460327+00:00
-- url     : https://prove2.me/submissions/6853dc0c-af46-4cb4-98e9-d0d42ffd1ca8

import Mathlib
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_2e.hex_ba.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumParameters
import Theorems.hex_10.hex_94.Thm_UpperTheory_N_Num_ranks
import Theorems.hex_9d.hex_1e.Thm_UpperTheory_N_Num_one_le_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism Formalism.BasicNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {D : D7}
namespace UpperTheory.N.Num
theorem _root_.solution (L : SizeData₂ D) (P : ParameterChoice' D L) : (D.host.condN : ℝ) ≤ L.sc.b := by
  have hc := P.condE_le
  have hb := one_le_b L
  obtain ⟨r1, r2, r3, r4, r5, -, -⟩ := ranks D
  have ht : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 150 := one_le_pow₀ (by linarith)
  have h1 : L.sc.b ^ ((1 : ℝ) / 2) ≤ L.sc.b := by
    conv_rhs => rw [← Real.rpow_one L.sc.b]
    exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
  have e : (LevelStarExponents.condE D : ℝ) = D.host.condN := rfl
  rw [e] at hc
  have h2 : (D.host.condN : ℝ) ≤ (D.host.condN : ℝ) ^ 36 := by exact_mod_cast Nat.le_self_pow (by norm_num) _
  have h3 : (D.host.condN : ℝ) ^ 36 ≤ (D.host.condN : ℝ) ^ 36 * (D.R.t : ℝ) ^ 150 :=
    le_mul_of_one_le_right (by positivity) ht
  linarith
end UpperTheory.N.Num
