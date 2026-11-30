-- Prove2me | solution 1 for UpperTheory.N.Num.sizes_le_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:44:47.554806+00:00
-- url     : https://prove2.me/submissions/cc0af634-4ea4-4785-9bbd-964a5b52c1b1

import Mathlib
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_2e.hex_ba.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumParameters
import Theorems.hex_10.hex_94.Thm_UpperTheory_N_Num_ranks
import Theorems.hex_22.hex_6f.Thm_UpperTheory_N_Num_one_le_L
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
theorem _root_.solution (L : SizeData₂ D) (P : ParameterChoice' D L) :
    L.Sc ≤ L.sc.b ∧ L.etaSz ≤ L.sc.b ∧ (D.R.t : ℝ) ≤ L.sc.b := by
  have hb := one_le_b L
  have hL := one_le_L L
  obtain ⟨r1, r2, r3, r4, r5, -, -⟩ := ranks D
  have hη : L.etaSz ≤ L.sc.b := by
    refine P.eta_le.trans (div_le_self (by linarith) ?_)
    have h1 : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ (D.R.k : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 (by linarith)) h2
  refine ⟨?_, hη, P.t_le_eta.trans hη⟩
  have hS := L.Sc_pos
  have hn : (1 : ℝ) ≤ D.R.n := by exact_mod_cast D.R.ord_pos
  have hden : (D.R.m : ℝ) ≤ (D.R.n : ℝ) * (D.R.t : ℝ) ^ 2 * ((D.R.N D.R.m : ℝ) + D.R.t) * L.sc.L ^ 2 +
      (D.R.k : ℝ) * (D.R.n : ℝ) ^ 2 * (L.Sc + D.R.t + L.sc.L) := by
    have h1 : (0 : ℝ) ≤ (D.R.n : ℝ) * (D.R.t : ℝ) ^ 2 * ((D.R.N D.R.m : ℝ) + D.R.t) * L.sc.L ^ 2 := by positivity
    have h2 : (1 : ℝ) ≤ (D.R.n : ℝ) ^ 2 * (L.Sc + D.R.t + L.sc.L) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn) (by linarith)
    have h3 : (D.R.k : ℝ) ≤ (D.R.k : ℝ) * ((D.R.n : ℝ) ^ 2 * (L.Sc + D.R.t + L.sc.L)) :=
      le_mul_of_one_le_right (by linarith) h2
    rw [← mul_assoc] at h3
    linarith
  have hle : LevelStarExponents.lStar L ≤ L.sc.b := by
    unfold LevelStarExponents.lStar
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hpos : 0 < LevelStarExponents.lStar L := by
    unfold LevelStarExponents.lStar
    exact div_pos (by nlinarith) (by linarith)
  have h1 := P.lstar1
  have hb' : 0 < L.sc.b' := by
    have hx : 0 < L.sc.x := by linarith [L.sc.one_lt_alt]
    unfold Scale.b' Scale.a Scale.X' Scale.b
    positivity
  have h2 : 0 ≤ L.sc.b / LevelStarExponents.lStar L := by positivity
  have h3 := L.etaSz_pos
  linarith
end UpperTheory.N.Num
