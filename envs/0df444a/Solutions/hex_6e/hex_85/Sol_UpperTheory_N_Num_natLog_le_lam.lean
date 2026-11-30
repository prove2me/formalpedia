-- Prove2me | solution 1 for UpperTheory.N.Num.natLog_le_lam
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:19:11.231623+00:00
-- url     : https://prove2.me/submissions/12b476d9-0eaa-4b63-b533-86b32ed532a4

import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism.MainNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num

theorem aux_lam_ge {l s : ℕ} {h : ℝ} (hl : 2 ≤ l) (hh : 1 ≤ h) : (s : ℝ) + 1 ≤ lam l s h := by
  unfold lam
  have : 0 ≤ Real.logb l (2 * h) := Real.logb_nonneg (by exact_mod_cast hl) (by linarith)
  linarith

theorem aux_log_le {l : ℕ} (hl : 2 ≤ l) {n : ℕ} {y : ℝ} (hy : 1 ≤ y) (hn : (n : ℝ) ≤ y) :
    (Nat.log l n : ℝ) ≤ Real.logb l y := by
  have hl1 : (1:ℝ) < l := by exact_mod_cast hl
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0, Nat.log_zero_right, Nat.cast_zero]
    exact Real.logb_nonneg hl1 hy
  · refine (Real.natLog_le_logb n l).trans ?_
    exact (Real.logb_le_logb hl1 (by exact_mod_cast h0) (by linarith)).mpr hn

theorem aux_logb4 {l : ℕ} (hl : 2 ≤ l) {y : ℝ} (hy : 1 ≤ y) : Real.logb l (8 * y) ≤ Real.logb l (2 * y) + 2 := by
  have hl1 : (1:ℝ) < l := by exact_mod_cast hl
  have e : (8:ℝ) * y = (2 * y) * 4 := by ring
  rw [e, Real.logb_mul (by positivity) (by norm_num)]
  have h4 : Real.logb l 4 ≤ 2 := by
    rw [Real.logb_le_iff_le_rpow hl1 (by norm_num)]
    have : ((l:ℝ)) ^ (2:ℝ) = (l:ℝ)^2 := by rw [← Real.rpow_natCast]; norm_num
    rw [this]
    have : (2:ℝ) ≤ l := by exact_mod_cast hl
    nlinarith
  linarith

end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {l s : ℕ} {h : ℝ}
theorem _root_.solution (hl : 2 ≤ l) (hs : 1 ≤ s) (hh : 1 ≤ h) {n : ℕ} (hn : (n : ℝ) ≤ 8 * h) :
    (Nat.log l n : ℝ) ≤ lam l s h  := by
  have h1 : (Nat.log l n : ℝ) ≤ Real.logb l (8 * h) := aux_log_le hl (by linarith) hn
  have h2 := aux_logb4 hl hh
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  unfold lam
  linarith

