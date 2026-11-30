-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_lam_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:46:45.501753+00:00
-- url     : https://prove2.me/submissions/580ec9e6-3b6b-4653-b0d1-709fb75885d2

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Theorems.hex_6f.hex_fc.Thm_Formalism_MainNotions_S_Inh_amp_lam_lo
import Theorems.hex_c3.hex_e8.Thm_Formalism_MainNotions_S_Inh_amp_lam_hi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (k r N M : ℕ) (hN : 1 ≤ N) (hM : M = 9 * (2 * r + k + 1) + 9 * N * (2 * r + k + 1))
    (s : Fin (2 * r + k + 1)) : |amp_lam k r N M s| ≤ 2 * (M : ℝ) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s.val := Nat.cast_nonneg _
  have hsl := s.isLt
  have hs : (s.val : ℝ) + 1 ≤ ((2 * r + k + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show s.val + 1 ≤ 2 * r + k + 1 by omega)
  have hk : (k : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ 2 * r + k + 1 by omega)
  have hM' : (M : ℝ) = 9 * ((2 * r + k + 1 : ℕ) : ℝ) + 9 * (N : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) := by
    rw [hM]; push_cast; ring
  have hNk := mul_le_mul_of_nonneg_left hk hN0
  have hNs := mul_nonneg hN0 hs0
  have hNsc := mul_le_mul_of_nonneg_left (show (s.val : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) by linarith) hN0
  have hNc := mul_nonneg hN0 (show (0 : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) by linarith)
  rw [abs_le]
  by_cases h1 : s.val < k - 1
  · rw [amp_lam_lo k r N M s h1]
    have hsk : (s.val : ℝ) ≤ k := by exact_mod_cast (show s.val ≤ k by omega)
    have hNsk := mul_le_mul_of_nonneg_left hsk hN0
    constructor <;> nlinarith
  · rw [amp_lam_hi k r N M s h1]
    constructor <;> nlinarith
end Formalism.MainNotions.S.Inh
