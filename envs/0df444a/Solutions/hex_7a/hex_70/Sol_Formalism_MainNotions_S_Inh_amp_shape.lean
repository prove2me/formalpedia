-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:43:35.611433+00:00
-- url     : https://prove2.me/submissions/0fff9b88-8b2f-4cc3-b33a-2b68126b13c0

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Theorems.hex_6f.hex_fc.Thm_Formalism_MainNotions_S_Inh_amp_lam_lo
import Theorems.hex_c3.hex_e8.Thm_Formalism_MainNotions_S_Inh_amp_lam_hi
import Theorems.hex_45.hex_bd.Thm_Formalism_MainNotions_S_Inh_amp_cloud_iff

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
theorem _root_.solution (k r N M : ℕ) (δ : ℝ) (h0 : 0 < δ) (h1 : δ < N) (hN : 1 ≤ N)
    (hM : M = 9 * (2 * r + k + 1) + 9 * N * (2 * r + k + 1)) :
    ShapeS (amp_u k r N δ) (amp_lam k r N M) ((M : ℝ) - (((2 * r + k + 1 : ℕ) : ℝ) - 1) / 2) := by
  intro s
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
  constructor
  · intro hc
    have h2 := (amp_cloud_iff k r N M δ h0 h1 hN s).1 hc
    have hsk : (s.val : ℝ) ≤ k := by exact_mod_cast (show s.val ≤ k by omega)
    have hNsk := mul_le_mul_of_nonneg_left hsk hN0
    rw [amp_lam_lo k r N M s h2]
    constructor <;> nlinarith
  · intro hc
    have h2 : ¬ s.val < k - 1 := fun h3 => hc ((amp_cloud_iff k r N M δ h0 h1 hN s).2 h3)
    rw [amp_lam_hi k r N M s h2]
    constructor <;> nlinarith
end Formalism.MainNotions.S.Inh
