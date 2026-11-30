-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BesselExpansion.frame_cost
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:45:58.409403+00:00
-- url     : https://prove2.me/submissions/56277cce-2152-4891-9e17-68133eb75ebf

import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BesselExpansion
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.RotatedPoints Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}
namespace Formalism.L2.SG.Pf.BesselExpansion
theorem _root_.solution {b Ch CA : ℝ} {A e r : ℕ} (hb : 1 ≤ b) (hCh : 0 ≤ Ch) (he : 4 ≤ e)
    (hA : (A : ℝ) ≤ CA * ((2 * r + 2 : ℕ) : ℝ) ^ 2) :
    ((b ^ (3 + Ch)) ^ ((2 * r + 2) ^ 2)) ^ A ≤ b ^ ((3 + Ch) * CA * ((2 * r + 2 : ℕ) : ℝ) ^ e) := by
  have hb0 : 0 < b := by linarith
  have hm1 : (1 : ℝ) ≤ ((2 * r + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * r + 2)
  have hCA : 0 ≤ CA := by
    by_contra hc
    push_neg at hc
    have h1 : CA * ((2 * r + 2 : ℕ) : ℝ) ^ 2 < 0 := mul_neg_of_neg_of_pos hc (by positivity)
    have h2 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    linarith
  have e1 : ((b ^ (3 + Ch)) ^ ((2 * r + 2) ^ 2)) ^ A =
      b ^ ((3 + Ch) * (((2 * r + 2 : ℕ) : ℝ) ^ 2 * (A : ℝ))) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    congr 1
    push_cast
    ring
  rw [e1]
  refine Real.rpow_le_rpow_of_exponent_le hb ?_
  have h1 : ((2 * r + 2 : ℕ) : ℝ) ^ 2 * (A : ℝ) ≤ ((2 * r + 2 : ℕ) : ℝ) ^ 2 * (CA * ((2 * r + 2 : ℕ) : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have h2 : ((2 * r + 2 : ℕ) : ℝ) ^ 4 ≤ ((2 * r + 2 : ℕ) : ℝ) ^ e := pow_le_pow_right₀ hm1 he
  have h3 : ((2 * r + 2 : ℕ) : ℝ) ^ 2 * (CA * ((2 * r + 2 : ℕ) : ℝ) ^ 2) = CA * ((2 * r + 2 : ℕ) : ℝ) ^ 4 := by ring
  have h4 : CA * ((2 * r + 2 : ℕ) : ℝ) ^ 4 ≤ CA * ((2 * r + 2 : ℕ) : ℝ) ^ e := mul_le_mul_of_nonneg_left h2 hCA
  have h5 : ((2 * r + 2 : ℕ) : ℝ) ^ 2 * (A : ℝ) ≤ CA * ((2 * r + 2 : ℕ) : ℝ) ^ e := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ 3 + Ch)
  linarith
end Formalism.L2.SG.Pf.BesselExpansion
