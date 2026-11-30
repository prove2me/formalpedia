-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BesselExpansion.cost_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:09:39.514116+00:00
-- url     : https://prove2.me/submissions/edcebec9-793a-47fd-8632-de7c8eb93d80

import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
import Theorems.hex_6d.hex_fd.Thm_Formalism_L2_SG_Pf_BesselExpansion_frame_cost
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
theorem _root_.solution {b C Ch CA G : ℝ} {A e r : ℕ} (hb2 : 2 ≤ b) (hCh : 0 ≤ Ch) (he : 4 ≤ e)
    (hA : (A : ℝ) ≤ CA * ((2 * r + 2 : ℕ) : ℝ) ^ 2) :
    b ^ (C * ((2 * r + 2 : ℕ) : ℝ) ^ e) * (((b ^ (3 + Ch)) ^ ((2 * r + 2) ^ 2)) ^ A * max 1 (1 / G) ^ A) ≤
      b ^ ((C + (3 + Ch) * CA) * ((2 * r + 2 : ℕ) : ℝ) ^ e) * max 1 (1 / G) ^ A := by
  have hb0 : 0 < b := by linarith
  have hc := frame_cost (b := b) (r := r) (by linarith) hCh he hA
  have hM : 0 ≤ max 1 (1 / G) ^ A := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  calc b ^ (C * ((2 * r + 2 : ℕ) : ℝ) ^ e) * (((b ^ (3 + Ch)) ^ ((2 * r + 2) ^ 2)) ^ A * max 1 (1 / G) ^ A)
      ≤ b ^ (C * ((2 * r + 2 : ℕ) : ℝ) ^ e) *
        (b ^ ((3 + Ch) * CA * ((2 * r + 2 : ℕ) : ℝ) ^ e) * max 1 (1 / G) ^ A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hM) (Real.rpow_nonneg hb0.le _)
    _ = b ^ ((C + (3 + Ch) * CA) * ((2 * r + 2 : ℕ) : ℝ) ^ e) * max 1 (1 / G) ^ A := by
        rw [← mul_assoc, ← Real.rpow_add hb0]
        congr 2
        ring
end Formalism.L2.SG.Pf.BesselExpansion
