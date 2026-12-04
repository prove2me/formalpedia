-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BesselExpansion.frames_factor_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:55:15.656515+00:00
-- url     : https://prove2.me/submissions/01c50f36-1b11-446f-9531-2d818e0344db

import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
import Definitions.hex_09.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceExpansion
import Definitions.hex_65.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_UniformTheoremBOfLocalFrame
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
theorem _root_.solution {b ka Ch Cf : ℝ} {e r : ℕ} (hb : 1 ≤ b) (hka : 0 < ka) (hk1 : ka ≤ b ^ Ch)
    (hk2 : ka⁻¹ ≤ b ^ Ch) (hCh : 0 ≤ Ch) (hCf : 0 ≤ Cf) (he : 2 ≤ e) :
    max ka⁻¹ ka⁻¹⁻¹ ^ (Cf * ((2 * r + 2 : ℕ) : ℝ) ^ 2) * max (ka ^ r) (ka ^ r)⁻¹ ^ (Cf * ((2 * r + 2 : ℕ) : ℝ)) ≤
      b ^ (2 * Ch * Cf * ((2 * r + 2 : ℕ) : ℝ) ^ e) := by
  set M : ℝ := ((2 * r + 2 : ℕ) : ℝ) with hM
  have hM1 : 1 ≤ M := by rw [hM]; norm_cast; omega
  have hrM : (r : ℝ) ≤ M := by rw [hM]; norm_cast; omega
  have hb0 : 0 < b := by linarith
  have hX : max ka⁻¹ ka⁻¹⁻¹ ≤ b ^ Ch := by
    rw [inv_inv]
    exact max_le hk2 hk1
  have hX0 : 0 ≤ max ka⁻¹ ka⁻¹⁻¹ := le_max_of_le_left (inv_nonneg.2 hka.le)
  have hY : max (ka ^ r) (ka ^ r)⁻¹ ≤ b ^ (Ch * r) := by
    rw [Real.rpow_mul hb0.le, Real.rpow_natCast]
    refine max_le (pow_le_pow_left₀ hka.le hk1 r) ?_
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 hka.le) hk2 r
  have hY0 : 0 ≤ max (ka ^ r) (ka ^ r)⁻¹ := le_max_of_le_left (pow_nonneg hka.le r)
  have e1 : max ka⁻¹ ka⁻¹⁻¹ ^ (Cf * M ^ 2) ≤ b ^ (Ch * (Cf * M ^ 2)) := by
    rw [Real.rpow_mul hb0.le]
    exact Real.rpow_le_rpow hX0 hX (mul_nonneg hCf (by positivity))
  have e2 : max (ka ^ r) (ka ^ r)⁻¹ ^ (Cf * M) ≤ b ^ (Ch * r * (Cf * M)) := by
    rw [Real.rpow_mul hb0.le]
    exact Real.rpow_le_rpow hY0 hY (mul_nonneg hCf (by linarith))
  calc _ ≤ b ^ (Ch * (Cf * M ^ 2)) * b ^ (Ch * r * (Cf * M)) :=
        mul_le_mul e1 e2 (Real.rpow_nonneg hY0 _) (Real.rpow_nonneg hb0.le _)
    _ = b ^ (Ch * (Cf * M ^ 2) + Ch * r * (Cf * M)) := (Real.rpow_add hb0 _ _).symm
    _ ≤ b ^ (2 * Ch * Cf * M ^ e) := by
        apply Real.rpow_le_rpow_of_exponent_le hb
        have h2 : M ^ 2 ≤ M ^ e := pow_le_pow_right₀ hM1 he
        have h3 : (r : ℝ) * M ≤ M ^ 2 := by nlinarith
        have hCC : 0 ≤ Ch * Cf := mul_nonneg hCh hCf
        nlinarith [mul_le_mul_of_nonneg_left h2 hCC, mul_le_mul_of_nonneg_left h3 hCC]
end Formalism.L2.SG.Pf.BesselExpansion
