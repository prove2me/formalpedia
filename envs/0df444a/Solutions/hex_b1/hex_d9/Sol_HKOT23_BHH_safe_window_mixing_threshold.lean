-- Prove2me | solution 1 for HKOT23.BHH.safe_window_mixing_threshold
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:01:59.346152+00:00
-- url     : https://prove2.me/submissions/921300e2-d769-4bd8-95e6-bcc04ad4d270

import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
import Mathlib
import Theorems.hex_25.hex_8e.Thm_HKOT23_BHH_safeMixingWindow_bounds
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {r : ℕ} (hr : 0 < r) :
    7*(r:ℝ)^2/(2:ℝ)^HKOT23.BHH.safeMixingWindow r ≤
      1/(2*Real.sqrt (HKOT23.BHH.safeMixingWindow r)) := by
  obtain ⟨hell,hsize,hpow⟩ := HKOT23.BHH.safeMixingWindow_bounds hr
  have hrR : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hL : (HKOT23.BHH.safeMixingWindow r:ℝ) ≤ 6*(r:ℝ) := by exact_mod_cast hsize
  have hD : 64*(r:ℝ)^3 ≤ (2:ℝ)^HKOT23.BHH.safeMixingWindow r := by exact_mod_cast hpow
  have hroot : Real.sqrt (HKOT23.BHH.safeMixingWindow r) ≤ 3*(r:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith [sq_nonneg ((r:ℝ)-1)]
  have hsqrt : 0 < Real.sqrt (HKOT23.BHH.safeMixingWindow r) := Real.sqrt_pos.mpr (by exact_mod_cast hell)
  apply (div_le_div_iff₀ (by positivity : 0 < (2:ℝ)^safeMixingWindow r) (by positivity : 0 < 2*Real.sqrt (safeMixingWindow r))).mpr
  have hm := mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ 14*(r:ℝ)^2)
  nlinarith [pow_nonneg (by positivity : 0 ≤ (r:ℝ)) 3]
