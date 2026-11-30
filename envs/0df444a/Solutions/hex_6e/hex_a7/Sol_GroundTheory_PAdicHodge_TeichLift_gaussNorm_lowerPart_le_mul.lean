-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.gaussNorm_lowerPart_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:49:14.385514+00:00
-- url     : https://prove2.me/submissions/4f2ebb48-ab1b-45b8-91d9-4e5cb9a6600f

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_4c.hex_ee.Def_GroundTheory_PAdicHodge_ExtRobbaLimit
import Definitions.hex_98.hex_fc.Def_GroundTheory_PAdicHodge_SlopeDescentBounded
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {b : T.B} (hb : T.ConvAll b) {r r' : ℝ} (h0 : 0 < r')
    (hle : r' ≤ r) (h1 : r' < 1) :
    gaussNorm (T.coeffB (T.lowerPart b)) r ≤ (r' / r) * gaussNorm (T.coeffB b) r' := by
  have hr0 : 0 < r := h0.trans_le hle
  refine gaussNorm_le fun n => ?_
  rw [coeffB_lowerPart]
  split_ifs with hn
  · have hq : 1 ≤ r / r' := (one_le_div h0).2 hle
    have hpow : (r / r') ^ n ≤ (r / r') ^ (-1 : ℤ) := zpow_le_zpow_right₀ hq (by omega)
    rw [zpow_neg_one, inv_div] at hpow
    have h3 : r ^ n ≤ (r' / r) * r' ^ n := by
      calc r ^ n = (r / r') ^ n * r' ^ n := by
            rw [div_zpow, div_mul_cancel₀ _ (zpow_pos h0 n).ne']
        _ ≤ (r' / r) * r' ^ n := mul_le_mul_of_nonneg_right hpow (zpow_pos h0 n).le
    calc ‖T.coeffB b n‖ * r ^ n ≤ ‖T.coeffB b n‖ * ((r' / r) * r' ^ n) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = (r' / r) * (‖T.coeffB b n‖ * r' ^ n) := by ring
      _ ≤ (r' / r) * gaussNorm (T.coeffB b) r' :=
          mul_le_mul_of_nonneg_left ((hb r' h0 h1).le_gaussNorm n) (by positivity)
  · rw [norm_zero, zero_mul]; exact mul_nonneg (by positivity) (gaussNorm_nonneg h0)
end GroundTheory.PAdicHodge.TeichLift
