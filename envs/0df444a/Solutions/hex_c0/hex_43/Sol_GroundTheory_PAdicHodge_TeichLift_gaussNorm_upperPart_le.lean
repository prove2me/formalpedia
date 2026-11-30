-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.gaussNorm_upperPart_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:52:39.215278+00:00
-- url     : https://prove2.me/submissions/85c777c7-a017-4b58-a107-ddfd6202b00f

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {b : T.B} (hb : T.ConvAll b) {r r' : ℝ} (h0 : 0 < r)
    (hle : r ≤ r') (h1 : r' < 1) :
    gaussNorm (T.coeffB (T.upperPart b)) r ≤ gaussNorm (T.coeffB b) r' := by
  refine gaussNorm_le fun n => ?_
  rw [coeffB_upperPart]
  split_ifs with hn
  · rw [norm_zero, zero_mul]; exact gaussNorm_nonneg (h0.trans_le hle)
  · exact (mul_le_mul_of_nonneg_left (zpow_le_zpow_left₀ (by omega) h0.le hle)
      (norm_nonneg _)).trans ((hb r' (h0.trans_le hle) h1).le_gaussNorm n)
end GroundTheory.PAdicHodge.TeichLift
