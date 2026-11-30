-- Prove2me | solution 1 for GlobalTheory.Diag.PG.NodeParameters.poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:36:37.042222+00:00
-- url     : https://prove2.me/submissions/a8ae3ce0-b882-403e-b7bc-1d1d93a5a831

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NodesOfSizeData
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
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Diag.PG
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.NodeParameters
namespace GlobalTheory.Diag.PG.NodeParameters
theorem _root_.solution {eps y : ℝ} (he : 0 < eps) (hy : 4 + 18 / eps ≤ y) :
    2 + 2 * y + 6 * (3 * y / eps) ≤ y ^ 3 ∧ 2 + 5 * (3 * y / eps) ≤ y ^ 3 := by
  have hq : 0 ≤ 18 / eps := by positivity
  have h1 : 1 ≤ y := by linarith
  have h2 : y * (4 + 18 / eps) ≤ y ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hy (by linarith)
  have h3 : y ^ 2 ≤ y ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  have e1 : 6 * (3 * y / eps) = y * (18 / eps) := by ring
  have e2 : 5 * (3 * y / eps) = y * (15 / eps) := by ring
  have h4 : y * (15 / eps) ≤ y * (18 / eps) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) he.le) (by linarith)
  have h5 : 0 ≤ y * (18 / eps) := by positivity
  rw [e1, e2]
  constructor <;> nlinarith
end GlobalTheory.Diag.PG.NodeParameters
