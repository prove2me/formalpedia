-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.gaussNorm_le_of_support_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:45:10.996128+00:00
-- url     : https://prove2.me/submissions/3c3f62dd-7a5b-4652-a7eb-d3ca1f1af43f

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Theorems.hex_4a.hex_a4.Thm_GroundTheory_PAdicHodge_Laurent_weight_le_of_support_ge
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le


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
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {ρ : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {N : ℤ} (hsupp : ∀ n, n < N → a n = 0)
    (h : ConvergesAt a ρ) {ρ' : ℝ} (hρ' : 0 < ρ') (hle : ρ' ≤ ρ) :
    gaussNorm a ρ' ≤ gaussNorm a ρ * (ρ' / ρ) ^ N :=
  gaussNorm_le fun n => (weight_le_of_support_ge hsupp hρ' hle n).trans
    (mul_le_mul_of_nonneg_right (h.le_gaussNorm n) (by have := hρ'.trans_le hle; positivity))
end GroundTheory.PAdicHodge.Laurent
