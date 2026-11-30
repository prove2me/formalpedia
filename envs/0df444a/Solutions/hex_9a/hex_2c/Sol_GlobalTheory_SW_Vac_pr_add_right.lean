-- Prove2me | solution 1 for GlobalTheory.SW.Vac.pr_add_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T21:58:01.225996+00:00
-- url     : https://prove2.me/submissions/6ad6c003-3313-4f2d-9e1d-343af3941440

import Mathlib
import Definitions.hex_05.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IMemSiegel
import Definitions.hex_6c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatInnerProductSelfNonnegBoundsStatement
import Definitions.hex_99.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsExOfPow
import Theorems.hex_16.hex_75.Thm_GlobalTheory_SW_Vac_pr_comm
import Theorems.hex_78.hex_42.Thm_GlobalTheory_SW_Vac_pr_add_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex GlobalTheory.SW
open scoped ComplexConjugate Real
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Vac
noncomputable section
variable {κ ι : Type} [Fintype κ] [Fintype ι]
namespace GlobalTheory.SW.Vac
theorem _root_.solution (x y a : Matrix κ ι ℚ) : pr a (x + y) = pr a x + pr a y := by
  rw [pr_comm, pr_add_left, pr_comm x, pr_comm y]
end GlobalTheory.SW.Vac
