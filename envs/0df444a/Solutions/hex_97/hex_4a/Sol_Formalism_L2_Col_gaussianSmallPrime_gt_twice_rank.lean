-- Prove2me | solution 1 for Formalism.L2.Col.gaussianSmallPrime_gt_twice_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:04:52.318565+00:00
-- url     : https://prove2.me/submissions/0b7fe55a-3116-4e42-a258-df4a608ab49c

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Theorems.hex_5a.hex_a4.Thm_Formalism_L2_Col_gauss_f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ 1 ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution : 2 * (gaussFields ι LL hE).f * Examples₂.R0.k < (gaussianPrimesSmall ι LL hE).g 0 - 1 := by
  rw [gauss_f]
  show 2 * 1 * 8 < 29 - 1
  norm_num
end Formalism.L2.Col
