-- Prove2me | solution 1 for GlobalTheory.Core.Rk.T_lt_cap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:26:19.478401+00:00
-- url     : https://prove2.me/submissions/017df860-2468-4d19-8c75-0f197f8d3097

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Theorems.hex_02.hex_ad.Thm_GlobalTheory_Core_Rk_Xu_pos
import Theorems.hex_89.hex_f9.Thm_GlobalTheory_Core_Rk_f_mul_k_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions
namespace GlobalTheory.Core.Rk
theorem _root_.solution (D : D7) (u : D.what₂.Word) :
    ((D.mem u).A.T : ℝ) < (1 + 1 / ((D.R.f : ℝ) * D.R.k)) * (D.mem u).A.Xu := by
  have hf := f_mul_k_pos D.R
  refine (D.T_win u).2.trans_lt (mul_lt_mul_of_pos_left ?_ (by positivity))
  unfold ColumnsAtT.Tstar
  exact mul_lt_of_lt_one_right (Xu_pos D u)
    (Real.rpow_lt_one_of_one_lt_of_neg (D.mem u).A.one_lt_gammaP (div_neg_of_neg_of_pos (by norm_num) hf))
end GlobalTheory.Core.Rk
