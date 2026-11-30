-- Prove2me | solution 1 for GlobalTheory.ZetaProd.prod_two_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:32:26.373267+00:00
-- url     : https://prove2.me/submissions/1ac67c3e-4db1-40b3-9feb-e545bb06dc65

import Mathlib
import Definitions.hex_b0.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZetaProdSphereVolumeBounds
import Theorems.hex_a0.hex_80.Thm_GlobalTheory_ZetaProd_zeta_nonneg
import Theorems.hex_69.hex_3c.Thm_GlobalTheory_ZetaProd_zeta_two_le
import Theorems.hex_ee.hex_75.Thm_GlobalTheory_ZetaProd_prod_three_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Real
open GlobalTheory
open GlobalTheory.ZetaProd
namespace GlobalTheory.ZetaProd
theorem _root_.solution (N : ℕ) :
    ∏ l ∈ Finset.Icc 2 N, (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ l) < 2.3 := by
  rcases lt_or_ge N 2 with h | h
  · rw [Finset.Icc_eq_empty (by omega)]
    norm_num
  · have e : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [e, Finset.prod_insert (by simp)]
    refine (mul_le_mul zeta_two_le (prod_three_le N)
      (Finset.prod_nonneg fun l _ => zeta_nonneg l) (by norm_num)).trans_lt ?_
    norm_num
end GlobalTheory.ZetaProd
