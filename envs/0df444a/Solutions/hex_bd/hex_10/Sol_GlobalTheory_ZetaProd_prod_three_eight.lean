-- Prove2me | solution 1 for GlobalTheory.ZetaProd.prod_three_eight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:58:16.456991+00:00
-- url     : https://prove2.me/submissions/e680ab2d-8d6a-4eb7-843b-6520b98cd541

import Mathlib
import Definitions.hex_b0.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZetaProdSphereVolumeBounds
import Theorems.hex_a0.hex_80.Thm_GlobalTheory_ZetaProd_zeta_nonneg
import Theorems.hex_7e.hex_79.Thm_GlobalTheory_ZetaProd_zeta_three_le
import Theorems.hex_41.hex_46.Thm_GlobalTheory_ZetaProd_zeta_four_le
import Theorems.hex_3b.hex_2b.Thm_GlobalTheory_ZetaProd_zeta_five_le
import Theorems.hex_5b.hex_99.Thm_GlobalTheory_ZetaProd_zeta_six_le
import Theorems.hex_19.hex_8b.Thm_GlobalTheory_ZetaProd_zeta_seven_le
import Theorems.hex_dd.hex_72.Thm_GlobalTheory_ZetaProd_zeta_eight_le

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
theorem _root_.solution (N : ℕ) (hN : N ≤ 8) :
    ∏ l ∈ Finset.Icc 3 N, (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ l) ≤ 1.391 := by
  have hb : ∏ l ∈ Finset.Icc 3 N, (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ l) ≤
      ∏ l ∈ Finset.Icc 3 N, (if l = 3 then (1.2027 : ℝ) else if l = 4 then 1.0825 else
        if l = 5 then 1.0370 else if l = 6 then 1.0174 else if l = 7 then 1.0084
        else 1.0041) := by
    apply Finset.prod_le_prod (fun l _ => zeta_nonneg l)
    intro l hl
    rw [Finset.mem_Icc] at hl
    obtain ⟨h1, h2⟩ := hl
    have h3 : l ≤ 8 := h2.trans hN
    interval_cases l
    · simpa using zeta_three_le
    · simpa using zeta_four_le
    · simpa using zeta_five_le
    · simpa using zeta_six_le
    · simpa using zeta_seven_le
    · simpa using zeta_eight_le
  refine hb.trans ?_
  interval_cases N <;> norm_num [Finset.prod_Icc_succ_top]
end GlobalTheory.ZetaProd
