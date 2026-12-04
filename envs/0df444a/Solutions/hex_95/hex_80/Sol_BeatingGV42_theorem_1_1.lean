-- Prove2me | solution 1 for BeatingGV42.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:15:22.544277+00:00
-- url     : https://prove2.me/submissions/de22fbb3-a983-42cd-a4e7-f43449b3c7c7

import Mathlib
import Definitions.hex_75.hex_d0.Def_BeatingGV42_Hq
import Definitions.hex_cc.hex_1e.Def_BeatingGV42_HasCodeFamily
import Theorems.hex_75.hex_12.Thm_BeatingGV42_proposition_4_9
import Theorems.hex_48.hex_7b.Thm_BeatingGV42_sec_4_5_identities
import Theorems.hex_05.hex_83.Thm_BeatingGV42_sec_4_5_inequalities
import Theorems.hex_c4.hex_3c.Thm_BeatingGV42_sec_4_5_uniform

section
set_option autoImplicit false

namespace BeatingGV42

theorem chk_theorem_1_1 :
    ∃ β : ℝ, 0 < β ∧ ∀ δ ∈ Set.Icc (39 / 100 : ℝ) (48 / 100),
      HasCodeFamily 42 δ (1 - Hq 42 δ + β) := by
  obtain ⟨t₀, ht0, ht1, -, ε, hε, h⟩ := BeatingGV42.sec_4_5_uniform
  have l49 : 0 < Real.log 49 := Real.log_pos (by norm_num)
  have l42 : 0 < Real.log 42 := Real.log_pos (by norm_num)
  refine ⟨ε * Real.log 49 / Real.log 42, div_pos (mul_pos hε l49) l42, fun δ hδ => ?_⟩
  obtain ⟨ha1, hΨ⟩ := h δ hδ
  have hineq := (BeatingGV42.sec_4_5_inequalities.2.2.2 δ hδ)
  obtain ⟨-, hlow, -, -, -, -, h13⟩ := hineq
  obtain ⟨hd0, hd1⟩ := hδ
  have hs : Real.sqrt ((49 : ℕ) : ℝ) = 7 := by
    rw [show ((49 : ℕ) : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpp : IsPrimePow 49 := by
    refine (isPrimePow_nat_iff 49).2 ⟨7, 2, by norm_num, by norm_num, by norm_num⟩
  have hsq : IsSquare (49 : ℕ) := ⟨7, by norm_num⟩
  have key := BeatingGV42.proposition_4_9 49 42 hpp hsq (by norm_num) (by norm_num)
    (aGV δ + ε) (by rw [hs]; norm_num; linarith) ha1 δ t₀ (by linarith)
    (by push_cast; linarith) ht0 (by exact_mod_cast ht1) hΨ
  have hR : rateR 49 42 (aGV δ + ε) = 1 - Hq 42 δ + ε * Real.log 49 / Real.log 42 := by
    have h1 := (BeatingGV42.sec_4_5_identities δ (by linarith) (by linarith)).1
    rw [← h1]
    unfold rateR
    push_cast
    ring
  rwa [hR] at key

end BeatingGV42
end

theorem solution : type_of% @BeatingGV42.chk_theorem_1_1 := @BeatingGV42.chk_theorem_1_1
