-- Prove2me | solution 1 for SurjunctivityAnswer.exists_nonSurjunctive_fg_group
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:27:29.76417+00:00
-- url     : https://prove2.me/submissions/9a1a37d8-bfc4-489e-b8cc-7663a08b59f5

import Mathlib
import Definitions.hex_b9.hex_41.Def_GottschalkSurjunctivity_Defs
import Definitions.hex_e3.hex_e9.Def_OddKaplansky
import Theorems.hex_4d.hex_62.Thm_OAI_OddKaplansky_main_theorem


theorem solution :
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G),
      ¬ GottschalkSurjunctivity.IsSurjunctive G := by
  have hm := OAI.OddKaplansky.main_theorem
  unfold OAI.OddKaplansky.MainClaim at hm
  obtain ⟨-, -, K, hKfield, hKfin, -, -, G, hG, hfg, -, a, b, -, -, hinj, hsurj⟩ := hm
  refine ⟨G, hG, hfg, fun hS => hsurj ?_⟩
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  have : Nonempty K := ⟨0⟩
  refine hS K (OAI.OddKaplansky.cellular b) ?_ ?_ hinj
  · apply continuous_pi
    intro g
    simp only [OAI.OddKaplansky.cellular, Finsupp.sum]
    exact continuous_finsetSum _ fun u _ => continuous_const.mul (continuous_apply _)
  · intro h x
    funext g
    simp only [OAI.OddKaplansky.cellular, GottschalkSurjunctivity.shift, mul_assoc]
