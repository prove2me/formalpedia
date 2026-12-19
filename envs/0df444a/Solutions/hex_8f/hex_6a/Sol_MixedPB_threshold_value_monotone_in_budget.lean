-- Prove2me | solution 1 for MixedPB.threshold_value_monotone_in_budget
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:36:33.857155+00:00
-- url     : https://prove2.me/submissions/f57d5533-fdda-4a5b-9068-29b3f9cd0e09

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (pre : Finset P)
    (B B' v v' : ℝ) (hBB' : B ≤ B')
    (hv : IsThresholdValue I μ B pre v) (hv' : IsThresholdValue I μ B' pre v') :
    v ≤ v' := by
  have hel : ∀ p, ThresholdEligible I μ B pre p → ThresholdEligible I μ B' pre p :=
    fun p ⟨h1, h2⟩ => ⟨h1, h2.trans hBB'⟩
  rcases hv with ⟨_, rfl⟩ | ⟨⟨p, hp, rfl⟩, _⟩
  · rcases hv' with ⟨_, rfl⟩ | ⟨⟨p', _, rfl⟩, _⟩
    · exact le_rfl
    · unfold projectValue
      have h1 : (0 : ℝ) < ((supporters I p').card : ℝ) := by
        exact_mod_cast (I.support_nonempty p').card_pos
      have := hμ p'; have := I.cost_pos p'
      positivity
  · rcases hv' with ⟨hno, _⟩ | ⟨_, hall⟩
    · exact absurd ⟨p, hel p hp⟩ hno
    · exact hall p (hel p hp)
