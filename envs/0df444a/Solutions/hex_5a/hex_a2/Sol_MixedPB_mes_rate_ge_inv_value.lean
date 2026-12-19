-- Prove2me | solution 1 for MixedPB.mes_rate_ge_inv_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:16:53.059089+00:00
-- url     : https://prove2.me/submissions/591a81db-3098-4be0-a260-d83686de5d21

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ)
    (s : MESState n P) (q : P) :
    (∀ σ, MESRate I μ s q σ → 1 / projectValue I μ q ≤ σ) ∧
    ((∀ i ∈ supporters I q, I.cost q / (supporters I q).card ≤ s.remaining i) →
      IsLeastMESRate I μ s q (1 / projectValue I μ q)) := by
  have hc := I.cost_pos q
  have hm := hμ q
  have hN : (0 : ℝ) < (supporters I q).card := by
    have : (supporters I q).Nonempty := by simpa [supporters] using I.support_nonempty q
    exact_mod_cast this.card_pos
  have hinv : 1 / projectValue I μ q = I.cost q / ((supporters I q).card * μ q) := by
    unfold projectValue; field_simp
  have hlow : ∀ σ, MESRate I μ s q σ → 1 / projectValue I μ q ≤ σ := by
    rintro σ ⟨_, hsum⟩
    have : I.cost q ≤ (supporters I q).card * (σ * μ q) := by
      calc I.cost q = ∑ i ∈ supporters I q, min (s.remaining i) (σ * μ q) := hsum.symm
        _ ≤ ∑ i ∈ supporters I q, σ * μ q := Finset.sum_le_sum fun i _ => min_le_right _ _
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hinv, div_le_iff₀ (mul_pos hN hm)]
    linarith
  refine ⟨hlow, fun haff => ⟨⟨?_, ?_⟩, hlow⟩⟩
  · rw [hinv]; positivity
  · have hpay : 1 / projectValue I μ q * μ q = I.cost q / (supporters I q).card := by
      rw [hinv]; field_simp
    rw [hpay, Finset.sum_congr rfl (fun i hi => min_eq_right (haff i hi)), Finset.sum_const,
      nsmul_eq_mul]
    field_simp
