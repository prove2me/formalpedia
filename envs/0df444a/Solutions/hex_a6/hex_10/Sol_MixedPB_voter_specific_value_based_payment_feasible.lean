-- Prove2me | solution 1 for MixedPB.voter_specific_value_based_payment_feasible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:37:57.66411+00:00
-- url     : https://prove2.me/submissions/dadb43fd-950a-4687-9b56-596df3b9b2b4

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (P₀ : Finset P)
    (w : Fin n → ℝ) :
    PaymentFeasible I P₀
      (fun i => ∑ q ∈ P₀ ∩ I.approvals i, μ q / max (projectValue I μ q) (w i)) ∧
    ∀ i, (∑ q ∈ P₀ ∩ I.approvals i, μ q / max (projectValue I μ q) (w i)) ≤
      ∑ q ∈ P₀ ∩ I.approvals i, I.cost q / ((supporters I q).card : ℝ) := by
  classical
  have hN : ∀ q, (0 : ℝ) < (supporters I q).card := fun q => by
    exact_mod_cast Finset.card_pos.2 (by simpa [supporters] using I.support_nonempty q)
  have hv : ∀ q, 0 < projectValue I μ q := fun q => by
    unfold projectValue
    exact div_pos (mul_pos (hN q) (hμ q)) (I.cost_pos q)
  have hmv : ∀ q, μ q / projectValue I μ q = I.cost q / ((supporters I q).card : ℝ) := fun q => by
    have := (hμ q).ne'; have := (I.cost_pos q).ne'; have := (hN q).ne'
    unfold projectValue; field_simp
  have hle : ∀ i, (∑ q ∈ P₀ ∩ I.approvals i, μ q / max (projectValue I μ q) (w i)) ≤
      ∑ q ∈ P₀ ∩ I.approvals i, I.cost q / ((supporters I q).card : ℝ) := by
    intro i
    apply Finset.sum_le_sum
    intro q _
    rw [← hmv q]
    exact div_le_div_of_nonneg_left (hμ q).le (hv q) (le_max_left _ _)
  refine ⟨⟨fun i => Finset.sum_nonneg fun q _ =>
    div_nonneg (hμ q).le ((hv q).le.trans (le_max_left _ _)), ?_⟩, hle⟩
  calc ∑ i, ∑ q ∈ P₀ ∩ I.approvals i, μ q / max (projectValue I μ q) (w i)
      ≤ ∑ i, ∑ q ∈ P₀ ∩ I.approvals i, I.cost q / ((supporters I q).card : ℝ) :=
        Finset.sum_le_sum fun i _ => hle i
    _ = costSet I P₀ := by
        have : ∀ i, ∑ q ∈ P₀ ∩ I.approvals i, I.cost q / ((supporters I q).card : ℝ) =
            ∑ q ∈ P₀, if i ∈ supporters I q then I.cost q / ((supporters I q).card : ℝ) else 0 := by
          intro i
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext q; simp [supporters]
        simp_rw [this]
        rw [Finset.sum_comm]
        unfold costSet
        apply Finset.sum_congr rfl
        intro q _
        rw [← Finset.sum_filter]
        have hfil : (Finset.univ.filter fun i => i ∈ supporters I q) = supporters I q := by
          ext i; simp
        rw [hfil, Finset.sum_const, nsmul_eq_mul]
        have := hN q
        field_simp
