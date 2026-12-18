-- Prove2me | solution 1 for MixedPB.mes_run_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:54:54.038293+00:00
-- url     : https://prove2.me/submissions/c92f34f7-3906-4eba-838b-7cdf9a58b134

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p) (s u : MESState n P)
    (h : MESRun I μ s u) (hb : ∀ i, 0 ≤ s.remaining i) :
    s.chosen ⊆ u.chosen ∧ (∀ i, u.remaining i ≤ s.remaining i) ∧ (∀ i, 0 ≤ u.remaining i) := by
  induction h with
  | refl s => exact ⟨subset_rfl, fun _ => le_rfl, hb⟩
  | step s t u p ρ hsel ht hrest ih =>
    have hρ : 0 ≤ ρ := hsel.2.1.1.1
    have htle : ∀ i, t.remaining i ≤ s.remaining i ∧ 0 ≤ t.remaining i := by
      intro i
      subst ht
      simp only [mesNext]
      split_ifs
      · have h1 : 0 ≤ min (s.remaining i) (ρ * μ p) :=
          le_min (hb i) (mul_nonneg hρ (hμ p))
        exact ⟨by linarith, by linarith [min_le_left (s.remaining i) (ρ * μ p)]⟩
      · exact ⟨le_rfl, hb i⟩
    obtain ⟨h1, h2, h3⟩ := ih (fun i => (htle i).2)
    refine ⟨?_, fun i => (h2 i).trans (htle i).1, h3⟩
    have : s.chosen ⊆ t.chosen := by
      subst ht; exact Finset.subset_insert _ _
    exact this.trans h1
