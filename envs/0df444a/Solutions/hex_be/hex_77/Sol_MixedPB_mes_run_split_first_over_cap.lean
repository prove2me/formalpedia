-- Prove2me | solution 1 for MixedPB.mes_run_split_first_over_cap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:31:07.025579+00:00
-- url     : https://prove2.me/submissions/dcc23f7a-bb9e-48a9-bd8f-f5b93f96199f

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 ≤ μ q) (N' : Finset (Fin n)) (m : P → ℝ)
    (s u : MESState n P) (h : MESRun I μ s u) :
    (∀ i ∈ N', s.remaining i - u.remaining i ≤
        voterSatisfaction I (fun q => μ q * m q) i u.chosen -
          voterSatisfaction I (fun q => μ q * m q) i s.chosen) ∨
    ∃ (t : MESState n P) (q : P) (ρ : ℝ), MESRun I μ s t ∧ MESRun I μ t u ∧
      MESSelects I μ t q ρ ∧ (N' ∩ supporters I q).Nonempty ∧ m q < ρ ∧
      ∀ i ∈ N', s.remaining i - t.remaining i ≤
        voterSatisfaction I (fun q => μ q * m q) i t.chosen -
          voterSatisfaction I (fun q => μ q * m q) i s.chosen := by
  induction h with
  | refl s => left; intro i _; simp
  | step s t u q ρ hsel ht hrest ih =>
    by_cases hbad : (N' ∩ supporters I q).Nonempty ∧ m q < ρ
    · right
      exact ⟨s, q, ρ, MESRun.refl s, MESRun.step s t u q ρ hsel ht hrest, hsel, hbad.1,
        hbad.2, fun i _ => by simp⟩
    · have hstep : ∀ i ∈ N', s.remaining i - t.remaining i ≤
          voterSatisfaction I (fun q => μ q * m q) i t.chosen -
            voterSatisfaction I (fun q => μ q * m q) i s.chosen := by
        intro i hi
        subst ht
        have hq : q ∉ s.chosen := hsel.1.1
        simp only [voterSatisfaction, mesNext]
        rw [Finset.sum_insert hq]
        by_cases his : i ∈ supporters I q
        · have hqi : q ∈ I.approvals i := by simpa [supporters] using his
          have hrel : (N' ∩ supporters I q).Nonempty := ⟨i, Finset.mem_inter.2 ⟨hi, his⟩⟩
          have hρ : ρ ≤ m q := not_lt.1 fun h => hbad ⟨hrel, h⟩
          simp only [if_pos his, if_pos hqi]
          have h1 := min_le_right (s.remaining i) (ρ * μ q)
          have h2 : ρ * μ q ≤ μ q * m q := by nlinarith [hμ q]
          linarith
        · have hqi : q ∉ I.approvals i := by simpa [supporters] using his
          simp only [if_neg his, if_neg hqi]
          simp
      rcases ih with hall | ⟨t', q', ρ', hrun, hrun', hsel', hrel', hlt, hsp⟩
      · left
        intro i hi
        have := hall i hi; have := hstep i hi
        linarith
      · right
        refine ⟨t', q', ρ', MESRun.step s t t' q ρ hsel ht hrun, hrun', hsel', hrel', hlt,
          fun i hi => ?_⟩
        have := hsp i hi; have := hstep i hi
        linarith
