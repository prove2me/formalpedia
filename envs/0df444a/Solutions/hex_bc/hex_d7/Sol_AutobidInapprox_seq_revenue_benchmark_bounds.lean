-- Prove2me | solution 1 for AutobidInapprox.seq_revenue_benchmark_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:49:04.332363+00:00
-- url     : https://prove2.me/submissions/dd14c08b-bafc-4f35-9940-a2414c92a14e

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_ea.hex_9e.Thm_AutobidInapprox_seq_optima_attained
import Theorems.hex_4a.hex_2a.Thm_AutobidInapprox_seq_opt_ge_equilibrium
import Theorems.hex_d5.hex_40.Thm_AutobidInapprox_seq_revenue_le_welfare
import Theorems.hex_69.hex_91.Thm_AutobidInapprox_seq_welfare_le_opt

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (β : ℝ)
    (hβ : 0 ≤ β) :
    let R := {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x}
    sSup R ∈ R ∧ (∀ m x, I.IsEquilibrium m x → I.revenue m x ≤ sSup R) ∧
      sSup R ≤ I.optAllocWelfare + Fintype.card N * β := by
  intro R
  obtain ⟨⟨m₁, x₁, h₁, hmax⟩, -⟩ := seq_optima_attained I hV hNR T hT β hβ
  have hsup : sSup R = I.seqRevenue T m₁ x₁ :=
    IsGreatest.csSup_eq ⟨⟨m₁, x₁, h₁, rfl⟩, by
      rintro r ⟨m', x', h', rfl⟩; exact hmax m' x' h'⟩
  refine ⟨hsup ▸ ⟨m₁, x₁, h₁, rfl⟩, fun m x heq =>
    (seq_opt_ge_equilibrium I hV hNR T hT β hβ m x heq).1, ?_⟩
  rw [hsup]
  have h1 := seq_revenue_le_welfare I T β m₁ x₁ h₁
  have h2 := seq_welfare_le_opt I T hT m₁ x₁ h₁.2.1
  linarith
