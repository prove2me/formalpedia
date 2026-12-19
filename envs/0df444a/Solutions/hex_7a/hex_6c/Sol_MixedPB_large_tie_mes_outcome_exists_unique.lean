-- Prove2me | solution 1 for MixedPB.large_tie_mes_outcome_exists_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:49:22.881115+00:00
-- url     : https://prove2.me/submissions/46182c7c-b945-4925-b973-2a32eb828348

import Theorems.hex_eb.hex_c7.Thm_MixedPB_large_tie_mes_outcome_exists

set_option autoImplicit false

open MixedPB

namespace MESLargeExU

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

section
variable (I : Instance n P) (μ : P → ℝ) (hinj : Function.Injective I.cost)
include hinj

lemma sel_eq (s : MESState n P) (p q : P) (ρ σ : ℝ) (hp : MESSelectsLarge I μ s p ρ)
    (hq : MESSelectsLarge I μ s q σ) : p = q ∧ ρ = σ := by
  have hρσ : ρ = σ := le_antisymm (hp.1.2.2 q σ hq.1.1 hq.1.2.1) (hq.1.2.2 p ρ hp.1.1 hp.1.2.1)
  have hpq : p = q := hinj (le_antisymm (hq.2 p ρ hp.1.1 hp.1.2.1 hρσ.symm)
    (hp.2 q σ hq.1.1 hq.1.2.1 hρσ))
  exact ⟨hpq, hρσ⟩

omit hinj in
lemma terminal_no_select' (s : MESState n P) (hs : MESTerminal I s) (p : P) (ρ : ℝ)
    (hp : MESSelectsLarge I μ s p ρ) : False := by
  exact absurd hp.1.1.2 (not_le.2 (hs p hp.1.1.1))

lemma unique : ∀ s u, LargeTieMESRun I μ s u → MESTerminal I u →
    ∀ u', LargeTieMESRun I μ s u' → MESTerminal I u' → u = u' := by
  intro s u h
  induction h with
  | refl s =>
      intro hs u' h' _
      cases h' with
      | refl _ => rfl
      | step _ _ _ q σ hq _ _ => exact (terminal_no_select' I μ s hs q σ hq).elim
  | step s t u p ρ hp ht _ ih =>
      intro hu u' h' hu'
      cases h' with
      | refl _ => exact (terminal_no_select' I μ s hu' p ρ hp).elim
      | step _ t' _ q σ hq ht' hrest' =>
          obtain ⟨rfl, rfl⟩ := sel_eq I μ hinj s q p σ ρ hq hp
          rw [ht', ← ht] at hrest'
          exact ih hu u' hrest' hu'

end

end MESLargeExU

open MESLargeExU in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q) (hinj : Function.Injective I.cost)
    (P₀ : Finset P) (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∃! Pstar, IsLargeTieMESOutcome I μ P₀ b Pstar ∧ IsMESOutcome I μ P₀ b Pstar := by
  obtain ⟨⟨T, hT⟩, hM⟩ := large_tie_mes_outcome_exists I μ hμ P₀ b hb
  refine ⟨T, ⟨hT, hM T hT⟩, fun T' hT' => ?_⟩
  obtain ⟨u, hu, hut, rfl⟩ := hT
  obtain ⟨u', hu', hut', rfl⟩ := hT'.1
  rw [unique I μ hinj _ u hu hut u' hu' hut']
