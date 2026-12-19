-- Prove2me | solution 1 for MixedPB.mes_equal_budgets_selects_max_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:06:58.360505+00:00
-- url     : https://prove2.me/submissions/de9023d5-924b-403f-8752-40223fdafdc2

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (s : MESState n P) (β : ℝ) (hβ : ∀ i, s.remaining i = β)
    (p : P) (hpmax : MaxSupportUnselected I s.chosen p)
    (hpaff : I.cost p / ((supporters I p).card : ℝ) ≤ β)
    (r : P) (ρ : ℝ) (hsel : MESSelects I I.cost s r ρ) :
    MaxSupportUnselected I s.chosen r ∧ ρ = 1 / ((supporters I r).card : ℝ) := by
  have hcard : ∀ q, (0 : ℝ) < (supporters I q).card := by
    intro q
    have : (supporters I q).Nonempty := by simpa [supporters] using I.support_nonempty q
    exact_mod_cast this.card_pos
  -- any MES rate of a project q is at least 1/|N_q|
  have hlow : ∀ q σ, MESRate I I.cost s q σ → 1 / ((supporters I q).card : ℝ) ≤ σ := by
    rintro q σ ⟨hσ, hsum⟩
    have hc := I.cost_pos q
    have : I.cost q ≤ (supporters I q).card * (σ * I.cost q) := by
      calc I.cost q = ∑ i ∈ supporters I q, min (s.remaining i) (σ * I.cost q) := hsum.symm
        _ ≤ ∑ i ∈ supporters I q, σ * I.cost q := Finset.sum_le_sum fun i _ => min_le_right _ _
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [div_le_iff₀ (hcard q)]
    nlinarith
  have hcp := I.cost_pos p
  have hNp := hcard p
  -- p is purchasable with least rate 1/|N_p|
  have hpurch : MESPurchasable I s p := by
    refine ⟨hpmax.1, ?_⟩
    unfold SupporterFunds
    simp only [hβ, Finset.sum_const, nsmul_eq_mul]
    rw [div_le_iff₀ hNp] at hpaff
    linarith
  have hrate : IsLeastMESRate I I.cost s p (1 / ((supporters I p).card : ℝ)) := by
    refine ⟨⟨by positivity, ?_⟩, fun q hq => hlow p q hq⟩
    have hmin : ∀ i ∈ supporters I p,
        min (s.remaining i) (1 / ((supporters I p).card : ℝ) * I.cost p) =
          I.cost p / (supporters I p).card := by
      intro i _
      rw [hβ, one_div_mul_eq_div]
      exact min_eq_right hpaff
    rw [Finset.sum_congr rfl hmin, Finset.sum_const, nsmul_eq_mul]
    field_simp
  obtain ⟨⟨hrnot, _⟩, ⟨hrrate, _⟩, hmin⟩ := hsel
  have h1 : ρ ≤ 1 / ((supporters I p).card : ℝ) := hmin p _ hpurch hrate
  have h2 : 1 / ((supporters I r).card : ℝ) ≤ ρ := hlow r ρ hrrate
  have hNr := hcard r
  have hrle : ((supporters I r).card : ℝ) ≤ (supporters I p).card := by
    exact_mod_cast hpmax.2 r hrnot
  have hple : ((supporters I p).card : ℝ) ≤ (supporters I r).card := by
    have := h2.trans h1
    rwa [one_div_le_one_div hNr hNp] at this
  refine ⟨⟨hrnot, fun q hq => ?_⟩, ?_⟩
  · have := hpmax.2 q hq
    have : (supporters I p).card ≤ (supporters I r).card := by exact_mod_cast hple
    omega
  · have heq : ((supporters I r).card : ℝ) = (supporters I p).card := le_antisymm hrle hple
    rw [heq] at h2 ⊢
    exact le_antisymm h1 h2
