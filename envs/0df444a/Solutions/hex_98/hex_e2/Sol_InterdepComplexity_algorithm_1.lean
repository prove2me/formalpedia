-- Prove2me | solution 1 for InterdepComplexity.algorithm_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:19:14.38299+00:00
-- url     : https://prove2.me/submissions/8306a5e3-4de9-4f52-8bc8-11db3a173765

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents
import Definitions.hex_e8.hex_b0.Def_InterdepComplexity_ZaP

namespace InterdepComplexity.ZaPProof
open InterdepComplexity

theorem zap_mono {k : ℕ} (α : ℝ) (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k)
    {a b : Profile 2 k} (hab : arc σ a b) : zapV α ρ σ a ≤ zapV α ρ σ b := by
  unfold zapV
  by_cases ha : ∃ c, (c = a ∨ Prec σ c a) ∧ ρ 1 c < 1 / α
  · obtain ⟨c, hc, hcr⟩ := ha
    have hb : ∃ c, (c = b ∨ Prec σ c b) ∧ ρ 1 c < 1 / α := by
      refine ⟨c, ?_, hcr⟩
      by_cases hcb : c = b
      · exact Or.inl hcb
      · right
        refine ⟨?_, hcb⟩
        rcases hc with rfl | hc
        · exact Relation.TransGen.single hab
        · exact Relation.TransGen.tail hc.1 hab
    rw [if_pos ⟨c, hc, hcr⟩, if_pos hb]
  · rw [if_neg ha]
    split_ifs <;> norm_num

theorem alg1 {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k)
    (hρ : ∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) (hmax : ∀ s, ρ 0 s = 1 ∨ ρ 1 s = 1)
    (α : ℝ) (hα : 1 ≤ α) (hno : ∀ a b, ¬ IsDetConflictPair ρ σ α a b) :
    zapAlloc α ρ σ ∈ detTruthful σ ∧ ratioD ρ (zapAlloc α ρ σ) ≤ α := by
  have ha0 : 0 < 1 / α := by positivity
  have ha1 : 1 / α ≤ 1 := by rw [div_le_one (by linarith)]; exact hα
  have hx0 : ∀ s, zapAlloc α ρ σ 0 s = zapV α ρ σ s := fun s => by simp [zapAlloc]
  have hx1 : ∀ s, zapAlloc α ρ σ 1 s = 1 - zapV α ρ σ s := fun s => by simp [zapAlloc]
  have h01 : ∀ s, zapV α ρ σ s = 0 ∨ zapV α ρ σ s = 1 := fun s => by
    unfold zapV; split_ifs <;> simp
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i s
    fin_cases i
    · show 0 ≤ zapAlloc α ρ σ 0 s
      rw [hx0]; rcases h01 s with h | h <;> rw [h] <;> norm_num
    · show 0 ≤ zapAlloc α ρ σ 1 s
      rw [hx1]; rcases h01 s with h | h <;> rw [h] <;> norm_num
  · intro s
    rw [Fin.sum_univ_two, hx0, hx1]; ring
  · intro i r t t' h
    fin_cases i
    · show zapAlloc α ρ σ 0 (join 0 t r) ≤ zapAlloc α ρ σ 0 (join 0 t' r)
      rw [hx0, hx0]
      exact zap_mono α ρ σ (Or.inl ⟨r, t, t', h, rfl, rfl⟩)
    · show zapAlloc α ρ σ 1 (join 1 t r) ≤ zapAlloc α ρ σ 1 (join 1 t' r)
      rw [hx1, hx1]
      have := zap_mono α ρ σ (a := join 1 t' r) (b := join 1 t r) (Or.inr ⟨r, t, t', h, rfl, rfl⟩)
      linarith
  · intro i s
    fin_cases i
    · show zapAlloc α ρ σ 0 s = 0 ∨ zapAlloc α ρ σ 0 s = 1
      rw [hx0]; exact h01 s
    · show zapAlloc α ρ σ 1 s = 0 ∨ zapAlloc α ρ σ 1 s = 1
      rw [hx1]; rcases h01 s with h | h <;> rw [h] <;> norm_num
  · unfold ratioD ratioV
    refine Real.iSup_le (fun s => ?_) (by linarith)
    rw [Fin.sum_univ_two, hx0, hx1]
    have key : 1 / α ≤ zapV α ρ σ s * ρ 0 s + (1 - zapV α ρ σ s) * ρ 1 s := by
      unfold zapV
      split_ifs with hex
      · obtain ⟨c, hc, hcr⟩ := hex
        have h0 : 1 / α ≤ ρ 0 s := by
          rcases hc with rfl | hc
          · rcases hmax c with h | h
            · rw [h]; exact ha1
            · rw [h] at hcr; linarith
          · have hnc := hno c s
            unfold IsDetConflictPair at hnc
            push Not at hnc
            have hle := hnc hc
            have hc1 : α < 1 / ρ 1 c := by
              rw [lt_div_iff₀ (hρ 1 c).1]
              rw [lt_div_iff₀ (by linarith)] at hcr
              linarith
            have : 1 / ρ 0 s ≤ α := by
              rcases min_le_iff.1 hle with h | h
              · linarith
              · exact h
            rw [div_le_iff₀ (hρ 0 s).1] at this
            rw [div_le_iff₀ (by linarith)]
            linarith
        linarith
      · push Not at hex
        have := hex s (Or.inl rfl)
        linarith
    have hpos : 0 < zapV α ρ σ s * ρ 0 s + (1 - zapV α ρ σ s) * ρ 1 s := lt_of_lt_of_le ha0 key
    rw [div_le_iff₀ hpos]
    rw [div_le_iff₀ (by linarith)] at key
    linarith

end InterdepComplexity.ZaPProof

open InterdepComplexity in
theorem solution {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k)
    (hρ : ∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) (hmax : ∀ s, ρ 0 s = 1 ∨ ρ 1 s = 1)
    (α : ℝ) (hα : 1 ≤ α) (hno : ∀ a b, ¬ IsDetConflictPair ρ σ α a b) :
    zapAlloc α ρ σ ∈ detTruthful σ ∧ ratioD ρ (zapAlloc α ρ σ) ≤ α :=
  InterdepComplexity.ZaPProof.alg1 ρ σ hρ hmax α hα hno
