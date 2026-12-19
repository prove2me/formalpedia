-- Prove2me | solution 1 for InterdepComplexity.equation_11_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:16:15.809069+00:00
-- url     : https://prove2.me/submissions/4f011dbc-c529-4b76-ad2b-38e54de0b85d

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents
import Definitions.hex_d3.hex_5d.Def_InterdepComplexity_SaPCost

namespace InterdepComplexity.SaPCostProof
open InterdepComplexity

/-- Facts about the cost ratios of two agents. -/
theorem cr_facts {k : ℕ} (c : Fin 2 → Profile 2 k → ℝ) (hc : ∀ i s, 0 < c i s) :
    (∀ i s, 0 < costRatios c i s ∧ costRatios c i s ≤ 1) ∧
    (∀ s, costRatios c 0 s = 1 ∨ costRatios c 1 s = 1) := by
  have hbdd : ∀ s, BddBelow (Set.range fun j => c j s) := fun s => (Set.finite_range _).bddBelow
  have hle : ∀ i s, (⨅ j, c j s) ≤ c i s := fun i s => ciInf_le (hbdd s) i
  have hpos : ∀ s, 0 < ⨅ j, c j s := by
    intro s
    obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j => c j s)
    rw [← hj]; exact hc j s
  refine ⟨fun i s => ⟨?_, ?_⟩, fun s => ?_⟩
  · unfold costRatios
    exact div_pos (hpos s) (hc i s)
  · unfold costRatios
    rw [div_le_one (hc i s)]
    exact hle i s
  · obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j => c j s)
    fin_cases j
    · left; unfold costRatios; rw [← hj]; exact div_self (ne_of_gt (hc 0 s))
    · right; unfold costRatios; rw [← hj]; exact div_self (ne_of_gt (hc 1 s))

section sap
variable {k : ℕ} (α : ℝ) (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k)

/-- The term of the supremum. -/
noncomputable def gC (c : Profile 2 k) : ℝ := if ρ 1 c = 1 then 0 else max 0 (lpC α ρ c)

theorem sapC_eq (s : Profile 2 k) :
    sapC α ρ σ s = ⨆ c : {c : Profile 2 k // c = s ∨ Prec σ c s}, gC α ρ c.1 := rfl

instance (s : Profile 2 k) : Nonempty {c : Profile 2 k // c = s ∨ Prec σ c s} :=
  ⟨⟨s, Or.inl rfl⟩⟩

theorem le_sapC (s c : Profile 2 k) (hc : c = s ∨ Prec σ c s) : gC α ρ c ≤ sapC α ρ σ s := by
  rw [sapC_eq]
  exact le_ciSup (f := fun c : {c : Profile 2 k // c = s ∨ Prec σ c s} => gC α ρ c.1)
    (Set.finite_range _).bddAbove ⟨c, hc⟩

theorem sapC_le (s : Profile 2 k) (B : ℝ) (h : ∀ c, (c = s ∨ Prec σ c s) → gC α ρ c ≤ B) :
    sapC α ρ σ s ≤ B := by
  rw [sapC_eq]
  exact ciSup_le fun c => h c.1 c.2

theorem sapC_mono {a b : Profile 2 k} (hab : arc σ a b) : sapC α ρ σ a ≤ sapC α ρ σ b := by
  apply sapC_le
  intro c hc
  apply le_sapC
  by_cases hcb : c = b
  · exact Or.inl hcb
  · right
    refine ⟨?_, hcb⟩
    rcases hc with rfl | hc
    · exact Relation.TransGen.single hab
    · exact Relation.TransGen.tail hc.1 hab

end sap

theorem eq11c {k : ℕ} (c : Fin 2 → Profile 2 k → ℝ) (hc : ∀ i s, 0 < c i s)
    (α : ℝ) (hα : 1 ≤ α)
    (hno : ∀ a b, ¬ IsCostConflictPair (costRatios c) (costOrders c) α a b) :
    sapAllocC α (costRatios c) (costOrders c) ∈ truthfulPolytope (costOrders c) ∧
    ratioC (costRatios c) (sapAllocC α (costRatios c) (costOrders c)) ≤ α := by
  obtain ⟨hρ, hmax⟩ := cr_facts c hc
  set ρ := costRatios c with hρdef
  set σ := costOrders c with hσdef
  have hinv : ∀ i s, 1 ≤ 1 / ρ i s := fun i s => by
    rw [le_div_iff₀ (hρ i s).1]; linarith [(hρ i s).2]
  have hinv1 : ∀ i s, ρ i s ≠ 1 → 1 < 1 / ρ i s := fun i s h => by
    rw [lt_div_iff₀ (hρ i s).1]; linarith [lt_of_le_of_ne (hρ i s).2 h]
  have hlp1 : ∀ s, ρ 1 s ≠ 1 → lpC α ρ s ≤ 1 := by
    intro s h; unfold lpC
    have := hinv1 1 s h
    rw [div_le_one (by linarith)]; linarith
  have hrp0 : ∀ s, ρ 0 s ≠ 1 → 0 ≤ rpC α ρ s := by
    intro s h; unfold rpC
    have := hinv1 0 s h
    apply div_nonneg <;> linarith
  have hg0 : ∀ c, 0 ≤ gC α ρ c := by
    intro c; unfold gC; split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  have hg1 : ∀ c, gC α ρ c ≤ 1 := by
    intro c; unfold gC; split_ifs with h
    · norm_num
    · exact max_le (by norm_num) (hlp1 c h)
  have hs0 : ∀ s, 0 ≤ sapC α ρ σ s := fun s =>
    (hg0 s).trans (le_sapC α ρ σ s s (Or.inl rfl))
  have hs1 : ∀ s, sapC α ρ σ s ≤ 1 := fun s => sapC_le α ρ σ s 1 (fun c _ => hg1 c)
  have hx0 : ∀ s, sapAllocC α ρ σ 0 s = sapC α ρ σ s := fun s => by simp [sapAllocC]
  have hx1 : ∀ s, sapAllocC α ρ σ 1 s = 1 - sapC α ρ σ s := fun s => by simp [sapAllocC]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i s
    fin_cases i
    · show 0 ≤ sapAllocC α ρ σ 0 s
      rw [hx0]; exact hs0 s
    · show 0 ≤ sapAllocC α ρ σ 1 s
      rw [hx1]; linarith [hs1 s]
  · intro s
    rw [Fin.sum_univ_two, hx0, hx1]; ring
  · intro i r t t' h
    fin_cases i
    · show sapAllocC α ρ σ 0 (join 0 t r) ≤ sapAllocC α ρ σ 0 (join 0 t' r)
      rw [hx0, hx0]
      exact sapC_mono α ρ σ (Or.inl ⟨r, t, t', h, rfl, rfl⟩)
    · show sapAllocC α ρ σ 1 (join 1 t r) ≤ sapAllocC α ρ σ 1 (join 1 t' r)
      rw [hx1, hx1]
      have := sapC_mono α ρ σ (a := join 1 t' r) (b := join 1 t r) (Or.inr ⟨r, t, t', h, rfl, rfl⟩)
      linarith
  · unfold ratioC
    refine Real.iSup_le (fun s => ?_) (by linarith)
    rw [Fin.sum_univ_two, hx0, hx1, div_eq_mul_one_div (sapC α ρ σ s),
      div_eq_mul_one_div (1 - sapC α ρ σ s)]
    set x := sapC α ρ σ s with hx
    set A := 1 / ρ 0 s with hA
    set B := 1 / ρ 1 s with hB
    rcases hmax s with h0 | h1
    · have hA1 : A = 1 := by rw [hA, h0]; norm_num
      rw [hA1]
      by_cases h1 : ρ 1 s = 1
      · have hB1 : B = 1 := by rw [hB, h1]; norm_num
        rw [hB1]; linarith
      · have hBg := hinv1 1 s h1
        have hlx : lpC α ρ s ≤ x := by
          have := le_sapC α ρ σ s s (Or.inl rfl)
          unfold gC at this; rw [if_neg h1] at this
          exact (le_max_right _ _).trans this
        unfold lpC at hlx
        rw [← hB, div_le_iff₀ (by linarith)] at hlx
        nlinarith
    · have hB1 : B = 1 := by rw [hB, h1]; norm_num
      rw [hB1]
      by_cases h0 : ρ 0 s = 1
      · have hA1 : A = 1 := by rw [hA, h0]; norm_num
        rw [hA1]; linarith
      · have hAg := hinv1 0 s h0
        have hxr : x ≤ rpC α ρ s := by
          apply sapC_le
          intro c' hc'
          unfold gC
          split_ifs with hc1
          · exact hrp0 s h0
          · refine max_le (hrp0 s h0) ?_
            rcases hc' with rfl | hc'
            · exact absurd h1 hc1
            · have hnc := hno c' s
              unfold IsCostConflictPair at hnc
              push Not at hnc
              have hle := hnc hc'
              have hu := hinv1 1 c' hc1
              unfold conflictF at hle
              rw [if_neg (fun h => by linarith [h.1])] at hle
              rw [div_le_iff₀ (by linarith)] at hle
              unfold lpC rpC
              rw [← hA, div_le_div_iff₀ (by linarith) (by linarith)]
              nlinarith
        unfold rpC at hxr
        rw [← hA, le_div_iff₀ (by linarith)] at hxr
        nlinarith

end InterdepComplexity.SaPCostProof

open InterdepComplexity in
theorem solution {k : ℕ} (c : Fin 2 → Profile 2 k → ℝ) (hc : ∀ i s, 0 < c i s)
    (α : ℝ) (hα : 1 ≤ α)
    (hno : ∀ a b, ¬ IsCostConflictPair (costRatios c) (costOrders c) α a b) :
    sapAllocC α (costRatios c) (costOrders c) ∈ truthfulPolytope (costOrders c) ∧
    ratioC (costRatios c) (sapAllocC α (costRatios c) (costOrders c)) ≤ α :=
  InterdepComplexity.SaPCostProof.eq11c c hc α hα hno
