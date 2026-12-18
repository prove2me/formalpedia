-- Prove2me | solution 1 for InterdepComplexity.corollary_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:55:22.318853+00:00
-- url     : https://prove2.me/submissions/f1fee266-5fd0-4a1b-8ad9-6789e271a49a

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Theorems.hex_70.hex_c1.Thm_InterdepComplexity_lemma_2_4

namespace InterdepComplexity.C25
open InterdepComplexity

theorem alloc_of_mem {n k : ℕ} {σ : SignalOrders n k} {x : AllocRule n k}
    (hx : x ∈ truthfulPolytope σ) : IsAllocRule x := by
  refine ⟨fun i s => ⟨hx.1 i s, ?_⟩, hx.2.1⟩
  have := Finset.single_le_sum (f := fun j => x j s) (fun j _ => hx.1 j s) (Finset.mem_univ i)
  simpa [hx.2.1 s] using this

theorem ratioV_nonneg {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (hρ : ∀ i s, 0 < ρ i s)
    (x : AllocRule n k) (hx0 : ∀ i s, 0 ≤ x i s) : 0 ≤ ratioV ρ x := by
  unfold ratioV
  exact Real.iSup_nonneg fun s => by
    have : 0 ≤ ∑ i, x i s * ρ i s := Finset.sum_nonneg fun i _ => mul_nonneg (hx0 i s) (hρ i s).le
    positivity

theorem one_le_ratioV {n k : ℕ} (hk : 0 < k) (ρ : Fin n → Profile n k → ℝ)
    (hρ : ∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) (x : AllocRule n k) (hx : IsAllocRule x) :
    1 ≤ ratioV ρ x := by
  unfold ratioV
  let s0 : Profile n k := fun _ => ⟨0, hk⟩
  have hb : BddAbove (Set.range fun s => 1 / ∑ i, x i s * ρ i s) := Finite.bddAbove_range _
  refine le_trans ?_ (le_ciSup hb s0)
  have hle : ∑ i, x i s0 * ρ i s0 ≤ 1 := by
    calc ∑ i, x i s0 * ρ i s0 ≤ ∑ i, x i s0 :=
          Finset.sum_le_sum fun i _ => by
            nlinarith [(hx.1 i s0).1, (hρ i s0).2]
      _ = 1 := hx.2 s0
  have hpos : 0 < ∑ i, x i s0 * ρ i s0 := by
    have hex : ∃ i ∈ Finset.univ, 0 < x i s0 * ρ i s0 := by
      by_contra h
      push Not at h
      have : ∀ i, x i s0 = 0 := fun i => by
        have h1 := h i (Finset.mem_univ _)
        rcases (hx.1 i s0).1.lt_or_eq with h2 | h2
        · nlinarith [mul_pos h2 (hρ i s0).1]
        · exact h2.symm
      have := hx.2 s0
      simp [‹∀ i, x i s0 = 0›] at this
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hx.1 i s0).1 (hρ i s0).1.le) hex
  rw [le_div_iff₀ hpos]; linarith

theorem main {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (ρ : Fin n → Profile n k → ℝ)
    (hρ : ∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) (σ : SignalOrders n k) :
    1 ≤ optV ρ σ ∧ optV ρ σ ≤ optC ρ σ ∧ optC ρ σ ≤ optD ρ σ := by
  have hρ' : ∀ i s, 0 < ρ i s := fun i s => (hρ i s).1
  -- a deterministic truthful rule: always allocate to agent 0
  let x0 : AllocRule n k := fun i _ => if i = ⟨0, hn⟩ then 1 else 0
  have hx0 : x0 ∈ detTruthful σ := by
    refine ⟨⟨fun i s => by simp only [x0]; split_ifs <;> norm_num, fun s => by simp [x0], ?_⟩,
      fun i s => by simp only [x0]; split_ifs <;> simp⟩
    intro i r t t' _
    simp [x0]
  have hT : (truthfulPolytope σ).Nonempty := ⟨x0, hx0.1⟩
  constructor
  · unfold optV
    exact le_csInf (hT.image _) (by
      rintro _ ⟨x, hx, rfl⟩
      exact one_le_ratioV hk ρ hρ x (alloc_of_mem hx))
  constructor
  · unfold optV optC
    have hbdd : BddBelow (ratioV ρ '' truthfulPolytope σ) :=
      ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact ratioV_nonneg ρ hρ' x hx.1⟩
    exact le_csInf (hT.image _) (by
      rintro _ ⟨x, hx, rfl⟩
      exact le_trans (csInf_le hbdd ⟨x, hx, rfl⟩)
        (InterdepComplexity.lemma_2_4 ρ hρ' x (alloc_of_mem hx)).1)
  · unfold optC optD
    have hbdd : BddBelow (ratioC ρ '' truthfulPolytope σ) :=
      ⟨0, by
        rintro _ ⟨x, hx, rfl⟩
        exact le_trans (ratioV_nonneg ρ hρ' x hx.1)
          (InterdepComplexity.lemma_2_4 ρ hρ' x (alloc_of_mem hx)).1⟩
    exact le_csInf (Set.Nonempty.image _ (⟨x0, hx0⟩ : (detTruthful σ).Nonempty)) (by
      rintro _ ⟨x, hx, rfl⟩
      have heq := (InterdepComplexity.lemma_2_4 ρ hρ' x (alloc_of_mem hx.1)).2 hx.2
      unfold ratioD
      rw [heq]
      exact csInf_le hbdd ⟨x, hx.1, rfl⟩)

end InterdepComplexity.C25

theorem solution {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (ρ : Fin n → InterdepComplexity.Profile n k → ℝ)
    (hρ : ∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) (σ : InterdepComplexity.SignalOrders n k) :
    1 ≤ InterdepComplexity.optV ρ σ ∧ InterdepComplexity.optV ρ σ ≤ InterdepComplexity.optC ρ σ ∧
      InterdepComplexity.optC ρ σ ≤ InterdepComplexity.optD ρ σ :=
  InterdepComplexity.C25.main hn hk ρ hρ σ
