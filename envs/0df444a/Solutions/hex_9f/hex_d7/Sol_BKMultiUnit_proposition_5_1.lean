-- Prove2me | solution 1 for BKMultiUnit.proposition_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:02:27.913862+00:00
-- url     : https://prove2.me/submissions/8489d4ac-772b-4d41-b424-7b83e0ddeb73

import Theorems.hex_65.hex_a3.Thm_BKMultiUnit_extremal_fixed_supply_test
import Theorems.hex_64.hex_9b.Thm_BKMultiUnit_truncExp_model
import Theorems.hex_c3.hex_01.Thm_BKMultiUnit_truncGP_model
import Definitions.hex_68.hex_b0.Def_BKMultiUnit_worstClass
import Definitions.hex_ba.hex_65.Def_BKMultiUnit_compComplexity
import Definitions.hex_1f.hex_bc.Def_BKMultiUnit_ccSL

open BKMultiUnit MeasureTheory Set
open scoped ENNReal

private lemma class_test (l : ℝ) (hl : l ∈ Icc (0:ℝ) 1) (s m n k : ℕ) (hs : s ≤ m) (hm : m ≤ n)
    (Γ : ℝ) (hΓ : Γ ∈ Ioc (0:ℝ) 1) :
    (∀ μ ∈ lambdaRegClass l, ENNReal.ofReal Γ * revOPT m n μ ≤ revVCG s (n+k) μ) ↔
    (∀ μ ∈ worstClass l, ENNReal.ofReal Γ * revOPT m n μ ≤ revVCG s (n+k) μ) := by
  constructor
  · intro h μ hμ
    apply h
    by_cases hz : l=0
    · subst l
      simp only [worstClass,if_true] at hμ
      obtain ⟨a,ha,rfl⟩ := hμ
      exact (truncExp_model a ha).1
    · simp only [worstClass,if_neg hz,mem_setOf_eq] at hμ
      obtain ⟨a,ha,hu,rfl⟩ := hμ
      exact (truncGP_model l a ⟨lt_of_le_of_ne hl.1 (Ne.symm hz),hl.2⟩ ha hu).1
  · intro h
    apply (extremal_fixed_supply_test l hl s m n k hs hm Γ hΓ).mpr
    intro a ha he hg
    let T := if l=0 then truncExp a else truncGP l a
    have ht : T ∈ worstClass l ∧ IsMonopolyReserve T a := by
      by_cases hz : l=0
      · subst l
        simp only [T,worstClass,if_true]
        exact ⟨⟨a,⟨ha,he rfl⟩,rfl⟩,(truncExp_model a ⟨ha,he rfl⟩).2.1⟩
      · have hp := lt_of_le_of_ne hl.1 (Ne.symm hz)
        simp only [T,worstClass,if_neg hz,mem_setOf_eq]
        exact ⟨⟨a,ha,hg hp,rfl⟩,(truncGP_model l a ⟨hp,hl.2⟩ ha (hg hp)).2.1⟩
    exact (mul_le_mul_of_nonneg_left (le_iSup₂_of_le a ht.2 le_rfl : revOPTWith m n T a ≤ revOPT m n T) zero_le).trans (h _ ht.1)

theorem solution (lam : ℝ) (hlam : lam ∈ Icc (0:ℝ) 1) (m n : ℕ) (hmn : m ≤ n) (Γ : ℝ) (hΓ : Γ ∈ Ioc (0:ℝ) 1) :
    ccSL m n (lambdaRegClass lam) Γ = ccSL m n (worstClass lam) Γ := by
  unfold ccSL
  congr 1
  funext k
  have H : (∃ s : ℕ, 1 ≤ s ∧ s ≤ m ∧ ∀ μ ∈ lambdaRegClass lam, ENNReal.ofReal Γ * revOPT m n μ ≤ revVCG s (n+k) μ) ↔
      (∃ s : ℕ, 1 ≤ s ∧ s ≤ m ∧ ∀ μ ∈ worstClass lam, ENNReal.ofReal Γ * revOPT m n μ ≤ revVCG s (n+k) μ) := by
    constructor <;> rintro ⟨s,h1,h2,h⟩
    · exact ⟨s,h1,h2,(class_test lam hlam s m n k h2 hmn Γ hΓ).mp h⟩
    · exact ⟨s,h1,h2,(class_test lam hlam s m n k h2 hmn Γ hΓ).mpr h⟩
  rw [H]
