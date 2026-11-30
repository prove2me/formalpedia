-- Prove2me | solution 1 for SYK.MajoranaSystem.listProduct_eq_sign_smul_of_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:58:17.520133+00:00
-- url     : https://prove2.me/submissions/5ad4eab1-2b7e-4859-b054-2bb4ed88c95a

module
public import Definitions.hex_d7.hex_52.Def_SYK_Model_Definitions
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Theorems.hex_d1.hex_04.Thm_SYK_MajoranaSystem_anticommute
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
attribute [local simp] SYK.length_orderedIndices



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexConjugate
open SYK
open SYK.MajoranaSystem
variable {N q : ℕ} {A : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
namespace SYK.MajoranaSystem
theorem _root_.solution
    (l₁ l₂ : List (Fin N)) (h : l₁.Perm l₂) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      (l₁.map M.ψ).prod = c • (l₂.map M.ψ).prod := by
  induction h with
  | nil => exact ⟨1, Or.inl rfl, by simp⟩
  | @cons i l₁ l₂ _ ih =>
      obtain ⟨c, hc, heq⟩ := ih
      refine ⟨c, hc, ?_⟩
      simp only [List.map_cons, List.prod_cons]
      rw [heq, Algebra.mul_smul_comm]
  | @swap i j l =>
      by_cases hij : i = j
      · subst j
        exact ⟨1, Or.inl rfl, by simp⟩
      · refine ⟨-1, Or.inr rfl, ?_⟩
        simp only [List.map_cons, List.prod_cons]
        calc
          M.ψ j * (M.ψ i * (l.map M.ψ).prod) =
              (M.ψ j * M.ψ i) * (l.map M.ψ).prod := by rw [mul_assoc]
          _ = (-(M.ψ i * M.ψ j)) * (l.map M.ψ).prod := by
              rw [M.anticommute (Ne.symm hij)]
          _ = (-1 : ℂ) • (M.ψ i * (M.ψ j * (l.map M.ψ).prod)) := by
              simp [mul_assoc]
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
      obtain ⟨c₁, hc₁, heq₁⟩ := ih₁
      obtain ⟨c₂, hc₂, heq₂⟩ := ih₂
      refine ⟨c₁ * c₂, ?_, ?_⟩
      · rcases hc₁ with h₁ | h₁ <;> rcases hc₂ with h₂ | h₂ <;>
          simp [h₁, h₂]
      · rw [heq₁, heq₂, smul_smul]
end SYK.MajoranaSystem
