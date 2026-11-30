-- Prove2me | solution 1 for SYK.MajoranaSystem.listProduct_mul_generator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:58:14.109549+00:00
-- url     : https://prove2.me/submissions/71fef631-8124-424e-8a43-ef67f3e84aa3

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


section
public section
open scoped BigOperators ComplexConjugate
namespace SYK
namespace MajoranaSystem
variable {N q : ℕ} {A : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
private theorem listProduct_mul (i : Fin N) (l : List (Fin N))
    (h : ∀ j ∈ l, M.ψ j * M.ψ i = -(M.ψ i * M.ψ j)) :
    (l.map M.ψ).prod * M.ψ i =
      ((-1 : ℂ) ^ l.length) • (M.ψ i * (l.map M.ψ).prod) := by
  induction l with
  | nil => simp
  | cons j l ih =>
      have hj : M.ψ j * M.ψ i = -(M.ψ i * M.ψ j) := h j (by simp)
      have hl : ∀ k ∈ l, M.ψ k * M.ψ i = -(M.ψ i * M.ψ k) := by
        intro k hk
        exact h k (by simp [hk])
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      calc
        (M.ψ j * (l.map M.ψ).prod) * M.ψ i =
            M.ψ j * ((l.map M.ψ).prod * M.ψ i) := by rw [mul_assoc]
        _ = M.ψ j * (((-1 : ℂ) ^ l.length) •
            (M.ψ i * (l.map M.ψ).prod)) := by rw [ih hl]
        _ = ((-1 : ℂ) ^ l.length) •
            (M.ψ j * (M.ψ i * (l.map M.ψ).prod)) := by
              rw [Algebra.mul_smul_comm]
        _ = ((-1 : ℂ) ^ l.length) •
            ((M.ψ j * M.ψ i) * (l.map M.ψ).prod) := by rw [mul_assoc]
        _ = ((-1 : ℂ) ^ l.length) •
            (-(M.ψ i * (M.ψ j * (l.map M.ψ).prod))) := by rw [hj, neg_mul, mul_assoc]
        _ = (((-1 : ℂ) ^ l.length) * (-1 : ℂ)) •
            (M.ψ i * (M.ψ j * (l.map M.ψ).prod)) := by
              rw [mul_smul]
              simp
        _ = ((-1 : ℂ) ^ (l.length + 1)) •
            (M.ψ i * (M.ψ j * (l.map M.ψ).prod)) := by rw [pow_succ]
end MajoranaSystem
namespace MajoranaSystem
variable {N q : ℕ} {A : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
end MajoranaSystem
end SYK
end
end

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
    (i : Fin N) (l : List (Fin N)) (hi : i ∉ l) :
    (l.map M.ψ).prod * M.ψ i =
      ((-1 : ℂ) ^ l.length) • (M.ψ i * (l.map M.ψ).prod) := by
  apply M.listProduct_mul
  intro j hj
  exact M.anticommute (fun hji ↦ hi (hji ▸ hj))
end SYK.MajoranaSystem
