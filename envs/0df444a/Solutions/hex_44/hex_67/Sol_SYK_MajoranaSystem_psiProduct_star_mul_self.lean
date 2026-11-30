-- Prove2me | solution 1 for SYK.MajoranaSystem.psiProduct_star_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:00:10.666034+00:00
-- url     : https://prove2.me/submissions/347d77ab-6fe0-47c3-b990-9ec5dfadcd9c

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
public import Theorems.hex_c7.hex_32.Thm_SYK_MajoranaSystem_majorana_sq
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
end MajoranaSystem
namespace MajoranaSystem
variable {N q : ℕ} {A : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
private theorem star_listProduct_mul_self
    (l : List (Fin N)) (hl : l.Nodup) :
    star ((l.map M.ψ).prod) * (l.map M.ψ).prod = 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.prod_cons, star_mul, M.self_adjoint]
      rw [← mul_assoc, mul_assoc (star ((l.map M.ψ).prod)),
        M.majorana_sq, mul_one, ih hl.2]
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
theorem _root_.solution (s : InteractionIndex N q) :
    star (M.psiProduct s) * M.psiProduct s = 1 := by
  apply M.star_listProduct_mul_self
  simp [orderedIndices]
end SYK.MajoranaSystem
