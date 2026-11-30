-- Prove2me | solution 1 for SYK.MajoranaSystem.interactionOperator_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:00:36.880179+00:00
-- url     : https://prove2.me/submissions/15126d15-0933-46d5-af0b-de07da8d1810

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
public import Theorems.hex_20.hex_cf.Thm_SYK_MajoranaSystem_interactionOperator_star
public import Theorems.hex_44.hex_67.Thm_SYK_MajoranaSystem_psiProduct_star_mul_self
section
public section
open scoped BigOperators ComplexConjugate
namespace SYK
namespace MajoranaSystem
variable {N q : ℕ} {A : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
end MajoranaSystem
private theorem star_phase_mul_self (q : ℕ) :
    star (phase q) * phase q = 1 := by
  change star (Complex.I ^ (q / 2)) * Complex.I ^ (q / 2) = 1
  rw [star_pow, ← mul_pow]
  norm_num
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
    (hq : Even q) (s : InteractionIndex N q) :
    M.interactionOperator s * M.interactionOperator s = 1 := by
  have hstar := M.interactionOperator_star hq s
  calc
    M.interactionOperator s * M.interactionOperator s =
        star (M.interactionOperator s) * M.interactionOperator s := by
          rw [hstar]
    _ = (star (phase q) * phase q) •
        (star (M.psiProduct s) * M.psiProduct s) := by
          rw [interactionOperator, star_smul, smul_mul_smul_comm]
    _ = (star (phase q) * phase q) • (1 : A) := by
          rw [M.psiProduct_star_mul_self]
  rw [star_phase_mul_self, one_smul]
end SYK.MajoranaSystem
