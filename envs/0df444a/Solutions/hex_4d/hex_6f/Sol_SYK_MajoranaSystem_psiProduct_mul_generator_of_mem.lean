-- Prove2me | solution 1 for SYK.MajoranaSystem.psiProduct_mul_generator_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:58:51.005263+00:00
-- url     : https://prove2.me/submissions/efa9251e-ea00-41c7-ae51-3dcf390ce2f7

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
public import Theorems.hex_ac.hex_80.Thm_SYK_MajoranaSystem_listProduct_mul_generator
public import Theorems.hex_b3.hex_f8.Thm_SYK_MajoranaSystem_listProduct_eq_sign_smul_of_perm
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
    (s : InteractionIndex N q) (i : Fin N) (hi : i ∈ s.1) :
    M.psiProduct s * M.ψ i =
      ((-1 : ℂ) ^ (q - 1)) • (M.ψ i * M.psiProduct s) := by
  let l := orderedIndices s
  have hmem : i ∈ l := by simpa [l, orderedIndices] using hi
  have hnodup : l.Nodup := by simp [l, orderedIndices]
  obtain ⟨c, _hsign, hc⟩ := M.listProduct_eq_sign_smul_of_perm l (i :: l.erase i)
    (List.perm_cons_erase hmem)
  simp only [List.map_cons, List.prod_cons] at hc
  have heq : M.psiProduct s = c • (M.ψ i * ((l.erase i).map M.ψ).prod) := hc
  have hanti := M.listProduct_mul_generator i (l.erase i) hnodup.not_mem_erase
  rw [List.length_erase_of_mem hmem, show l.length = q from length_orderedIndices s] at hanti
  rw [heq, Algebra.smul_mul_assoc, mul_assoc, hanti,
    Algebra.mul_smul_comm, Algebra.mul_smul_comm, smul_smul, smul_smul]
  congr 1
  exact mul_comm _ _
end SYK.MajoranaSystem
