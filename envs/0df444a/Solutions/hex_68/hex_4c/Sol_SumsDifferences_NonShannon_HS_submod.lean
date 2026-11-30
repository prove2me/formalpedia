-- Prove2me | solution 1 for SumsDifferences.NonShannon.HS_submod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:11.713065+00:00
-- url     : https://prove2.me/submissions/c1d55276-0b1a-4e7c-9879-0ff64999cf5b

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Theorems.hex_3c.hex_82.Thm_SumsDifferences_NonShannon_restr_tup
public import Theorems.hex_1c.hex_07.Thm_SumsDifferences_pushEntropy_eq_of_comp
public import Theorems.hex_97.hex_6d.Thm_SumsDifferences_pushEntropy_submodular


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]
namespace SumsDifferences.NonShannon
theorem _root_.solution {n : ℕ} {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (v : Fin n → ι → G) (S T : Finset (Fin n)) :
    HS s p v (S ∪ T) + HS s p v (S ∩ T) ≤ HS s p v S + HS s p v T := by
  classical
  have key := pushEntropy_submodular hp hsum (tup v S) (tup v (S ∩ T)) (tup v T)
  have e1 : pushEntropy s p (fun i => (tup v S i, tup v (S ∩ T) i, tup v T i)) = HS s p v (S ∪ T) := by
    refine (pushEntropy_eq_of_comp hp (fun f => restr (S ∪ T) (fun j => if j ∈ S then f.1 j else f.2.2 j))
      (fun g => (restr S g, restr (S ∩ T) g, restr T g)) ?_ ?_).symm.trans rfl |>.symm
    · intro i _
      funext j; simp only [restr, tup]
      by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp [hS, hT]
    · intro i _
      simp only [Prod.mk.injEq]
      refine ⟨restr_tup v Finset.subset_union_left i, restr_tup v ?_ i, restr_tup v Finset.subset_union_right i⟩
      exact Finset.inter_subset_left.trans Finset.subset_union_left
  have e2 : pushEntropy s p (fun i => (tup v S i, tup v (S ∩ T) i)) = HS s p v S := by
    refine (pushEntropy_eq_of_comp hp (fun f => f.1) (fun g => (g, restr (S ∩ T) g)) ?_ ?_)
    · intro i _; rfl
    · intro i _; exact Prod.ext rfl (restr_tup v Finset.inter_subset_left i)
  have e3 : pushEntropy s p (fun i => (tup v (S ∩ T) i, tup v T i)) = HS s p v T := by
    refine (pushEntropy_eq_of_comp hp (fun f => f.2) (fun g => (restr (S ∩ T) g, g)) ?_ ?_)
    · intro i _; rfl
    · intro i _; exact Prod.ext (restr_tup v Finset.inter_subset_right i) rfl
  rw [e1, e2, e3] at key
  exact key
end SumsDifferences.NonShannon
