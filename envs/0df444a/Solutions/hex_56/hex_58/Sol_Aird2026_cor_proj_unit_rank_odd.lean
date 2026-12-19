-- Prove2me | solution 1 for Aird2026.cor_proj_unit_rank_odd
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:26:58.233084+00:00
-- url     : https://prove2.me/submissions/978097ce-002f-4b08-a4e6-32057de3d7ca

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
import Theorems.hex_37.hex_a6.Thm_Aird2026_child_grank_abelian_exp
import Theorems.hex_35.hex_53.Thm_Aird2026_child_projUnit_quot
import Theorems.hex_8c.hex_eb.Thm_Aird2026_child_projUnit_prime_odd

set_option autoImplicit false
open Matrix
open scoped MatrixGroups

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (ho : Odd n) :
    Aird2026.projUnitRank n m = n.primeFactors.sup (fun q => Aird2026.cq q m) := by
  haveI : NeZero m := ⟨by omega⟩
  have hexp : ∀ x : (ZMod m)ˣ ⧸ Aird2026.powSubgroup n m, x ^ n = 1 := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H a =>
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact ⟨a, rfl⟩
  have h1 := Aird2026.child_grank_abelian_exp ((ZMod m)ˣ ⧸ Aird2026.powSubgroup n m) n (by omega) hexp
  unfold Aird2026.projUnitRank
  rw [h1]
  apply Finset.sup_congr rfl
  intro q hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hqn)
  rw [Aird2026.child_projUnit_quot n m q hm hqp hqn _ (MulEquiv.refl _)]
  exact Aird2026.child_projUnit_prime_odd q m hm hqp hq2
