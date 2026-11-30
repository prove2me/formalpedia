-- Prove2me | solution 1 for ascPochhammer_eval_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:40.235296+00:00
-- url     : https://prove2.me/submissions/b86a576d-e308-42db-9e87-52fe30c1d7c3

module
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Binomial
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Theorems.hex_92.hex_a7.Thm_ascPochhammer_eval_add

set_option autoImplicit true
@[expose] public section
open Finset Polynomial
public section
noncomputable section
variable {R : Type*}
theorem _root_.solution [CommSemiring R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (b : ι → R) (n : ℕ) :
    (ascPochhammer R n).eval (∑ i ∈ s, b i) =
      ∑ m ∈ piAntidiag s n,
        (Nat.multinomial s m : R) *
          ∏ i ∈ s, (ascPochhammer R (m i)).eval (b i) := by
  induction s using Finset.cons_induction generalizing n with
  | empty => cases n <;> simp
  | cons a s ha ih =>
    rw [sum_cons, ascPochhammer_eval_add, piAntidiag_cons ha, sum_disjiUnion]
    refine sum_congr rfl fun p hp ↦ ?_
    have hp' : p.1 + p.2 = n := mem_antidiagonal.mp hp
    simp only [sum_map, addRightEmbedding_apply, Pi.add_apply]
    rw [ih]
    simp_rw [mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hma : m a = 0 := not_imp_comm.1 ((mem_piAntidiag.mp hm).2 a) ha
    have hms : ∑ i ∈ s, m i = p.2 := (mem_piAntidiag.mp hm).1
    set f : ι → ℕ := fun t ↦ m t + if t = a then p.1 else 0
    have hfa : f a = p.1 := by
      change m a + (if a = a then p.1 else 0) = p.1
      simp [hma]
    have hfs : ∀ t ∈ s, f t = m t := by
      intro t ht
      change m t + (if t = a then p.1 else 0) = m t
      simp [ne_of_mem_of_not_mem ht ha]
    have hmult : Nat.multinomial (s.cons a ha) f =
        n.choose p.1 * Nat.multinomial s m := by
      rw [Nat.multinomial_cons ha, hfa, sum_congr rfl hfs, hms, hp',
        Nat.multinomial_congr hfs]
    have hprod :
        ∏ i ∈ s.cons a ha, (ascPochhammer R (f i)).eval (b i) =
          (ascPochhammer R p.1).eval (b a) *
            ∏ i ∈ s, (ascPochhammer R (m i)).eval (b i) := by
      rw [prod_cons, hfa]
      congr 1
      exact prod_congr rfl fun i hi ↦ by rw [hfs i hi]
    change _ =
      (Nat.multinomial (s.cons a ha) f : R) *
        ∏ i ∈ s.cons a ha, (ascPochhammer R (f i)).eval (b i)
    rw [hmult, hprod, Nat.cast_mul]
    ring
