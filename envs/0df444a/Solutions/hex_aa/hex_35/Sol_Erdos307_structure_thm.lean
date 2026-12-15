-- Prove2me | solution 1 for Erdos307.structure_thm
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:54:17.454215+00:00
-- url     : https://prove2.me/submissions/0bb2beb3-d78d-40c0-8fbc-c012000ccf17

import Mathlib
import Definitions.hex_24.hex_2e.Def_E307_Basic

section
namespace Erdos307

open Finset

@[simp] lemma num_empty : num ∅ = 0 := by simp [num]

lemma num_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) :
    num (insert p S) = p * num S + ∏ t ∈ S, t := by
  unfold num
  rw [sum_insert hp, erase_insert hp, add_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  have hne : s ≠ p := fun h => hp (h ▸ hs)
  rw [erase_insert_of_ne hne.symm, prod_insert (fun h => hp (mem_of_mem_erase h))]

lemma num_cast {S : Finset ℕ} (hS : ∀ s ∈ S, s ≠ 0) :
    (num S : ℚ) = (∏ t ∈ S, (t : ℚ)) * ∑ s ∈ S, (1 : ℚ) / s := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hS p (mem_insert_self p S)
    rw [num_insert hp, prod_insert hp, sum_insert hp]
    push_cast
    rw [ih fun s hs => hS s (mem_insert_of_mem hs)]
    field_simp
    ring

/-- In a pairwise coprime set, `num P` is coprime to every element. -/
lemma num_coprime_mem {P : Finset ℕ} (hP : (P : Set ℕ).Pairwise Nat.Coprime) {p : ℕ}
    (hp : p ∈ P) : Nat.Coprime (num P) p := by
  have hPe : P = insert p (P.erase p) := (insert_erase hp).symm
  rw [hPe, num_insert (notMem_erase p P), Nat.coprime_mul_left_add_left]
  refine Nat.Coprime.prod_left fun i hi => ?_
  exact hP (mem_of_mem_erase hi) hp (ne_of_mem_erase hi)

lemma num_coprime_prod {P : Finset ℕ} (hP : (P : Set ℕ).Pairwise Nat.Coprime) :
    Nat.Coprime (num P) (∏ t ∈ P, t) :=
  Nat.Coprime.prod_right fun _ hp => num_coprime_mem hP hp

end Erdos307
end

open Erdos307
open Finset
theorem solution {P Q : Finset ℕ}
    (hP : (P : Set ℕ).Pairwise Nat.Coprime) (hQ : (Q : Set ℕ).Pairwise Nat.Coprime)
    (hP0 : ∀ p ∈ P, 0 < p) (hQ0 : ∀ q ∈ Q, 0 < q)
    (h : (∑ p ∈ P, (1 : ℚ) / p) * (∑ q ∈ Q, (1 : ℚ) / q) = 1) :
    num P = ∏ t ∈ Q, t ∧ num Q = ∏ t ∈ P, t ∧ Nat.Coprime (∏ t ∈ P, t) (∏ t ∈ Q, t) := by
  set X := ∏ t ∈ P, t
  set Y := ∏ t ∈ Q, t
  have hX : 0 < X := prod_pos hP0
  have hY : 0 < Y := prod_pos hQ0
  -- num P * num Q = X * Y
  have hab : num P * num Q = X * Y := by
    have h1 := num_cast (S := P) fun s hs => (hP0 s hs).ne'
    have h2 := num_cast (S := Q) fun s hs => (hQ0 s hs).ne'
    have : ((num P * num Q : ℕ) : ℚ) = ((X * Y : ℕ) : ℚ) := by
      push_cast
      rw [h1, h2]
      simp only [X, Y]; push_cast
      calc (∏ t ∈ P, (t : ℚ)) * (∑ s ∈ P, (1 : ℚ) / s) * ((∏ t ∈ Q, (t : ℚ)) * ∑ s ∈ Q, (1 : ℚ) / s)
          = (∏ t ∈ P, (t : ℚ)) * (∏ t ∈ Q, (t : ℚ)) *
              ((∑ s ∈ P, (1 : ℚ) / s) * ∑ s ∈ Q, (1 : ℚ) / s) := by ring
        _ = _ := by rw [h, mul_one]
    exact_mod_cast this
  have cP := num_coprime_prod hP
  have cQ := num_coprime_prod hQ
  have haY : num P ∣ Y := cP.dvd_of_dvd_mul_left ⟨num Q, by rw [← hab]⟩
  have hbX : num Q ∣ X := cQ.dvd_of_dvd_mul_left ⟨num P, by rw [mul_comm (num Q), hab]; ring⟩
  have ha_le := Nat.le_of_dvd hY haY
  have hb_le := Nat.le_of_dvd hX hbX
  have ha : num P = Y := by
    refine le_antisymm ha_le ?_
    by_contra hlt
    push Not at hlt
    have : num P * num Q < Y * X :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hlt le_rfl
        (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hab; omega)) (Nat.mul_le_mul le_rfl hb_le)
    rw [hab, mul_comm] at this
    exact lt_irrefl _ this
  have hb : num Q = X := by
    rw [ha] at hab
    exact Nat.eq_of_mul_eq_mul_left hY (by rw [hab]; ring)
  refine ⟨ha, hb, ?_⟩
  rw [← ha]
  exact cP.symm
