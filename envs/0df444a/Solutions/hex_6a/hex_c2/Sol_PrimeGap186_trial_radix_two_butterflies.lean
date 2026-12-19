-- Prove2me | solution 1 for PrimeGap186.trial_radix_two_butterflies
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:18:03.77276+00:00
-- url     : https://prove2.me/submissions/d28c8761-b1bf-4faa-b69c-8a7f9b667741

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
namespace PrimeGap186.Radix
variable {R : Type} [CommRing R]
def slot : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun n recu k => if k%2 = 0 then recu (k/2) else 2^n + recu (k/2))
def fw : ℕ → R → (ℕ → R) → ℕ → R :=
  Nat.rec (motive := fun _ => R → (ℕ → R) → ℕ → R) (fun _ a _ => a 0)
    (fun n recu x a i => if i < 2^n then
      recu (x^2) (fun j => a j + a (2^n+j)) i else
      recu (x^2) (fun j => (a j - a (2^n+j))*x^j) (i-2^n))
def bw : ℕ → R → (ℕ → R) → ℕ → R :=
  Nat.rec (motive := fun _ => R → (ℕ → R) → ℕ → R) (fun _ a _ => a 0)
    (fun n recu x a i =>
      let j := if i < 2^n then i else i-2^n
      let l := recu (x^2) a j
      let r := recu (x^2) (fun k => a (2^n+k)) j * x^j
      if i < 2^n then l+r else l-r)
lemma evenSlot (n k : ℕ) : slot (n+1) (2*k) = slot n k := by
  change (if (2*k)%2 = 0 then slot n (2*k/2) else 2^n + slot n (2*k/2)) = _
  rw [if_pos (by omega),show 2*k/2 = k by omega]
lemma oddSlot (n k : ℕ) : slot (n+1) (2*k+1) = 2^n + slot n k := by
  change (if (2*k+1)%2 = 0 then slot n ((2*k+1)/2) else 2^n + slot n ((2*k+1)/2)) = _
  rw [if_neg (by omega),show (2*k+1)/2 = k by omega]
lemma rootstep {x : R} {n : ℕ} (h : x^(2^n : ℕ) = -1) :
    n = 0 ∨ (x^2)^(2^(n-1) : ℕ) = -1 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n => right; rw [← pow_mul];simpa [pow_succ'] using h
lemma pair (x : R) (m k : ℕ) (h : x^m = -1) :
    x^(2*k) = (x^2)^k ∧ x^(2*k+1) = (x^2)^k*x ∧
    (x^(2*k))^m = 1 ∧ (x^(2*k+1))^m = -1 := by
  have e : (x^(2*k))^m = 1 := by
    rw [← pow_mul,Nat.mul_comm (2*k),pow_mul,h,pow_mul,neg_one_sq,one_pow]
  exact ⟨pow_mul _ _ _,by rw [pow_succ,pow_mul],e,by rw [pow_succ,mul_pow,e,h,one_mul]⟩
lemma forward (n : ℕ) (x : R) (a : ℕ → R) (k : ℕ)
    (hx : n = 0 ∨ x^(2^(n-1) : ℕ) = -1) (hk : k < 2^n) :
    slot n k < 2^n ∧ fw n x a (slot n k) =
      ∑ j ∈ Finset.range (2^n), a j * (x^k)^j := by
  induction n generalizing x a k with
  | zero =>
    change 0 < 2^0 ∧ a 0 = _
    simp
  | succ n ih =>
    have h : x^(2^n : ℕ) = -1 := hx.resolve_left (by omega)
    rw [pow_succ'] at hk ⊢
    rw [two_mul,Finset.sum_range_add,← Finset.sum_add_distrib]
    let t := k/2
    have ht : t < 2^n := by unfold t;omega
    obtain ⟨pe,po,he,ho⟩ := pair x (2^n) t h
    rcases (show k = 2*t ∨ k = 2*t+1 by unfold t;omega) with eq|eq
    · obtain ⟨hs,hi⟩ := ih (x^2) (fun j => a j + a (2^n+j)) t (rootstep h) ht
      rw [eq,evenSlot]
      refine ⟨by omega,?_⟩
      change (if slot n t < 2^n then fw n (x^2) (fun j => a j + a (2^n+j)) (slot n t)
        else fw n (x^2) (fun j => (a j - a (2^n+j))*x^j) (slot n t-2^n)) = _
      rw [if_pos hs,hi]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add,he,pe]
      ring
    · obtain ⟨hs,hi⟩ := ih (x^2) (fun j => (a j - a (2^n+j))*x^j) t (rootstep h) ht
      rw [eq,oddSlot]
      refine ⟨by omega,?_⟩
      change (if 2^n+slot n t < 2^n then fw n (x^2) (fun j => a j + a (2^n+j)) (2^n+slot n t)
        else fw n (x^2) (fun j => (a j - a (2^n+j))*x^j) (2^n+slot n t-2^n)) = _
      rw [if_neg (by omega),Nat.add_sub_cancel_left,hi]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add (x^(2*t+1)) (2^n) j,ho,po,mul_pow]
      ring
lemma pairsum (f : ℕ → R) (m : ℕ) :
    ∑ k ∈ Finset.range (2*m), f k =
      ∑ k ∈ Finset.range m, (f (2*k) + f (2*k+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring
lemma backward (n : ℕ) (x : R) (a : ℕ → R) (i : ℕ)
    (hx : n = 0 ∨ x^(2^(n-1) : ℕ) = -1) (hi : i < 2^n) :
    bw n x a i = ∑ k ∈ Finset.range (2^n), a (slot n k) * (x^k)^i := by
  induction n generalizing x a i with
  | zero =>
    change a 0 = _
    simp [slot]
  | succ n ih =>
    have h : x^(2^n : ℕ) = -1 := hx.resolve_left (by omega)
    rw [pow_succ'] at hi ⊢
    rw [pairsum]
    let j := if i < 2^n then i else i-2^n
    have hj : j < 2^n := by unfold j; split <;> omega
    change (if i < 2^n then bw n (x^2) a j + bw n (x^2) (fun k => a (2^n+k)) j * x^j
      else bw n (x^2) a j - bw n (x^2) (fun k => a (2^n+k)) j * x^j) = _
    rw [ih _ a j (rootstep h) hj,ih _ (fun k => a (2^n+k)) j (rootstep h) hj, Finset.sum_mul]
    split
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      obtain ⟨pe,po,_,_⟩ := pair x (2^n) k h
      rw [evenSlot,oddSlot,pe,po,mul_pow,show j = i by unfold j;split <;> omega]
      ring
    · rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      obtain ⟨pe,po,he,ho⟩ := pair x (2^n) k h
      have ei : i = 2^n+j := by unfold j;split <;> omega
      rw [evenSlot,oddSlot,ei,pow_add (x^(2*k)) (2^n) j,pow_add (x^(2*k+1)) (2^n) j,
        he,ho,pe,po,mul_pow]
      ring
end PrimeGap186.Radix

open PrimeGap186.Radix
set_option maxHeartbeats 1500000 in
theorem solution {R : Type} [CommRing R] (n : ℕ) (x : R)
    (hx : n = 0 ∨ x^(2^(n-1) : ℕ) = -1) :
    let slot : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
        (fun n recu k => if k%2 = 0 then recu (k/2) else 2^n + recu (k/2))
    let fw : ℕ → R → (ℕ → R) → ℕ → R :=
      Nat.rec (motive := fun _ => R → (ℕ → R) → ℕ → R) (fun _ a _ => a 0)
        (fun n recu x a i => if i < 2^n then
          recu (x^2) (fun j => a j + a (2^n+j)) i else
          recu (x^2) (fun j => (a j - a (2^n+j))*x^j) (i-2^n))
    let bw : ℕ → R → (ℕ → R) → ℕ → R :=
      Nat.rec (motive := fun _ => R → (ℕ → R) → ℕ → R) (fun _ a _ => a 0)
        (fun n recu x a i =>
          let j := if i < 2^n then i else i-2^n
          let l := recu (x^2) a j
          let r := recu (x^2) (fun k => a (2^n+k)) j * x^j
          if i < 2^n then l+r else l-r)
    ∀ (a : ℕ → R) (k : ℕ), k < 2^n →
      slot n k < 2^n ∧
      fw n x a (slot n k) = (∑ j ∈ Finset.range (2^n), a j * (x^k)^j) ∧
      bw n x a k = ∑ j ∈ Finset.range (2^n), a (slot n j) * (x^j)^k := by
  intro s f g a k hk
  obtain ⟨hl,he⟩ := forward n x a k hx hk
  exact ⟨hl,he,backward n x a k hx hk⟩
