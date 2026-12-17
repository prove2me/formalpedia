-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a060014
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:30:59.524732+00:00
-- url     : https://prove2.me/submissions/5b846ca5-21ce-4e52-9c0e-f7d692bc20f2

import Mathlib
import Definitions.hex_70.hex_a2.Def_Sublemma_Rem_oeis_a060014

set_option autoImplicit false

open Problem

/-! Rotate the new block of symbols. A crossing permutation has a distinguished
old input whose image labels its rotation, so its orbit contributes zero.
For block-preserving permutations the lcm of the two orders gives a finite
recurrence on the divisors of the block size factorial. -/

namespace OrderSums
open Equiv Finset
noncomputable section
variable {A B : Type}

def crossing (s : Perm (A ⊕ B)) : Set A := {x | ∃ b, s (.inl x) = .inr b}
abbrev Mix (A B : Type) := {s : Perm (A ⊕ B) // (crossing s).Nonempty}
abbrev Split (A B : Type) := {s : Perm (A ⊕ B) // ¬(crossing s).Nonempty}

def split (p : Perm A × Perm B) : Split A B := by
  refine ⟨Perm.sumCongrHom A B p, ?_⟩
  rintro ⟨x,b,h⟩
  cases h

theorem split_bij [Fintype A] [Fintype B] : Function.Bijective (@split A B) := by
  constructor
  · exact fun _ _ h => Perm.sumCongrHom_injective (congrArg Subtype.val h)
  · rintro ⟨s,hs⟩
    suffices Set.MapsTo s (Set.range Sum.inl) (Set.range Sum.inl) by
      obtain ⟨p,h⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl this
      exact ⟨p,Subtype.ext h⟩
    rintro _ ⟨x,rfl⟩
    cases h : s (.inl x) with
    | inl a => exact ⟨a,rfl⟩
    | inr b => exact (hs ⟨x,b,h⟩).elim

def anchor (u : {s : Set A // s.Nonempty}) := u.property.choose
def first (s : Mix A B) := anchor ⟨crossing s.val,s.property⟩
def mark (s : Mix A B) := s.property.choose_spec.choose
theorem marked (s : Mix A B) : s.val (.inl (first s)) = .inr (mark s) :=
  s.property.choose_spec.choose_spec

section
variable [AddCommGroup B]

def rot (b : B) : Perm (A ⊕ B) := sumCongr (.refl A) (.addLeft b)

theorem stable (b : B) (s : Perm (A ⊕ B)) :
    crossing ((rot b).permCongr s) = crossing s := by
  ext x
  change (∃ d, rot b (s (.inl x)) = .inr d) ↔ _
  cases h : s (.inl x) <;> simp [crossing,rot,h]

def move (b : B) (s : Mix A B) : Mix A B :=
  ⟨(rot b).permCongr s.val, (stable b s.val).symm ▸ s.property⟩

theorem mark_move (b : B) (s : Mix A B) : mark (move b s) = b + mark s := by
  have h := marked (move b s)
  rw [show first (move b s) = first s from congrArg anchor (Subtype.ext (stable b s.val))] at h
  change rot b (s.val (.inl (first s))) = .inr _ at h
  rw [marked] at h
  exact (Sum.inr.inj h).symm

abbrev Normal (A B : Type) [AddCommGroup B] := {s : Mix A B // mark s = 0}

def spread (u : Normal A B × B) : Mix A B := move u.2 u.1.val

theorem spread_bij : Function.Bijective (@spread A B _) := by
  constructor
  · rintro ⟨s,b⟩ ⟨t,c⟩ h
    have e := congrArg mark h
    simp [spread,mark_move,s.property,t.property] at e
    subst c
    exact Prod.ext (Subtype.ext (Subtype.ext ((rot b).permCongr.injective (congrArg Subtype.val h)))) rfl
  · intro s
    let b := mark s
    refine ⟨(⟨move (-b) s, by simp [mark_move,b]⟩,b), Subtype.ext ?_⟩
    change (rot b).permCongr ((rot (-b)).permCongr s.val) = _
    rw [show rot (-b) = (rot b : Perm (A ⊕ B)).symm by simp [rot]]
    exact (rot b).permCongr.apply_symm_apply s.val

end

def weight {α : Type} (m d : ℕ) (s : Perm α) : ZMod m := (Nat.lcm d (orderOf s) : ℕ)

theorem relabel (e : A ≃ B) (s : Perm A) (m d : ℕ) :
    weight m d (e.permCongr s) = weight m d s := by
  unfold weight
  rw [show orderOf (e.permCongr s) = _ from e.permCongrHom.orderOf_eq s]

theorem mix_zero (A : Type) [Fintype A] (m d : ℕ) [NeZero m] [Fintype (Mix A (Fin m))] :
    ∑ s : Mix A (Fin m), weight m d s.val = 0 := by
  classical
  let e := Equiv.ofBijective _ (spread_bij (A := A) (B := Fin m))
  rw [← e.sum_comp (fun s => weight m d s.val), Fintype.sum_prod_type]
  apply sum_eq_zero
  intro u _
  change ∑ b : Fin m, weight m d ((rot b).permCongr u.val.val) = 0
  simp only [relabel, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

def total (m n d : ℕ) := ∑ s : Perm (Fin n), weight m d s

theorem step (m n d : ℕ) [NeZero m] :
    total m (n+m) d = ∑ t : Perm (Fin m), total m n (Nat.lcm d (orderOf t)) := by
  classical
  let e : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  have h := e.permCongr.sum_comp (weight m d)
  simp only [relabel] at h
  change _ = total m (n+m) d at h
  rw [← h, ← Fintype.sum_subtype_add_sum_subtype (fun s : Perm (Fin n ⊕ Fin m) => (crossing s).Nonempty)]
  rw [mix_zero (Fin n) m d,zero_add]
  let f := Equiv.ofBijective _ (split_bij (A := Fin n) (B := Fin m))
  rw [← f.sum_comp (fun s => weight m d s.val), Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro s _
  change (Nat.lcm d (orderOf (Perm.sumCongrHom _ _ (s,t))) : ZMod m) = _
  rw [orderOf_injective _ Perm.sumCongrHom_injective, Prod.orderOf]
  rw [Nat.lcm_comm (orderOf s) (orderOf t), ← Nat.lcm_assoc]
  rfl

abbrev Divs (m : ℕ) := ↥m.factorial.divisors

end
end OrderSums

open OrderSums Problem Equiv Finset

theorem solution :
    ∀ m : ℕ, 0 < m → ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → a (n + p) ≡ a n [MOD m] := by
  classical
  intro m hm
  let _ : NeZero m := ⟨hm.ne'⟩
  let state (n : ℕ) (i : Fin m) (d : Divs m) := total m (n+i.val) d
  obtain ⟨N,K,hNK,H⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := state) (fun _ => Set.mem_univ _)
  have rep (k : ℕ) (d : Divs m) : total m (K+k) d = total m (N+k) d := by
    induction k using Nat.strong_induction_on generalizing d with
    | h k ih =>
      by_cases h : k < m
      · exact congrFun (congrFun H.symm ⟨k,h⟩) d
      · let j := k-m
        have hj : j+m = k := by dsimp [j]; omega
        rw [← hj, ← Nat.add_assoc, step, ← Nat.add_assoc, step]
        apply sum_congr rfl
        intro t _
        have ht : orderOf t ∣ m.factorial := by
          simpa [Fintype.card_perm] using (orderOf_dvd_card (x := t))
        exact ih j (by omega) ⟨_,Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.mem_divisors.mp d.property).1 ht,
          Nat.factorial_ne_zero _⟩⟩
  refine ⟨N,K-N,by omega,?_⟩
  intro n hn
  have h := rep (n-N) ⟨1,Nat.one_mem_divisors.mpr (Nat.factorial_ne_zero _)⟩
  rw [show K+(n-N) = n+(K-N) by omega, show N+(n-N) = n by omega] at h
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa [total,weight,a] using h
