-- Prove2me | solution 1 for AffineForbiddenCounting.grouped_affine_deletion_count
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:34:20.951805+00:00
-- url     : https://prove2.me/submissions/70657c28-c364-4b9e-8e98-af64b5787c0f

import Definitions.hex_16.hex_3a.Def_B66P0804

open AffineForbiddenCounting

private noncomputable def ind (p : Prop) : ℤ := by classical exact if p then 1 else 0

private theorem mult_ind (p q : Prop) : ind p * ind q = ind (p ∧ q) := by
  classical by_cases h : p <;> by_cases j : q <;> simp [ind,h,j]

private theorem prod_ind {G : Type} [Fintype G] (p : G → Prop) :
    (∏ i, ind (p i)) = ind (∀ i, p i) := by
  classical by_cases h : ∀ i, p i
  · simp [ind,h]
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp h
    rw [show ind (∀ i, p i) = 0 by simp [ind,h]]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ind,hi])

private theorem coord {V : Type} (bad : Finset V) (v : V) :
    (∑ c : Option ↥bad, sign c * ind (agrees c v)) = ind (v ∉ bad) := by
  classical
  rw [Fintype.sum_option]; simp only [agrees,sign,neg_one_mul,Finset.sum_neg_distrib]
  by_cases hv : v ∈ bad
  · let a : ↥bad := ⟨v,hv⟩
    have single : (∑ j : ↥bad, ind (v = j.val)) = 1 := by
      rw [Finset.sum_eq_single a]
      · simp [a,ind]
      · intro b _ hb; have h : v ≠ b.val := fun he => hb (Subtype.ext he.symm); simp [ind,h]
      · simp
    rw [single]; simp [ind,hv]
  · have allzero (a : ↥bad) : ind (v = a.val) = 0 := by
      have ne : v ≠ a.val := fun e => hv (e ▸ a.property)
      simp [ind,ne]
    simp only [allzero,Finset.sum_const_zero]; simp [ind,hv]

theorem solution {G X Y : Type} {V : G → Type} [Fintype G] [DecidableEq G] [Fintype X]
    [AddCommGroup X] [AddCommGroup Y] [∀ i, AddCommGroup (V i)]
    [Module AffineForbiddenCounting.K X] [Module AffineForbiddenCounting.K Y] [∀ i, Module AffineForbiddenCounting.K (V i)]
    (A : X →ₗ[AffineForbiddenCounting.K] Y) (b : Y) (L : (i : G) → X →ₗ[AffineForbiddenCounting.K] V i)
    (d : (i : G) → V i) (bad : (i : G) → Finset (V i)) :
    AffineForbiddenCounting.count (fun x => A x = b ∧ ∀ i, L i x + d i ∉ bad i) =
      ∑ c : AffineForbiddenCounting.Choice bad, (∏ i, AffineForbiddenCounting.sign (c i)) *
        AffineForbiddenCounting.count (fun x => A x = b ∧ ∀ i, AffineForbiddenCounting.agrees (c i) (L i x + d i)) ∧
    Fintype.card (AffineForbiddenCounting.Choice bad) = ∏ i, ((bad i).card + 1) := by
  classical
  constructor
  · have factor (x : X) : ind (A x = b ∧ ∀ i, L i x + d i ∉ bad i) =
        ∑ c : Choice bad, (∏ i, sign (c i)) * ind (A x = b ∧ ∀ i, agrees (c i) (L i x + d i)) := by
      rw [← mult_ind, ← prod_ind]
      conv_lhs => arg 2; arg 2; ext i; rw [←coord]
      rw [Fintype.prod_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _
      rw [Finset.prod_mul_distrib,prod_ind,←mult_ind,mul_left_comm]
    change (∑ x, ind _) = ∑ c : Choice bad, (∏ i, sign (c i)) * ∑ x, ind _
    calc
      _ = ∑ x : X, ∑ c : Choice bad, (∏ i, sign (c i)) * ind (A x = b ∧ ∀ i, agrees (c i) (L i x + d i)) := Finset.sum_congr rfl (fun x _ => factor x)
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  · simp [Choice,Fintype.card_pi]
