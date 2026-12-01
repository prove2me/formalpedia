-- Prove2me | solution 1 for DetSupportRank.DeterminantSupport.Supplement.claim_4_9
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-01T03:12:02.137702+00:00
-- url     : https://prove2.me/submissions/e97b4f0a-3cc8-4ebb-9451-4368e5cd4f9f

import Definitions.hex_08.hex_73.Def_DetSupportRank_DeterminantSupport_Supplement_Pfaffian
import Definitions.hex_ff.hex_5b.Def_DetSupportRank_DeterminantSupport_Supplement_SpecialMatrices

noncomputable section
open scoped BigOperators
open Classical
namespace DetSupportRank.DeterminantSupport.Supplement

def c9L {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, τ)

theorem c9L_zero {m : ℕ} (τ : Equiv.Perm (Fin m)) : c9L τ 0 = 0 := by
  simp [c9L]

theorem c9L_succ {m : ℕ} (τ : Equiv.Perm (Fin m)) (a : Fin m) : c9L τ a.succ = (τ a).succ := by
  simp [c9L, Equiv.Perm.decomposeFin_symm_apply_succ]

theorem c9L_inj {m : ℕ} : Function.Injective (c9L (m := m)) := by
  intro a b h
  have := Equiv.Perm.decomposeFin.symm.injective h
  simpa using this

theorem c9L_surj {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (h : π 0 = 0) : ∃ τ, c9L τ = π := by
  refine ⟨(Equiv.Perm.decomposeFin π).2, ?_⟩
  have h1 : (Equiv.Perm.decomposeFin π).1 = 0 := by
    have e := Equiv.Perm.decomposeFin_symm_apply_zero (Equiv.Perm.decomposeFin π).1
      (Equiv.Perm.decomposeFin π).2
    rw [Prod.mk.eta, Equiv.symm_apply_apply] at e
    rw [← e, h]
  have := Equiv.Perm.decomposeFin.symm_apply_apply π
  unfold c9L
  rw [← h1]
  exact this

def c9Psi {m : ℕ} (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 2)) :=
  c9L ((Fin.cycleRange i).symm * c9L τ)

theorem c9Psi_zero {m : ℕ} (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    c9Psi i τ 0 = 0 := c9L_zero _

theorem c9Psi_one {m : ℕ} (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    c9Psi i τ ⟨1, by omega⟩ = i.succ := by
  have : (⟨1, by omega⟩ : Fin (m + 2)) = (0 : Fin (m + 1)).succ := Fin.ext (by simp)
  rw [this, c9Psi, c9L_succ]
  simp [c9L_zero, Fin.cycleRange_symm_zero]

theorem c9Psi_ss {m : ℕ} (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (a : Fin m)
    (h : a.val + 2 < m + 2) :
    c9Psi i τ ⟨a.val + 2, h⟩ = (i.succAbove (τ a)).succ := by
  have : (⟨a.val + 2, h⟩ : Fin (m + 2)) = a.succ.succ := Fin.ext (by simp)
  rw [this, c9Psi, c9L_succ]
  simp [c9L_succ, Fin.cycleRange_symm_succ]

theorem c9Psi_lt {m : ℕ} (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (a b : Fin m)
    (ha : a.val + 2 < m + 2) (hb : b.val + 2 < m + 2) :
    c9Psi i τ ⟨a.val + 2, ha⟩ < c9Psi i τ ⟨b.val + 2, hb⟩ ↔ τ a < τ b := by
  rw [c9Psi_ss, c9Psi_ss, Fin.succ_lt_succ_iff, (Fin.strictMono_succAbove i).lt_iff_lt]

theorem c9_match_zero {m : ℕ} (σ : Equiv.Perm (Fin (m + 2))) (hσ : IsMatchingPermutation σ) :
    σ 0 = 0 := by
  by_contra hne
  have hq : σ (σ.symm 0) = 0 := by simp
  set q := σ.symm 0 with hqdef
  have hq0 : q ≠ 0 := by
    intro h; rw [h] at hq; exact hne hq
  have hqpos : 0 < q.val := by
    rcases Nat.eq_zero_or_pos q.val with h | h
    · exact absurd (Fin.ext h) hq0
    · exact h
  by_cases hp : q.val % 2 = 0
  · have := hσ.2 0 q (by simp) hp (by rw [Fin.lt_def]; simpa using hqpos)
    rw [hq] at this
    exact absurd this (Fin.not_lt_zero _)
  · have h1 : q.val - 1 + 1 < m + 2 := by omega
    have := hσ.1 ⟨q.val - 1, by omega⟩ (by (try simp) <;> omega) h1
    have hqq : (⟨q.val - 1 + 1, h1⟩ : Fin (m + 2)) = q := Fin.ext (by (try simp) <;> omega)
    simp only [] at this
    rw [hqq, hq] at this
    exact absurd this (Fin.not_lt_zero _)

theorem c9Psi_match {m : ℕ} (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    IsMatchingPermutation (c9Psi i τ) ↔ IsMatchingPermutation τ := by
  constructor
  · intro hσ
    constructor
    · intro a ha h
      have := hσ.1 ⟨a.val + 2, by omega⟩ (by (try simp) <;> omega) (by (try simp) <;> omega)
      have e : (⟨(⟨a.val + 2, by omega⟩ : Fin (m + 2)).val + 1, by (try simp) <;> omega⟩ : Fin (m + 2)) =
          ⟨(⟨a.val + 1, h⟩ : Fin m).val + 2, by (try simp) <;> omega⟩ := Fin.ext (by (try simp) <;> omega)
      rw [e, c9Psi_lt] at this
      exact this
    · intro a b ha hb hab
      have := hσ.2 ⟨a.val + 2, by omega⟩ ⟨b.val + 2, by omega⟩ (by (try simp) <;> omega) (by (try simp) <;> omega)
        (by rw [Fin.lt_def] at hab ⊢; simp; omega)
      rwa [c9Psi_lt] at this
  · intro hτ
    constructor
    · intro p hp h
      by_cases hp0 : p.val = 0
      · have e1 : p = 0 := Fin.ext hp0
        have e2 : (⟨p.val + 1, h⟩ : Fin (m + 2)) = ⟨1, by omega⟩ := Fin.ext (by (try simp) <;> omega)
        rw [e2, c9Psi_one, e1, c9Psi_zero]
        exact Fin.succ_pos _
      · have hp2 : 2 ≤ p.val := by omega
        have e1 : p = ⟨(⟨p.val - 2, by omega⟩ : Fin m).val + 2, by (try simp) <;> omega⟩ :=
          Fin.ext (by (try simp) <;> omega)
        have e2 : (⟨p.val + 1, h⟩ : Fin (m + 2)) =
            ⟨(⟨p.val - 2 + 1, by omega⟩ : Fin m).val + 2, by (try simp) <;> omega⟩ :=
          Fin.ext (by (try simp) <;> omega)
        rw [e2]
        conv_lhs => rw [e1]
        rw [c9Psi_lt]
        have := hτ.1 ⟨p.val - 2, by omega⟩ (by (try simp) <;> omega) (by (try simp) <;> omega)
        exact this
    · intro p q hp hq hpq
      by_cases hp0 : p.val = 0
      · have e1 : p = 0 := Fin.ext hp0
        rw [e1, c9Psi_zero]
        rw [Fin.pos_iff_ne_zero]
        intro h0
        rw [← c9Psi_zero i τ] at h0
        have := (c9Psi i τ).injective h0
        rw [this, Fin.lt_def] at hpq
        simp at hpq
      · have hp2 : 2 ≤ p.val := by omega
        rw [Fin.lt_def] at hpq
        have e1 : p = ⟨(⟨p.val - 2, by omega⟩ : Fin m).val + 2, by (try simp) <;> omega⟩ :=
          Fin.ext (by (try simp) <;> omega)
        have e2 : q = ⟨(⟨q.val - 2, by omega⟩ : Fin m).val + 2, by (try simp) <;> omega⟩ :=
          Fin.ext (by (try simp) <;> omega)
        convert (c9Psi_lt i τ ⟨p.val - 2, by omega⟩ ⟨q.val - 2, by omega⟩ (by (try simp) <;> omega)
          (by (try simp) <;> omega)).2
          (hτ.2 _ _ (by (try simp) <;> omega) (by (try simp) <;> omega)
            (by rw [Fin.lt_def]; (try simp) <;> omega)) using 2 <;>
          (apply Fin.ext; (try simp) <;> omega)

theorem c9_sign_L {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (c9L τ) = Equiv.Perm.sign τ := by
  simp [c9L, Equiv.Perm.decomposeFin.symm_sign]

theorem c9_sign_Psi {m : ℕ} (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    ((Equiv.Perm.sign (c9Psi i τ) : ℤˣ) : ℤ) = (-1 : ℤ) ^ i.val * ((Equiv.Perm.sign τ : ℤˣ) : ℤ) := by
  rw [c9Psi, c9_sign_L, Equiv.Perm.sign_mul, c9_sign_L]
  have : Equiv.Perm.sign (Fin.cycleRange i).symm = (-1) ^ i.val := by
    rw [← Equiv.Perm.inv_def, Equiv.Perm.sign_inv, Fin.sign_cycleRange]
  rw [this]
  push_cast
  rfl

theorem c9_step (m : ℕ) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => IsMatchingPermutation σ),
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ)) =
    (∑ i : Fin (m + 1), (-1 : ℤ) ^ i.val) *
      ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin m) => IsMatchingPermutation τ),
        ((Equiv.Perm.sign τ : ℤˣ) : ℤ) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun x _ => c9Psi x.1 x.2)
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hx ⊢
    exact (c9Psi_match x.1 x.2).2 hx
  · intro x _ y _ hxy
    have h1 := congrArg (fun f : Equiv.Perm (Fin (m + 2)) => f ⟨1, by omega⟩) hxy
    simp only [c9Psi_one] at h1
    have hi : x.1 = y.1 := Fin.succ_injective _ h1
    have h2 := c9L_inj hxy
    rw [hi] at h2
    have h3 := c9L_inj (mul_left_cancel h2)
    exact Prod.ext hi h3
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨σ', hσ'⟩ := c9L_surj σ (c9_match_zero σ hσ)
    have h0 : (Fin.cycleRange (σ' 0) * σ') 0 = 0 := by
      rw [Equiv.Perm.mul_apply, Fin.cycleRange_self]
    obtain ⟨τ, hτ⟩ := c9L_surj _ h0
    have hP : c9Psi (σ' 0) τ = σ := by
      rw [c9Psi, hτ, ← hσ']
      congr 1
      ext x
      simp [Equiv.Perm.mul_apply]
    refine ⟨(σ' 0, τ), ?_, hP⟩
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and]
    exact (c9Psi_match _ _).1 (hP ▸ hσ)
  · intro x _
    rw [c9_sign_Psi]

theorem c9_alt (k : ℕ) : (∑ i : Fin (2 * k + 1), (-1 : ℤ) ^ i.val) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i) (2 * k + 1)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Odd.neg_one_pow ⟨k, rfl⟩, Even.neg_one_pow ⟨k + 1, by ring⟩]
    ring

theorem c9_sum (k : ℕ) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsMatchingPermutation σ),
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ)) = 1 := by
  induction k with
  | zero =>
    rw [Finset.filter_true_of_mem (fun σ _ => ⟨fun i => i.elim0, fun i => i.elim0⟩)]
    simp
  | succ k ih =>
    have := c9_step (2 * k)
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, ih, c9_alt] at this
    rw [this]; ring

end DetSupportRank.DeterminantSupport.Supplement

open DetSupportRank.DeterminantSupport.Supplement in
theorem solution {F : Type*} [Field F] (n : ℕ) (he : Even n) :
    pfaffian (denseK F n) = 1 := by
  obtain ⟨k, hk⟩ := he
  have hk2 : n = 2 * k := by omega
  subst hk2
  unfold pfaffian
  rw [if_pos ⟨k, by ring⟩]
  have h1 : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsMatchingPermutation σ),
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : F) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * k) => i.val % 2 = 0),
          (if h : i.val + 1 < 2 * k then denseK F (2 * k) (σ i) (σ ⟨i.val + 1, h⟩) else 0) =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : F) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [Finset.prod_eq_one, mul_one]
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hi1 : i.val + 1 < 2 * k := by omega
    rw [dif_pos hi1]
    unfold denseK
    rw [if_pos (hσ.1 i hi hi1)]
  rw [Finset.sum_congr rfl h1, ← Int.cast_sum, c9_sum k, Int.cast_one]
