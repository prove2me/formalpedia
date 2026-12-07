-- Prove2me | solution 1 for MatchVec3.lemma_5_1_key
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T10:36:56.865842+00:00
-- url     : https://prove2.me/submissions/b3de7ea7-3f34-461c-a6cc-c7df201ba7b1

import Mathlib
import Definitions.hex_2e.hex_7c.Def_MatchVec3_IsMVFamily
import Definitions.hex_3c.hex_e4.Def_MatchVec3_ResidueStructure
import Definitions.hex_e2.hex_b6.Def_MatchVec3_OffDiagIn

set_option autoImplicit false

namespace MatchVec3

lemma count_cong {m ℓ e : ℕ} [NeZero m] (hℓ : ℓ.Prime) (he : 1 ≤ e) (hdvd : ℓ ^ e ∣ m)
    (x y : ZMod m) (hx1 : ℓ ^ (e - 1) ∣ x.val) (hx2 : ¬ ℓ ^ e ∣ x.val) (hy : ℓ ^ e ∣ y.val)
    (c1 d1 c2 d2 : ℕ) (h : (c1 : ZMod m) * x + d1 * y = c2 * x + d2 * y) :
    (ℓ : ℤ) ∣ (c2 : ℤ) - c1 := by
  have h' := congrArg (ZMod.castHom hdvd (ZMod (ℓ ^ e))) h
  simp only [map_add, map_mul, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val] at h'
  have hy0 : ((y.val : ℕ) : ZMod (ℓ ^ e)) = 0 := (CharP.cast_eq_zero_iff (ZMod (ℓ ^ e)) (ℓ ^ e) _).mpr hy
  rw [hy0, mul_zero, add_zero, mul_zero, add_zero] at h'
  have h2 : (((c1 * x.val : ℕ) : ℤ) : ZMod (ℓ ^ e)) = (((c2 * x.val : ℕ) : ℤ) : ZMod (ℓ ^ e)) := by
    push_cast; exact h'
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
  obtain ⟨r, hr⟩ := hx1
  have hr' : ¬ ℓ ∣ r := by
    rintro ⟨s, rfl⟩
    apply hx2
    rw [hr, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel he]
    exact dvd_mul_right _ _
  have h3 : ((ℓ : ℤ) ^ (e - 1)) * (ℓ : ℤ) ∣ ((ℓ : ℤ) ^ (e - 1)) * (((c2 : ℤ) - c1) * r) := by
    have : (ℓ : ℤ) ^ (e - 1) * ℓ = ((ℓ ^ e : ℕ) : ℤ) := by
      push_cast; rw [← pow_succ, Nat.sub_add_cancel he]
    rw [this]
    have e2 : ((c2 * x.val : ℕ) : ℤ) - ((c1 * x.val : ℕ) : ℤ) = (ℓ : ℤ) ^ (e - 1) * (((c2 : ℤ) - c1) * r) := by
      rw [hr]; push_cast; ring
    rw [← e2]; exact h2
  have hpos : (ℓ : ℤ) ^ (e - 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have h4 := (mul_dvd_mul_iff_left hpos).mp h3
  rcases (Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd h4 with h5 | h5
  · exact h5
  · exact absurd (Int.natCast_dvd_natCast.mp h5) hr'

/-- Sum of a `{α, β}`-valued family as a count combination. -/
lemma sum_two_values {m K : ℕ} (α β : ZMod m) (S : Finset (Fin K)) (f : Fin K → ZMod m)
    (hf : ∀ k ∈ S, f k = α ∨ f k = β) :
    ∑ k ∈ S, f k = ((S.filter fun k => f k = α).card : ZMod m) * α +
      ((S.filter fun k => f k ≠ α).card : ZMod m) * β := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun k => f k = α)]
  congr 1
  · rw [Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2), Finset.sum_const, nsmul_eq_mul]
  · rw [Finset.sum_congr rfl (fun k hk => ((hf k (Finset.mem_filter.mp hk).1).resolve_left
      (Finset.mem_filter.mp hk).2)), Finset.sum_const, nsmul_eq_mul]

lemma alpha_ne_beta {m p q a b : ℕ} {α β : ZMod m} (hstr : ResidueStructure m p q a b α β) :
    α ≠ β := by
  intro h
  apply hstr.α_not_dvd
  rw [h]
  exact (Dvd.intro_left _ rfl).trans hstr.β_dvd

lemma core {m p q a b n K : ℕ} {α β : ZMod m}
    (hstr : ResidueStructure m p q a b α β)
    (U V : Fin K → Fin n → ZMod m) (hfam : IsMVFamily U V) (hoff : OffDiagIn U V α β)
    (A B : Finset (Fin K)) (hA : A.card = q) (hB : B.card = q)
    (hsum : ∑ i ∈ A, U i = ∑ j ∈ B, U j) (i : Fin K) (hiA : i ∈ A) (hiB : i ∉ B) :
    (∀ j ∈ B, U j ⬝ᵥ V i = α) ∧ (∀ k ∈ A, k ≠ i → U k ⬝ᵥ V i = β) := by
  classical
  have hm0 : m ≠ 0 := by
    rw [hstr.m_eq]; exact mul_ne_zero (pow_ne_zero _ hstr.p_prime.ne_zero)
      (pow_ne_zero _ hstr.q_prime.ne_zero)
  haveI : NeZero m := ⟨hm0⟩
  have hαβ := alpha_ne_beta hstr
  set f : Fin K → ZMod m := fun k => U k ⬝ᵥ V i with hf
  have hval : ∀ k, k ≠ i → f k = α ∨ f k = β := fun k hk => hoff k i hk
  have hL : (∑ k ∈ A, U k) ⬝ᵥ V i = ∑ k ∈ A.erase i, f k := by
    rw [_root_.sum_dotProduct, ← Finset.add_sum_erase A _ hiA, hfam.1 i, zero_add]
  have hR : (∑ k ∈ B, U k) ⬝ᵥ V i = ∑ k ∈ B, f k := _root_.sum_dotProduct _ _ _
  have hE := hL.symm.trans ((congrArg (· ⬝ᵥ V i) hsum).trans hR)
  rw [sum_two_values α β _ f (fun k hk => hval k (Finset.ne_of_mem_erase hk)),
    sum_two_values α β _ f (fun k hk => hval k (fun h => hiB (h ▸ hk)))] at hE
  set aA := ((A.erase i).filter fun k => f k = α).card
  set bA := ((A.erase i).filter fun k => f k ≠ α).card
  set aB := (B.filter fun k => f k = α).card
  set bB := (B.filter fun k => f k ≠ α).card
  have hcA : aA + bA = q - 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hiA, hA]
  have hcB : aB + bB = q := by
    rw [Finset.card_filter_add_card_filter_not, hB]
  have hq2 := hstr.q_prime.two_le
  have hp2 := hstr.p_prime.two_le
  have hqm : q ^ b ∣ m := by rw [hstr.m_eq]; exact Dvd.intro_left _ rfl
  have hpm : p ^ a ∣ m := by rw [hstr.m_eq]; exact Dvd.intro _ rfl
  have h1 : (q : ℤ) ∣ (aB : ℤ) - aA :=
    count_cong hstr.q_prime hstr.b_pos hqm α β ((Dvd.intro_left _ rfl).trans hstr.α_dvd)
      hstr.α_not_dvd ((Dvd.intro_left _ rfl).trans hstr.β_dvd) aA bA aB bB hE
  have h2 : (p : ℤ) ∣ (bB : ℤ) - bA := by
    refine count_cong hstr.p_prime hstr.a_pos hpm β α ((Dvd.intro _ rfl).trans hstr.β_dvd)
      hstr.β_not_dvd ((Dvd.intro _ rfl).trans hstr.α_dvd) bA aA bB aB ?_
    rw [add_comm, hE, add_comm]
  obtain ⟨k, hkq⟩ := h1
  have hcA' : (aA : ℤ) + bA = q - 1 := by
    have : aA + bA + 1 = q := by omega
    have : ((aA + bA + 1 : ℕ) : ℤ) = q := by exact_mod_cast this
    push_cast at this; linarith
  have hcB' : (aB : ℤ) + bB = q := by exact_mod_cast hcB
  have hqz : (2 : ℤ) ≤ q := by exact_mod_cast hq2
  have hk0 : 0 ≤ k := by
    by_contra hneg
    have : k ≤ -1 := by omega
    have : (q : ℤ) * k ≤ -q := by nlinarith
    have : (0 : ℤ) ≤ bA := by positivity
    have : (0 : ℤ) ≤ aB := by positivity
    linarith
  have hk1 : k ≤ 1 := by
    by_contra hneg
    have : 2 ≤ k := by omega
    have : (q : ℤ) * 2 ≤ q * k := by nlinarith
    have : (0 : ℤ) ≤ aA := by positivity
    have : (0 : ℤ) ≤ bB := by positivity
    linarith
  have hkk : k = 1 := by
    rcases (show k = 0 ∨ k = 1 by omega) with h0 | h0
    · exfalso
      rw [h0, mul_zero] at hkq
      have hb1 : (bB : ℤ) - bA = 1 := by linarith
      rw [hb1] at h2
      have := Int.eq_one_of_dvd_one (by positivity) h2
      have : p = 1 := by exact_mod_cast this
      omega
    · exact h0
  rw [hkk, mul_one] at hkq
  have haA : aA = 0 := by
    have : (0 : ℤ) ≤ bB := by positivity
    have : (aA : ℤ) = 0 := by linarith
    exact_mod_cast this
  have hbB : bB = 0 := by
    have : (0 : ℤ) ≤ aA := by positivity
    have : (0 : ℤ) ≤ bA := by positivity
    have : (bB : ℤ) = 0 := by linarith
    exact_mod_cast this
  constructor
  · intro j hj
    by_contra hne
    have : j ∈ B.filter fun k => f k ≠ α := Finset.mem_filter.mpr ⟨hj, hne⟩
    have hpos := Finset.card_pos.mpr ⟨j, this⟩
    omega
  · intro k hk hki
    have hmem : k ∈ A.erase i := Finset.mem_erase.mpr ⟨hki, hk⟩
    rcases hval k hki with h | h
    · exfalso
      have : k ∈ (A.erase i).filter fun k => f k = α := Finset.mem_filter.mpr ⟨hmem, h⟩
      have hpos := Finset.card_pos.mpr ⟨k, this⟩
      omega
    · exact h

theorem lemma_5_1_key' {m p q a b n K : ℕ} {α β : ZMod m}
    (hstr : ResidueStructure m p q a b α β)
    (U V : Fin K → Fin n → ZMod m) (hfam : IsMVFamily U V) (hoff : OffDiagIn U V α β)
    (A B : Finset (Fin K)) (hA : A.card = q) (hB : B.card = q) (hAB : A ≠ B)
    (hsum : ∑ i ∈ A, U i = ∑ j ∈ B, U j) :
    Disjoint A B ∧ ∀ i ∈ A, ∀ j ∈ B, U j ⬝ᵥ V i = α := by
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have hex : ∃ j ∈ B, j ∉ A := by
      by_contra hne
      have hsub : B ⊆ A := fun j hj => by
        by_contra hjA; exact hne ⟨j, hj, hjA⟩
      exact hAB (Finset.eq_of_subset_of_card_le hsub (by rw [hA, hB])).symm
    obtain ⟨j, hjB, hjA⟩ := hex
    have hc := core hstr U V hfam hoff B A hB hA hsum.symm j hjB hjA
    have e1 := hc.1 i hiA
    have e2 := hc.2 i hiB (fun h => hjA (h ▸ hiA))
    exact alpha_ne_beta hstr (e1.symm.trans e2)
  refine ⟨hdisj, fun i hi j hj => ?_⟩
  exact (core hstr U V hfam hoff A B hA hB hsum i hi (Finset.disjoint_left.mp hdisj hi)).1 j hj

end MatchVec3

open MatchVec3 in
theorem solution {m p q a b n K : ℕ} {α β : ZMod m}
    (hstr : ResidueStructure m p q a b α β)
    (U V : Fin K → Fin n → ZMod m) (hfam : IsMVFamily U V) (hoff : OffDiagIn U V α β)
    (A B : Finset (Fin K)) (hA : A.card = q) (hB : B.card = q) (hAB : A ≠ B)
    (hsum : ∑ i ∈ A, U i = ∑ j ∈ B, U j) :
    Disjoint A B ∧ ∀ i ∈ A, ∀ j ∈ B, U j ⬝ᵥ V i = α :=
  lemma_5_1_key' hstr U V hfam hoff A B hA hB hAB hsum

#print axioms solution
