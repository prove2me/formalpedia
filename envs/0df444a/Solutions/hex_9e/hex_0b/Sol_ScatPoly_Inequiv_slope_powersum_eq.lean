-- Prove2me | solution 1 for ScatPoly.Inequiv.slope_powersum_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:09:19.379159+00:00
-- url     : https://prove2.me/submissions/82114ba8-f305-4e0e-b4d1-4ffc4332aaa8

import Mathlib

namespace AuxP1

theorem slope_powersum_aux (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (f : F → F) (hf : ∀ x y, f (x + y) = f x + f y) (m : ℕ) (hm : 0 < m) :
    ∃ T : Finset F, (T : Set F) = {y : F | ∃ x : F, x ≠ 0 ∧ y = f x / x} ∧
      ∑ x : F, (f x / x) ^ m = - ∑ y ∈ T, y ^ m := by
  classical
  have hf0 : f 0 = 0 := by
    have := hf 0 0; simp at this; exact this
  set s : Finset F := Finset.univ.filter (fun x : F => x ≠ 0) with hs
  refine ⟨s.image (fun x => f x / x), ?_, ?_⟩
  · ext y; simp [hs, eq_comm]
  have h0 : ∑ x : F, (f x / x) ^ m = ∑ x ∈ s, (f x / x) ^ m := by
    rw [hs, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : x = 0
    · subst hx; simp [zero_pow hm.ne']
    · simp [hx]
  rw [h0, ← Finset.sum_fiberwise_of_maps_to (g := fun x => f x / x) (t := s.image (fun x => f x / x))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun μ hμ => ?_)
  have hinner : ∑ x ∈ s with f x / x = μ, (f x / x) ^ m = ∑ x ∈ s with f x / x = μ, μ ^ m :=
    Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2])
  rw [hinner, Finset.sum_const, nsmul_eq_mul]
  -- the fiber
  obtain ⟨x₀, hx₀s, hx₀⟩ := Finset.mem_image.1 hμ
  have hx₀ne : x₀ ≠ 0 := (Finset.mem_filter.1 hx₀s).2
  let φ : F →+ F :=
    { toFun := fun x => f x - μ * x
      map_zero' := by simp [hf0]
      map_add' := fun x y => by rw [hf]; ring }
  have hfib : (s.filter (fun x => f x / x = μ)) = (Finset.univ.filter (fun x => φ x = 0)).erase 0 := by
    ext x
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, φ,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, sub_eq_zero]
    constructor
    · rintro ⟨hx, h⟩; refine ⟨hx, ?_⟩; rw [← h]; field_simp
    · rintro ⟨hx, h⟩; refine ⟨hx, ?_⟩; rw [h]; field_simp
  have hcardK : Nat.card φ.ker = (Finset.univ.filter (fun x => φ x = 0)).card := by
    rw [← Nat.card_eq_finsetCard]
    simp [AddMonoidHom.mem_ker]
  obtain ⟨N, -, hN⟩ := FiniteField.card F p
  have hdvd : Nat.card φ.ker ∣ p ^ (N : ℕ) := by
    rw [← hN, ← Nat.card_eq_fintype_card]; exact AddSubgroup.card_addSubgroup_dvd_card _
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hdvd
  have h0mem : (0 : F) ∈ Finset.univ.filter (fun x => φ x = 0) := by simp
  have hx₀mem : x₀ ∈ Finset.univ.filter (fun x => φ x = 0) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, sub_eq_zero]
    rw [← hx₀]; field_simp
  have hcard2 : 2 ≤ (Finset.univ.filter (fun x => φ x = 0)).card := by
    have : ({0, x₀} : Finset F) ⊆ Finset.univ.filter (fun x => φ x = 0) := by
      intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair (Ne.symm hx₀ne)] at h2
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, hcardK, pow_zero] at hj; omega
    · exact h
  rw [hfib, Finset.card_erase_of_mem h0mem, ← hcardK, hj]
  have hpj : ((p ^ j : ℕ) : F) = 0 := by
    rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega)]
  have hpos : 1 ≤ p ^ j := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  rw [Nat.cast_sub hpos, hpj]; ring

theorem slope_powersum_eq (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (f g : F → F) (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y)
    (hset : {y : F | ∃ x : F, x ≠ 0 ∧ y = f x / x} = {y : F | ∃ x : F, x ≠ 0 ∧ y = g x / x})
    (m : ℕ) (hm : 0 < m) :
    ∑ x : F, (f x / x) ^ m = ∑ x : F, (g x / x) ^ m := by
  obtain ⟨T, hT, hTs⟩ := slope_powersum_aux F p f hf m hm
  obtain ⟨T', hT', hTs'⟩ := slope_powersum_aux F p g hg m hm
  have : T = T' := Finset.coe_injective (by rw [hT, hT', hset])
  rw [hTs, hTs', this]

end AuxP1

theorem solution (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (f g : F → F) (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y)
    (hset : {y : F | ∃ x : F, x ≠ 0 ∧ y = f x / x} = {y : F | ∃ x : F, x ≠ 0 ∧ y = g x / x})
    (m : ℕ) (hm : 0 < m) :
    ∑ x : F, (f x / x) ^ m = ∑ x : F, (g x / x) ^ m :=
  AuxP1.slope_powersum_eq F p f g hf hg hset m hm
