-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.gradNPf_lte
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:37:33.889402+00:00
-- url     : https://prove2.me/submissions/7b6a6bcb-7525-497a-9e1a-64c5f6463a88

import Mathlib
import Definitions.hex_8d.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfC
import Theorems.hex_c7.hex_2e.Thm_Formalism_MainNotions_N_Ln34_gradNPf_unit_one_add
import Theorems.hex_32.hex_d1.Thm_Formalism_MainNotions_N_Ln34_gradNPf_unit_nat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.N.Ln34
open Finset
section GradNPfVal
variable {L O : Type*} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L)
  (hι : Function.Injective ι) (hR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x)
private theorem exists_one_add_pow_eq_one_add_mul_add_sq (a : O) (i : ℕ) :
    ∃ b : O, (1 + a) ^ i = 1 + (i : O) * a + a ^ 2 * b := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨(i : O) + b + b * a, by rw [pow_succ, hb]; push_cast; ring⟩
private theorem exists_geom_sum_one_add_eq_natCast_add_mul (a : O) (n : ℕ) :
    ∃ C : O, ∑ i ∈ range n, (1 + a) ^ i = (n : O) + a * C := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨b, hb⟩ := exists_one_add_pow_eq_one_add_mul_add_sq a n
    exact ⟨C + n + a * b, by rw [sum_range_succ, hC, hb]; push_cast; ring⟩
private theorem exists_geom_sum_one_add_eq_second_order (a : O) (n : ℕ) :
    ∃ B : O, ∑ i ∈ range n, (1 + a) ^ i =
      (n : O) + a * ((∑ i ∈ range n, i : ℕ) : O) + a ^ 2 * B := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨b, hb⟩ := exists_one_add_pow_eq_one_add_mul_add_sq a n
    refine ⟨B + b, ?_⟩
    simp only [sum_range_succ]
    rw [hB, hb]
    push_cast
    ring
end GradNPfVal
end Formalism.MainNotions.N.Ln34
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Finset
variable {L O : Type*} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L)
  (hι : Function.Injective ι) (hR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x)
include hι hR
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (l : ℕ) [hp : Fact l.Prime] (hl2 : l ≠ 2) (hl : v (l : L) = 1)
    (x t : O) (ht : IsUnit t) (hxt : x - 1 = (l : O) * t) :
    ∀ m : ℕ, m ≠ 0 → ∃ ε : O, IsUnit ε ∧ x ^ m - 1 = (l : O) ^ (1 + padicValNat l m) * ε := by
  have lte_isUnit_add_mul_lemma_5 {L : Type _} {O : Type _} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L) (hinj : Function.Injective ι)
      (hRR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x) (lO s c : O) (hl : v (ι lO) = 1)
      (hs : IsUnit s) : IsUnit (s + lO * c) := by
    obtain ⟨u, rfl⟩ := hs
    have h : (u : O) + lO * c = u * (1 + lO * (c * ↑u⁻¹)) := by
      linear_combination (-(lO * c)) * Units.mul_inv u
    rw [h]
    exact u.isUnit.mul (gradNPf_unit_one_add v ι hinj hRR lO _ hl)
  have lte_pow_coprime_step_lemma_6 {L : Type _} {O : Type _} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L) (hinj : Function.Injective ι)
      (hRR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x) (l : ℕ) [hp : Fact l.Prime]
      (hl : v (l : L) = 1) (x t : O) (ht : IsUnit t) (hxt : x - 1 = (l : O) * t) (s : ℕ)
      (hs : ¬ l ∣ s) : ∃ ε : O, IsUnit ε ∧ x ^ s - 1 = (l : O) * ε := by
    have hlO : v (ι (l : O)) = 1 := by rw [_root_.map_natCast]; exact hl
    obtain ⟨C, hC⟩ := exists_geom_sum_one_add_eq_natCast_add_mul (x - 1) s
    have e : 1 + (x - 1) = x := by ring
    rw [e, hxt] at hC
    have hsu : IsUnit (s : O) := gradNPf_unit_nat v ι hinj hRR l hp.out hl s hs
    refine ⟨t * ((s : O) + (l : O) * (t * C)),
      ht.mul (lte_isUnit_add_mul_lemma_5 v ι hinj hRR _ _ _ hlO hsu), ?_⟩
    rw [← geom_sum_mul, hC, hxt]
    ring
  have lte_pow_prime_step_lemma_7 {L : Type _} {O : Type _} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L) (hinj : Function.Injective ι)
      (hRR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x) (l : ℕ) [hp : Fact l.Prime] (hl2 : l ≠ 2)
      (hl : v (l : L) = 1) (y u : O) (hu : IsUnit u) (j : ℕ)
      (hyu : y - 1 = (l : O) ^ (j + 1) * u) :
      ∃ ε : O, IsUnit ε ∧ y ^ l - 1 = (l : O) ^ (j + 2) * ε := by
    have hlO : v (ι (l : O)) = 1 := by rw [_root_.map_natCast]; exact hl
    obtain ⟨k, hk⟩ : ∃ k, l = 2 * k + 1 := by
      rcases hp.out.eq_two_or_odd' with h | h
      · exact absurd h hl2
      · obtain ⟨k, hk⟩ := h
        exact ⟨k, hk⟩
    have hsum : (∑ i ∈ range l, i) = l * k := by
      have h2 : (∑ i ∈ range l, i) * 2 = l * (l - 1) := sum_range_id_mul_two l
      have h3 : l - 1 = 2 * k := by omega
      rw [h3] at h2
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by norm_num)
      rw [h2]
      ring
    obtain ⟨B, hB⟩ := exists_geom_sum_one_add_eq_second_order (y - 1) l
    have e : 1 + (y - 1) = y := by ring
    rw [e, hsum, hyu] at hB
    refine ⟨u * (1 + (l : O) * ((l : O) ^ j * u * (k : O) + ((l : O) ^ j) ^ 2 * u ^ 2 * B)),
      hu.mul (gradNPf_unit_one_add v ι hinj hRR _ _ hlO), ?_⟩
    rw [← geom_sum_mul, hB, hyu]
    push_cast
    ring
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hdvd : l ∣ m
    · obtain ⟨m', rfl⟩ := hdvd
      have hm' : m' ≠ 0 := by
        rintro rfl
        exact hm (mul_zero l)
      have hl1 : 1 < l := hp.out.one_lt
      have hlt : m' < l * m' := by
        have hpos : 0 < m' := Nat.pos_of_ne_zero hm'
        nlinarith
      obtain ⟨ε, hε, he⟩ := ih m' hlt hm'
      obtain ⟨ε', hε', he'⟩ := lte_pow_prime_step_lemma_7 v ι hι hR l hl2 hl (x ^ m') ε hε
        (padicValNat l m') (by rw [he]; ring)
      have hv : padicValNat l (l * m') = padicValNat l m' + 1 := by
        rw [padicValNat.mul hp.out.ne_zero hm']
        first
          | rw [padicValNat_self]; ring
          | rw [padicValNat.self hl1]; ring
          | simp; ring
          | simp
      refine ⟨ε', hε', ?_⟩
      rw [hv, show l * m' = m' * l from Nat.mul_comm l m', pow_mul, he']
      ring
    · obtain ⟨ε, hε, he⟩ := lte_pow_coprime_step_lemma_6 v ι hι hR l hl x t ht hxt m hdvd
      refine ⟨ε, hε, ?_⟩
      rw [padicValNat.eq_zero_of_not_dvd hdvd, he]
      ring
end Formalism.MainNotions.N.Ln34
