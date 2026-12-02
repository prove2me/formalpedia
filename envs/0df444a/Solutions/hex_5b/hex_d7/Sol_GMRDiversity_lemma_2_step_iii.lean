-- Prove2me | solution 1 for GMRDiversity.lemma_2_step_iii
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:03:48.008145+00:00
-- url     : https://prove2.me/submissions/f79e0643-8f53-4af7-bff9-164025bebcd9

import Mathlib
import Definitions.hex_8e.hex_be.Def_ExtremalForrelation_Nonadaptive_Basic
import Definitions.hex_75.hex_8b.Def_GMRDiversity_Nondeg
import Theorems.hex_08.hex_2e.Thm_GMRDiversity_lemma_2_step_i_decomp

section
namespace GMRDiversity.Dev.Alg
open ExtremalForrelation.Nonadaptive

theorem natCard_eq_pow {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Finite M] :
    Nat.card M = 2 ^ Module.finrank (ZMod 2) M := by
  haveI := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2)]
  simp [ZMod.card]

theorem zmod2_add_self (t : ZMod 2) : t + t = 0 := by revert t; decide

theorem vadd_self {n : ℕ} (v : V n) : v + v = 0 := by
  funext k; simp only [Pi.add_apply, Pi.zero_apply]; exact zmod2_add_self _

end GMRDiversity.Dev.Alg
end

section
namespace GMRDiversity
open ExtremalForrelation.Nonadaptive GMRDiversity.Dev.Alg

theorem chk_lemma_2_step_iii {n s w : ℕ} (S : Submodule (ZMod 2) (V n)) (hS : Nondeg S)
    (hs : Module.finrank (ZMod 2) S = s) (x q hstar : V n) (hq : q ∈ S)
    (hstar_def : hstar = x + q) (hstar_mem : hstar ∈ orth S) :
    (∀ hA : V n, q + hA = x ↔ hA = hstar) ∧
    Nat.card {A : V n // A ≠ 0 ∧ A - hstar ∈ S} = (if hstar = 0 then 2 ^ s - 1 else 2 ^ s) ∧
    (1 ≤ s → s ≤ n → 1 / (2 : ℝ) ^ (n - s + 1) ≤ ((2 : ℝ) ^ s - 1) / (2 ^ n - 1)) ∧
    (w ≤ s + 4 → s ≤ n → w ≤ n → n - s ≤ n - w + 4 ∧ 2 ^ (n - s + 1) ≤ 2 ^ (n - w + 5)) ∧
    (2 ≤ n → (2 : ℝ) ^ n / (2 ^ n - 1) < 2) := by
  have hcard : Nat.card S = 2 ^ s := by rw [natCard_eq_pow, hs]
  have hdec := (lemma_2_step_i_decomp S hS).2.2.2.1 hstar hstar_mem
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hA
    constructor
    · intro h
      rw [hstar_def, ← h]
      rw [add_comm q hA, add_assoc, vadd_self, add_zero]
    · intro h
      rw [h, hstar_def, add_comm x q, ← add_assoc, vadd_self, zero_add]
  · by_cases h0 : hstar = 0
    · simp only [h0, if_true, sub_zero]
      haveI := Fintype.ofFinite S
      haveI := Fintype.ofFinite {A : V n // A ≠ 0 ∧ A ∈ S}
      have e : {A : V n // A ≠ 0 ∧ A ∈ S} ≃ {a : S // a ≠ 0} :=
        { toFun := fun A => ⟨⟨A.1, A.2.2⟩, fun h => A.2.1 (congrArg Subtype.val h)⟩
          invFun := fun a => ⟨a.1.1, fun h => a.2 (Subtype.ext h), a.1.2⟩
          left_inv := fun A => rfl
          right_inv := fun a => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hcard]
    · have hnot : (0 : V n) - hstar ∉ S := by
        intro h
        have h1 : hstar ∈ S := by
          have := S.neg_mem h
          simpa using this
        have : hstar ∈ S ⊓ orth S := ⟨h1, hstar_mem⟩
        rw [hS] at this
        exact h0 this
      simp only [h0, if_false]
      rw [← hcard, ← hdec]
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight (fun A => by
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          rintro rfl
          exact hnot h)
  · intro h1 hsn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsn
    have e1 : s + d - s + 1 = d + 1 := by omega
    rw [e1, pow_add (2:ℝ) s d]
    rw [pow_succ (2:ℝ) d]
    have ha : (2 : ℝ) ≤ 2 ^ s := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) h1
    have hb : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have hpos : (0 : ℝ) < 2 ^ s * 2 ^ d - 1 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) hpos]
    nlinarith
  · intro hw hsn hwn
    refine ⟨by omega, pow_le_pow_right₀ (by norm_num) (by omega)⟩
  · intro hn
    have : (4 : ℝ) ≤ 2 ^ n := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    rw [div_lt_iff₀ (by linarith)]
    linarith

end GMRDiversity
end

theorem solution : type_of% @GMRDiversity.chk_lemma_2_step_iii := @GMRDiversity.chk_lemma_2_step_iii
