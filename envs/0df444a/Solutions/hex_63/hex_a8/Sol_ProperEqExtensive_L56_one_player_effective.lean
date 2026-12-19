-- Prove2me | solution 1 for ProperEqExtensive.L56.one_player_effective
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:25:00.630888+00:00
-- url     : https://prove2.me/submissions/fc7582a4-c616-40c9-a4e1-0349acc738cc

import Mathlib
import Theorems.hex_fc.hex_bc.Thm_ProperEqExtensive_L56_one_player_rate

namespace ProperEqExtensive.OPE

open ProperEqExtensive

lemma encList_sum_le {α : Type} (e : α → List Bool) (l : List α) :
    (l.map (fun a => (e a).length)).sum + l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp [encList]
  | cons a l ih =>
    simp only [encList, List.flatMap_cons, List.length_append, List.length_cons,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

lemma tfdp_m_le (T : TFDP) : T.m ≤ T.enc.length := by
  have h := encList_sum_le encOptNat (List.ofFn fun σ => (T.dec σ).map (fun j : Fin T.k => (j : ℕ)))
  simp only [List.length_ofFn] at h
  simp only [TFDP.enc, List.length_append]
  omega

lemma dim_le (Γ : EFG) : Γ.dim ≤ Γ.enc.length := by
  have h := encList_sum_le id (List.ofFn fun i => (Γ.T i).enc)
  rw [List.map_ofFn, List.sum_ofFn] at h
  have h2 : Γ.dim ≤ ∑ i, ((fun a : List Bool => (id a).length) ∘ fun i => (Γ.T i).enc) i := by
    unfold EFG.dim
    exact Finset.sum_le_sum (fun i _ => tfdp_m_le (Γ.T i))
  simp only [EFG.enc, List.length_append]
  omega

lemma den_le (δ : ℚ) (r : List Bool) : (δ.den : ℚ) ≤ 2 ^ (r ++ encRat δ).length := by
  have h1 : (encNat δ.den).length ≤ (r ++ encRat δ).length := by
    simp [encRat, encInt, encNat]; omega
  have h2 : δ.den < 2 ^ (encNat δ.den).length := by
    have hs : δ.den < 2 ^ (Nat.bits δ.den).length := by
      rw [Nat.size_eq_bits_len]; exact Nat.lt_size_self _
    have : (Nat.bits δ.den).length ≤ (encNat δ.den).length := by simp [encNat]; omega
    exact lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) this)
  have h3 : δ.den ≤ 2 ^ (r ++ encRat δ).length :=
    h2.le.trans (Nat.pow_le_pow_right (by norm_num) h1)
  exact_mod_cast h3

lemma delta_ge (δ : ℚ) (hδ : 0 < δ) (r : List Bool) :
    1 / (2 : ℚ) ^ (r ++ encRat δ).length ≤ δ := by
  have hd := den_le δ r
  have hnum : (1 : ℚ) ≤ δ.num := by exact_mod_cast Rat.num_pos.2 hδ
  have hden : (0 : ℚ) < δ.den := by exact_mod_cast δ.den_pos
  have h0 : 1 / (δ.den : ℚ) ≤ δ := by
    rw [div_le_iff₀ hden, Rat.mul_den_eq_num]; exact hnum
  exact le_trans (one_div_le_one_div_of_le hden hd) h0

lemma nat_bound (L : ℕ) : L ^ 3 * 2 ^ (L + 1) ≤ 2 ^ (2 ^ (L ^ 2 + 2)) := by
  have hL : L < 2 ^ L := Nat.lt_two_pow_self
  have hL2 : L ^ 2 < 2 ^ (L ^ 2) := Nat.lt_two_pow_self
  have e1 : L ^ 3 ≤ 2 ^ (L * 3) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hL.le 3
  have e2 : L * 3 + (L + 1) ≤ 2 ^ (L ^ 2 + 2) := by
    rw [pow_add]; nlinarith
  calc L ^ 3 * 2 ^ (L + 1) ≤ 2 ^ (L * 3) * 2 ^ (L + 1) := Nat.mul_le_mul_right _ e1
    _ = 2 ^ (L * 3 + (L + 1)) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) e2

theorem main : ∃ k : ℕ, ∀ (Γ : EFG), Γ.n = 1 → ∀ (δ : ℚ), 0 < δ → ∀ ε : ℝ, 0 < ε →
    ε ≤ (1 / 2 : ℝ) ^ (2 ^ ((Γ.enc ++ encRat δ).length ^ k + k)) →
    ∀ x : Γ.Profile, Γ.IsEpsSeqProperEqFloor ε x →
      ∃ xs : Γ.Profile, Γ.IsNFProperEqPoint xs ∧ Γ.profDist x xs ≤ δ / 2 := by
  refine ⟨2, fun Γ hΓ δ hδ ε hε hεle x hx => ?_⟩
  obtain ⟨xs, hxs, hd⟩ := L56.one_player_rate Γ hΓ ε hε x hx
  refine ⟨xs, hxs, hd.trans ?_⟩
  have hdim0 : Γ.dim ≤ (Γ.enc ++ encRat δ).length := (dim_le Γ).trans (by simp)
  have hδL0 := delta_ge δ hδ Γ.enc
  have hnat := nat_bound (Γ.enc ++ encRat δ).length
  generalize (Γ.enc ++ encRat δ).length = L at hdim0 hδL0 hnat hεle
  generalize 2 ^ (L ^ 2 + 2) = N at hnat hεle
  have hdim : (Γ.dim : ℝ) ≤ L := by exact_mod_cast hdim0
  have hδL : (1 : ℝ) / 2 ^ L ≤ (δ : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hδL0
    push_cast at this; exact this
  have hreal : (L : ℝ) ^ 3 * 2 ^ (L + 1) ≤ 2 ^ N := by exact_mod_cast hnat
  have h1 : (Γ.dim : ℝ) ^ 3 * ε ≤ (L : ℝ) ^ 3 * (1 / 2 : ℝ) ^ N :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hdim 3) hεle hε.le (by positivity)
  have h2 : (L : ℝ) ^ 3 * (1 / 2 : ℝ) ^ N ≤ 1 / 2 ^ (L + 1) := by
    rw [one_div_pow, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h3 : (1 : ℝ) / 2 ^ (L + 1) ≤ (δ : ℝ) / 2 := by
    rw [pow_succ, ← div_div]; linarith
  have := h1.trans (h2.trans h3)
  exact_mod_cast this

end ProperEqExtensive.OPE

open ProperEqExtensive in
theorem solution : ∃ k : ℕ, ∀ (Γ : EFG), Γ.n = 1 → ∀ (δ : ℚ), 0 < δ → ∀ ε : ℝ, 0 < ε →
    ε ≤ (1 / 2 : ℝ) ^ (2 ^ ((Γ.enc ++ encRat δ).length ^ k + k)) →
    ∀ x : Γ.Profile, Γ.IsEpsSeqProperEqFloor ε x →
      ∃ xs : Γ.Profile, Γ.IsNFProperEqPoint xs ∧ Γ.profDist x xs ≤ δ / 2 :=
  ProperEqExtensive.OPE.main
