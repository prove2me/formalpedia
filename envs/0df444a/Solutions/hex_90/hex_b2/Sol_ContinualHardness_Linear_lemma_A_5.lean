-- Prove2me | solution 1 for ContinualHardness.Linear.lemma_A_5
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:23:16.577484+00:00
-- url     : https://prove2.me/submissions/8395d795-8247-46b0-8be0-83d137b6de42

import Mathlib
import Definitions.hex_f9.hex_87.Def_ContinualHardness_Linear_Dataset
import Definitions.hex_d7.hex_59.Def_ContinualHardness_Linear_Dict

open ContinualHardness.Linear

namespace CHAux

theorem acc_dict (ε σ : ℝ) (T M : ℕ) (t : Fin T) (f : (Fin T × Fin M → ℝ) → ℤ) :
    acc (dictData ε σ T M t) f =
      ∑ a : Fin T × Fin M → Fin 3, ∑ b : Bool,
        if f (dictPoint σ t a b) = labelOf b then dictWeight ε t a / 2 else 0 := by
  unfold acc dictData
  obtain ⟨H, hH⟩ : ∃ H : (Fin T × Fin M → ℝ) × ℤ → ℝ → ℝ,
      H = fun p a => if f p.1 = p.2 then a else 0 := ⟨_, rfl⟩
  have h0 : ∀ p : (Fin T × Fin M → ℝ) × ℤ, H p 0 = 0 := fun p => by rw [hH]; simp
  have hadd : ∀ (p : (Fin T × Fin M → ℝ) × ℤ) (x y : ℝ), H p (x + y) = H p x + H p y :=
    fun p x y => by rw [hH]; dsimp only; split_ifs <;> simp
  rw [← hH, (Finsupp.sum_finset_sum_index (h := H) h0 hadd).symm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(Finsupp.sum_finset_sum_index (h := H) h0 hadd).symm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finsupp.sum_single_index (h0 _), hH]

theorem weight_sum (ε : ℝ) (T M : ℕ) (t : Fin T) :
    ∑ a : Fin T × Fin M → Fin 3, dictWeight ε t a = 1 := by
  unfold dictWeight
  rw [← Fintype.prod_sum (fun (k : Fin T × Fin M) (x : Fin 3) =>
    if k.1 = t then (if x = 0 then (1 : ℝ) else 0) else dictProb ε T x)]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [Fin.sum_univ_three]
  by_cases hk : k.1 = t
  · simp [hk]
  · simp only [if_neg hk, dictProb]
    simp
    ring

theorem weight_nonneg (ε : ℝ) (T M : ℕ) (hε : 0 < ε) (hεT : ε ≤ T) (t : Fin T)
    (a : Fin T × Fin M → Fin 3) : 0 ≤ dictWeight ε t a := by
  have hT : (0 : ℝ) < T := lt_of_lt_of_le hε hεT
  unfold dictWeight
  refine Finset.prod_nonneg fun k _ => ?_
  by_cases hk : k.1 = t
  · rw [if_pos hk]
    split_ifs <;> norm_num
  · rw [if_neg hk]
    unfold dictProb
    split_ifs
    · rw [sub_nonneg, div_le_one hT]
      exact hεT
    · positivity

theorem good_mass (ε : ℝ) (T M : ℕ) (hε : 0 < ε) (hεT : ε ≤ T) (t : Fin T) (jstar : Fin M) :
    1 - ε ≤ ∑ a : Fin T × Fin M → Fin 3, dictWeight ε t a *
      ∏ k : Fin T × Fin M, (if k.1 ≠ t ∧ k.2 = jstar then (if a k = 0 then (1 : ℝ) else 0) else 1) := by
  have hT : (0 : ℝ) < T := lt_of_lt_of_le hε hεT
  have h1 : ∀ a : Fin T × Fin M → Fin 3, dictWeight ε t a *
      ∏ k : Fin T × Fin M, (if k.1 ≠ t ∧ k.2 = jstar then (if a k = 0 then (1 : ℝ) else 0) else 1) =
      ∏ k : Fin T × Fin M,
        ((if k.1 = t then (if a k = 0 then (1 : ℝ) else 0) else dictProb ε T (a k)) *
          (if k.1 ≠ t ∧ k.2 = jstar then (if a k = 0 then (1 : ℝ) else 0) else 1)) := by
    intro a
    unfold dictWeight
    rw [← Finset.prod_mul_distrib]
  simp only [h1]
  rw [← Fintype.prod_sum (fun (k : Fin T × Fin M) (x : Fin 3) =>
    (if k.1 = t then (if x = 0 then (1 : ℝ) else 0) else dictProb ε T x) *
      (if k.1 ≠ t ∧ k.2 = jstar then (if x = 0 then (1 : ℝ) else 0) else 1))]
  have h2 : ∀ k : Fin T × Fin M, (∑ x : Fin 3,
      (if k.1 = t then (if x = 0 then (1 : ℝ) else 0) else dictProb ε T x) *
        (if k.1 ≠ t ∧ k.2 = jstar then (if x = 0 then (1 : ℝ) else 0) else 1)) =
      if k.1 ≠ t ∧ k.2 = jstar then 1 - ε / T else 1 := by
    intro k
    rw [Fin.sum_univ_three]
    by_cases hk : k.1 = t
    · simp [hk]
    · by_cases hj : k.2 = jstar
      · simp [hk, hj, dictProb]
      · simp [hk, hj, dictProb]
        ring
  simp only [h2]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  obtain ⟨N, hN⟩ : ∃ N : ℕ,
      N = (Finset.univ.filter fun k : Fin T × Fin M => k.1 ≠ t ∧ k.2 = jstar).card := ⟨_, rfl⟩
  rw [← hN]
  have hNT : N ≤ T := by
    rw [hN]
    have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun k : Fin T × Fin M =>
        k.1 ≠ t ∧ k.2 = jstar) (t := (Finset.univ : Finset (Fin T))) Prod.fst
      (fun _ _ => Finset.mem_univ _) (by
        intro k hk k' hk' hkk
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2.2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hk')).2.2
        exact Prod.ext hkk (h1.trans h2.symm))
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hNT' : (N : ℝ) ≤ T := by exact_mod_cast hNT
  have ha : (-2 : ℝ) ≤ -(ε / T) := by
    have : ε / T ≤ 1 := by rw [div_le_one hT]; exact hεT
    linarith
  have hb := one_add_mul_le_pow ha N
  have e : 1 + -(ε / (T : ℝ)) = 1 - ε / T := by ring
  rw [e] at hb
  have hc : (N : ℝ) * (ε / T) ≤ (T : ℝ) * (ε / T) :=
    mul_le_mul_of_nonneg_right hNT' (by positivity)
  have hd : (T : ℝ) * (ε / T) = ε := by field_simp
  linarith

end CHAux

theorem solution (ε σ : ℝ) (T M : ℕ) (hε : 0 < ε) (hεT : ε ≤ T) (hσ : 0 < σ)
    (jstar : Fin M) (t : Fin T) :
    1 - ε ≤ acc (dictData ε σ T M t) (fun x => sgn (∑ t' : Fin T, x (t', jstar))) := by
  simp only [CHAux.acc_dict]
  refine le_trans (CHAux.good_mass ε T M hε hεT t jstar) (Finset.sum_le_sum fun a _ => ?_)
  have hw := CHAux.weight_nonneg ε T M hε hεT t a
  by_cases hG : ∀ t' : Fin T, t' ≠ t → a (t', jstar) = 0
  · have hcorrect : ∀ b : Bool,
        sgn (∑ t' : Fin T, dictPoint σ t a b (t', jstar)) = labelOf b := by
      intro b
      have hsum : ∑ t' : Fin T, dictPoint σ t a b (t', jstar) = ((labelOf b : ℤ) : ℝ) := by
        rw [Finset.sum_eq_single t]
        · unfold dictPoint
          simp
        · intro t' _ ht'
          unfold dictPoint
          simp only [if_neg ht', hG t' ht']
          simp [dictVal]
        · intro h
          exact absurd (Finset.mem_univ t) h
      rw [hsum]
      cases b <;> simp [sgn, labelOf]
    simp only [hcorrect, if_true, Fintype.sum_bool]
    have hind : ∏ k : Fin T × Fin M,
        (if k.1 ≠ t ∧ k.2 = jstar then (if a k = 0 then (1 : ℝ) else 0) else 1) ≤ 1 :=
      Finset.prod_le_one (fun k _ => by split_ifs <;> norm_num)
        (fun k _ => by split_ifs <;> norm_num)
    have := mul_le_mul_of_nonneg_left hind hw
    linarith
  · push_neg at hG
    obtain ⟨t', ht', ha⟩ := hG
    have hind : ∏ k : Fin T × Fin M,
        (if k.1 ≠ t ∧ k.2 = jstar then (if a k = 0 then (1 : ℝ) else 0) else 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (t', jstar)) (by
        rw [if_pos ⟨ht', rfl⟩, if_neg ha])
    rw [hind, mul_zero]
    refine Finset.sum_nonneg fun b _ => ?_
    split_ifs
    · linarith
    · exact le_rfl
