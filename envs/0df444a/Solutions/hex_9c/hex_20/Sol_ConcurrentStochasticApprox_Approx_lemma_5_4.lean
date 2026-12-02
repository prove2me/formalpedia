-- Prove2me | solution 1 for ConcurrentStochasticApprox.Approx.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:28:40.794167+00:00
-- url     : https://prove2.me/submissions/19874781-866b-471b-9589-f52231626429

import Mathlib
import Definitions.hex_5c.hex_c7.Def_ConcurrentStochasticApprox_Approx_PowerSeries
import Theorems.hex_f4.hex_35.Thm_ConcurrentStochasticApprox_Approx_lemma_5_3

section
open Finset

namespace ConcurrentStochasticApprox.Approx.Dev.P54
open ConcurrentStochasticApprox.Approx

lemma psVal_append (x y : PSNum) : psVal (x ++ y) = psVal x + psVal y := by
  simp [psVal, List.map_append, List.sum_append]

lemma psVal_neg (x : PSNum) : psVal (x.map fun p => (!p.1, p.2)) = - psVal x := by
  induction x with
  | nil => simp [psVal]
  | cons a l ih =>
    simp only [psVal, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; cases a.1 <;> simp <;> ring

lemma F_add {b : ℕ} {l1 l2 : ℕ} {x y : ℝ} (hx : x ∈ F l1 b) (hy : y ∈ F l2 b) :
    x + y ∈ F (l1 + l2) b := by
  obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hx
  obtain ⟨v, ⟨hv1, hv2⟩, rfl⟩ := hy
  refine ⟨u ++ v, ⟨?_, ?_⟩, psVal_append u v⟩
  · simp; omega
  · intro p hp; rcases List.mem_append.mp hp with h | h
    exacts [hu2 p h, hv2 p h]

lemma F_neg {l b : ℕ} {x : ℝ} (hx : x ∈ F l b) : -x ∈ F l b := by
  obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hx
  refine ⟨u.map fun p => (!p.1, p.2), ⟨by simpa using hu1, ?_⟩, psVal_neg u⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact hu2 q hq

lemma F_mono {l l' b : ℕ} (h : l ≤ l') {x : ℝ} (hx : x ∈ F l b) : x ∈ F l' b := by
  obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hx
  exact ⟨u, ⟨hu1.trans h, hu2⟩, rfl⟩

lemma F_zero (l b : ℕ) : (0:ℝ) ∈ F l b := ⟨[], ⟨by simp, by simp⟩, by simp [psVal]⟩

lemma F_one (b : ℕ) : (1:ℝ) ∈ F 1 b :=
  ⟨[(false, 0)], ⟨by simp, by simpa using Nat.pos_pow_of_pos b (by norm_num)⟩, by simp [psVal]⟩

lemma F_sum {b l : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, f i ∈ F l b) :
    ∑ i ∈ s, f i ∈ F (s.card * l) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F_zero _ _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := F_add (hf a (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert this using 2; ring

end ConcurrentStochasticApprox.Approx.Dev.P54

namespace ConcurrentStochasticApprox.Approx
open Dev.P54

theorem chk_lemma_5_4 (t ℓ B : ℕ) (ht : 1 ≤ t) (hℓ2 : 2 ≤ ℓ) (hℓB : ℓ ≤ 2 ^ B) (μ : Fin t → ℝ)
    (hμ : IsDist μ) (hpat : patience μ < (2 : ℝ) ^ (2 ^ B - ℓ)) :
    ∃ μ' : Fin t → ℝ, μ' ∈ Dset t (t * ℓ) B ∧ supp μ' = supp μ ∧
      relDist μ μ' ≤ ENNReal.ofReal ((t : ℝ) * (2 : ℝ) ^ (1 - (ℓ : ℤ))) := by
  classical
  obtain ⟨hnn, hsum⟩ := hμ
  haveI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (2:ℝ)^(1-(ℓ:ℤ)) := ⟨_, rfl⟩
  rw [← he]
  have he0 : 0 < e := by rw [he]; positivity
  have he1 : e ≤ 1/2 := by
    rw [he]
    have : (2:ℝ)^(1-(ℓ:ℤ)) ≤ (2:ℝ)^(-1:ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa using this
  have hμ1 : ∀ k, μ k ≤ 1 := fun k => by
    rw [← hsum]; exact Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ k)
  have key : ∀ k, 0 < μ k → (2:ℝ)^((ℓ:ℤ) - 2^B) < μ k := by
    intro k hk
    have hp : 1 / μ k ≤ patience μ :=
      le_csSup (Set.toFinite _).bddAbove ⟨k, hk, rfl⟩
    have h1 : 1 / μ k < (2:ℝ)^(2^B - ℓ) := lt_of_le_of_lt hp hpat
    rw [one_div_lt hk (by positivity)] at h1
    have : (2:ℝ)^((ℓ:ℤ) - 2^B) = 1 / 2^(2^B - ℓ) := by
      rw [show ((ℓ:ℤ) - 2^B) = -((2^B - ℓ : ℕ) : ℤ) by push_cast [Nat.cast_sub hℓB]; ring,
        zpow_neg, zpow_natCast, one_div]
    rw [this]; exact h1
  let g : Fin t → ℝ := fun k => if 0 < μ k then trunc ℓ (μ k) else 0
  have g_all : ∀ k, g k ∈ Fplus ℓ B ∧ g k ≤ μ k ∧ (1 - e) * μ k ≤ g k ∧ rel (μ k) (g k) ≤ ENNReal.ofReal e := by
    intro k
    by_cases hk : 0 < μ k
    · obtain ⟨h1, h2, h3, h4⟩ := lemma_5_3 ℓ B (by omega) hℓB (μ k) (key k hk) (hμ1 k)
      rw [← he] at h3 h4
      simp only [g, if_pos hk]
      exact ⟨h1, h2, h4, h3⟩
    · have h0 : μ k = 0 := le_antisymm (not_lt.mp hk) (hnn k)
      simp only [g, if_neg hk, h0]
      refine ⟨⟨F_zero _ _, Set.mem_Ici.mpr (le_refl _)⟩, le_refl _, by simp, ?_⟩
      simp [rel]
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ μ ⟨⟨0, ht⟩, Finset.mem_univ _⟩
  have htj : 1 ≤ (t:ℝ) * μ j := by
    have := Finset.sum_le_card_nsmul Finset.univ μ (μ j) (fun k hk => hj k hk)
    simpa [hsum] using this
  have hμj : 0 < μ j := by
    by_contra h
    have : μ j = 0 := le_antisymm (not_lt.mp h) (hnn j)
    rw [this] at htj; simp at htj; linarith
  set S := ∑ k ∈ Finset.univ.erase j, g k with hS
  let μ' : Fin t → ℝ := fun i => if i = j then 1 - S else g i
  have hsumerase : μ j + ∑ k ∈ Finset.univ.erase j, μ k = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ j), hsum]
  have hlow : μ j ≤ 1 - S := by
    have : ∑ k ∈ Finset.univ.erase j, μ k - S ≥ 0 := by
      rw [hS, ← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg fun k _ => by linarith [(g_all k).2.1]
    linarith
  have hup : 1 - S ≤ μ j + e * (1 - μ j) := by
    have h1 : ∑ k ∈ Finset.univ.erase j, (μ k - g k) ≤ ∑ k ∈ Finset.univ.erase j, e * μ k :=
      Finset.sum_le_sum fun k _ => by nlinarith [(g_all k).2.2.1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    have : ∑ k ∈ Finset.univ.erase j, μ k = 1 - μ j := by linarith
    rw [this] at h1; linarith
  have hμ'j : μ' j = 1 - S := by simp [μ']
  have hμ'i : ∀ i, i ≠ j → μ' i = g i := fun i hi => by simp [μ', hi]
  have hcard : 1 + (t - 1) * ℓ ≤ t * ℓ := by
    obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [hs]; simp; nlinarith
  refine ⟨μ', ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩, ?_, ?_⟩
  · by_cases hi : i = j
    · subst hi; rw [hμ'j]; linarith [hnn i]
    · rw [hμ'i i hi]; exact (Set.mem_Ici.mp (g_all i).1.2)
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hμ'j]
    rw [Finset.sum_congr rfl (fun i hi => hμ'i i (Finset.ne_of_mem_erase hi))]
    simp [hS]
  · by_cases hi : i = j
    · subst hi
      rw [hμ'j]
      refine ⟨F_mono hcard ?_, Set.mem_Ici.mpr (by linarith [hnn i])⟩
      have hSm : S ∈ F ((Finset.univ.erase i).card * ℓ) B :=
        F_sum _ _ fun k _ => (g_all k).1.1
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hSm
      rw [sub_eq_add_neg]
      exact F_add (F_one B) (F_neg hSm)
    · rw [hμ'i i hi]
      exact ⟨F_mono (Nat.le_mul_of_pos_left ℓ (by omega)) (g_all i).1.1, (g_all i).1.2⟩
  · ext i
    simp only [supp, Set.mem_setOf_eq]
    by_cases hi : i = j
    · subst hi; rw [hμ'j]; constructor <;> intro _ <;> linarith
    · rw [hμ'i i hi]
      constructor
      · intro h
        by_contra h'
        have : μ i = 0 := le_antisymm (not_lt.mp h') (hnn i)
        have := (g_all i).2.1; linarith
      · intro h
        nlinarith [(g_all i).2.2.1]
  · unfold relDist
    refine iSup_le fun i => ?_
    have hte : e ≤ (t:ℝ) * e := by nlinarith [(by exact_mod_cast ht : (1:ℝ) ≤ t)]
    by_cases hi : i = j
    · subst hi
      rw [hμ'j]
      unfold rel
      have hp : 0 < 1 - S := by linarith
      rw [if_neg (by intro h; exact hμj.ne' h.1), if_neg (by intro h; rcases h with h | h; exact hμj.ne' h; exact hp.ne' h)]
      apply ENNReal.ofReal_le_ofReal
      have hmax : max (μ i / (1 - S)) ((1 - S) / μ i) = (1 - S) / μ i := by
        apply max_eq_right
        rw [div_le_div_iff₀ hp hμj]; nlinarith
      rw [hmax, div_sub_one hμj.ne', div_le_iff₀ hμj]
      nlinarith
    · rw [hμ'i i hi]
      exact (g_all i).2.2.2.trans (ENNReal.ofReal_le_ofReal hte)

end ConcurrentStochasticApprox.Approx
end

theorem solution : type_of% @ConcurrentStochasticApprox.Approx.chk_lemma_5_4 := @ConcurrentStochasticApprox.Approx.chk_lemma_5_4
