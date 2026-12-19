-- Prove2me | solution 1 for AirrW2AperiodicEnergy.newman_fourth_moment_ge_3_2
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T08:56:42.567742+00:00
-- url     : https://prove2.me/submissions/7df1dc78-1d12-47db-8c11-d39c9e4bccad

import Mathlib
import Definitions.hex_82.hex_79.Def_AirrW2AperiodicEnergy
set_option autoImplicit false
open AirrW2AperiodicEnergy
namespace AirrW2AperiodicEnergy

theorem sumPrefix_eq {n : Nat} (f : Fin n → Int) : ∀ (m : Nat) (hm : m ≤ n),
    sumPrefix f m hm = ∑ i : Fin m, f (Fin.castLE hm i)
  | 0, _ => by simp [sumPrefix]
  | m + 1, hm => by
    rw [Fin.sum_univ_castSucc]
    simp only [sumPrefix, sumPrefix_eq f m (Nat.le_of_succ_le hm)]
    congr 1

theorem sumAll_eq {n : Nat} (f : Fin n → Int) : sumAll f = ∑ i : Fin n, f i := by
  unfold sumAll
  rw [sumPrefix_eq]
  rfl


theorem inner_eq {n : Nat} (u : Fin n → Int) (i : Fin n) :
    (∑ k : Fin n, (if k.val = 0 then 0 else
      (if h : i.val + k.val < n then u i * u ⟨i.val + k.val, h⟩ else 0)))
    = ∑ j : Fin n, (if i < j then u i * u j else 0) := by
  refine Finset.sum_bij_ne_zero
    (fun k _ hne => (⟨i.val + k.val, ?_⟩ : Fin n)) ?_ ?_ ?_ ?_
  · by_contra hc
    exact hne (by simp [hc])
  · intro k _ hne; exact Finset.mem_univ _
  · intro a _ ha b _ hb hab
    have := congrArg Fin.val hab
    simp at this
    exact Fin.ext this
  · intro j _ hj
    have hij : i < j := by
      by_contra hc; exact hj (by simp [hc])
    have hj' : i.val < j.val := hij
    refine ⟨⟨j.val - i.val, by omega⟩, Finset.mem_univ _, ?_, ?_⟩
    · have : j.val - i.val ≠ 0 := by omega
      have h2 : i.val + (j.val - i.val) < n := by omega
      simp only [this, h2, if_false, dite_true]
      have : (⟨i.val + (j.val - i.val), h2⟩ : Fin n) = j := Fin.ext (by simp; omega)
      rw [this]; simpa [hij] using hj
    · exact Fin.ext (by simp; omega)
  · intro k _ hne
    have hk : k.val ≠ 0 := by intro h; exact hne (by simp [h])
    have h2 : i.val + k.val < n := by
      by_contra hc; exact hne (by simp [hk, hc])
    have hlt : i < (⟨i.val + k.val, h2⟩ : Fin n) := by
      show i.val < i.val + k.val; omega
    simp [hk, h2, hlt]


theorem main {n : Nat} (u : Fin n → Int)
    (hu : IsNewmanWord u) (hw : 2 ≤ wordWeight u) :
    3 * wordWeight u * wordWeight u ≤ 2 * fourthMoment u := by
  have hw' : wordWeight u = ∑ i : Fin n, u i := sumAll_eq u
  set w := wordWeight u with hwdef
  have hsq : ∀ i, u i * u i = u i := by
    intro i; rcases hu i with h | h <;> simp [h]
  have hC0 : autocorr u 0 = w := by
    unfold autocorr
    rw [sumAll_eq, hw']
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [hsq]
  have hCk : ∀ k : Nat, 0 ≤ autocorr u k := by
    intro k
    unfold autocorr
    rw [sumAll_eq]
    refine Finset.sum_nonneg (fun i _ => ?_)
    split_ifs with h
    · rcases hu i with h1 | h1 <;> rcases hu ⟨i.val + k, h⟩ with h2 | h2 <;> simp [h1, h2]
    · exact le_refl _
  set P : Int := ∑ i : Fin n, ∑ j : Fin n, (if i < j then u i * u j else 0) with hP
  have hS : (∑ k : Fin n, (if k.val = 0 then 0 else autocorr u k.val)) = P := by
    have : ∀ k : Fin n, (if k.val = 0 then 0 else autocorr u k.val)
        = ∑ i : Fin n, (if k.val = 0 then 0 else
          (if h : i.val + k.val < n then u i * u ⟨i.val + k.val, h⟩ else 0)) := by
      intro k
      by_cases hk : k.val = 0
      · simp [hk]
      · simp only [hk, if_false]
        unfold autocorr
        rw [sumAll_eq]
    simp_rw [this]
    rw [Finset.sum_comm, hP]
    exact Finset.sum_congr rfl (fun i _ => inner_eq u i)
  have hw2 : w * w = w + 2 * P := by
    have h1 : w * w = ∑ i : Fin n, ∑ j : Fin n, u i * u j := by
      rw [hw', Finset.sum_mul_sum]
    have h2 : ∀ i j : Fin n, u i * u j =
        (if i < j then u i * u j else 0) + (if j < i then u j * u i else 0)
        + (if i = j then u i * u i else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · simp [h, not_lt_of_gt h, ne_of_lt h]
      · subst h; simp
      · simp [h, not_lt_of_gt h, ne_of_gt h, mul_comm]
    have h3 : (∑ i : Fin n, ∑ j : Fin n, (if j < i then u j * u i else 0)) = P := by
      rw [Finset.sum_comm]
    have h4 : (∑ i : Fin n, ∑ j : Fin n, (if i = j then u i * u i else 0)) = w := by
      rw [hw']
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [hsq]
    rw [h1]
    calc (∑ i : Fin n, ∑ j : Fin n, u i * u j)
        = ∑ i : Fin n, ∑ j : Fin n, ((if i < j then u i * u j else 0) + (if j < i then u j * u i else 0)
          + (if i = j then u i * u i else 0)) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h2 i j))
      _ = P + P + w := by
          simp only [Finset.sum_add_distrib]
          rw [h3, h4]
      _ = w + 2 * P := by ring
  have hge : P ≤ ∑ k : Fin n, (if k.val = 0 then 0 else autocorr u k.val * autocorr u k.val) := by
    rw [← hS]
    refine Finset.sum_le_sum (fun k _ => ?_)
    split_ifs
    · exact le_refl _
    · have h0 := hCk k.val
      have : autocorr u k.val ≤ autocorr u k.val * autocorr u k.val := by
        have hint : (autocorr u k.val) = 0 ∨ 1 ≤ autocorr u k.val := by omega
        rcases hint with h | h
        · rw [h]; simp
        · nlinarith
      exact this
  unfold fourthMoment sidelobeEnergy
  rw [hC0]
  rw [sumAll_eq]
  nlinarith

end AirrW2AperiodicEnergy


theorem solution {n : Nat} (u : Fin n → Int)
    (hu : AirrW2AperiodicEnergy.IsNewmanWord u) (hw : 2 ≤ AirrW2AperiodicEnergy.wordWeight u) :
    3 * AirrW2AperiodicEnergy.wordWeight u * AirrW2AperiodicEnergy.wordWeight u ≤ 2 * AirrW2AperiodicEnergy.fourthMoment u :=
  AirrW2AperiodicEnergy.main u hu hw
