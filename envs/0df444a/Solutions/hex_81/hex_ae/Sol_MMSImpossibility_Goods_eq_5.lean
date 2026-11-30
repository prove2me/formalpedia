-- Prove2me | solution 1 for MMSImpossibility.Goods.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:44:40.163128+00:00
-- url     : https://prove2.me/submissions/b5546cbc-0b1c-4c3b-a08b-a7403ab47067

import Mathlib
import Definitions.hex_4e.hex_1c.Def_MMSImpossibility_Goods_Instance
import Definitions.hex_6c.hex_4e.Def_MMSImpossibility_Goods_Base
import Theorems.hex_ba.hex_0c.Thm_MMSImpossibility_Goods_exact_aux_weights
import Theorems.hex_30.hex_3b.Thm_MMSImpossibility_Goods_construction_facts
import Theorems.hex_a5.hex_e2.Thm_MMSImpossibility_Goods_label_sets

open MMSImpossibility.Goods

namespace EQAux

theorem mem_iff_contains {n k : ℕ} (B : Finset (Fin (n + 5 * k))) (g : Fin (n + 5 * k)) :
    g ∈ B ↔ Contains B (decode n k g) := by
  constructor
  · intro h; exact ⟨g, h, rfl⟩
  · rintro ⟨g', hg', he⟩
    rwa [← Base.decode_injective n k he]

theorem sum_B {n k : ℕ} (hn : 2 * k + 2 ≤ n) (B : Finset (Fin (n + 5 * k))) (f : Good k → ℝ) :
    ∑ g ∈ B, f (decode n k g) =
      (∑ j : Fin (2 * k), if Contains B (.Z j) then f (.Z j) else 0) +
      (∑ j : Fin (2 * k), if Contains B (.X j) then f (.X j) else 0) +
      (∑ j : Fin (2 * k), if Contains B (.Y j) then f (.Y j) else 0) +
      (∑ h : Fin k, if Contains B (.G h) then f (.G h) else 0) +
      (if Contains B .P then f .P else 0) + (if Contains B .Q then f .Q else 0) +
      ∑ t ∈ Finset.range (n - 2 * k - 2), if Contains B (.D t) then f (.D t) else 0 := by
  rw [← Base.sum_univ_decode n k hn (fun x => if Contains B x then f x else 0)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g => g ∈ B)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun g => g ∉ B)), add_zero]
  · refine Finset.sum_congr rfl fun g hg => ?_
    rw [if_pos ((mem_iff_contains B g).1 hg)]
  · intro g hg
    simp only [Finset.mem_filter] at hg
    rw [if_neg (fun h => hg.2 ((mem_iff_contains B g).2 h))]

/-- In a bundle with exactly one high good `h0`, every high good is `h0`. -/
theorem only_high {n k : ℕ} (B : Finset (Fin (n + 5 * k))) (h1 : highCount B = 1)
    (h0 : Fin (n + 5 * k)) (hh0 : h0 ∈ B) (hh0' : IsHigh (decode n k h0))
    (g : Fin (n + 5 * k)) (hg : g ∈ B) (hg' : IsHigh (decode n k g)) : g = h0 := by
  unfold highCount at h1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
  have e1 : g ∈ B.filter (fun g => IsHigh (decode n k g)) := Finset.mem_filter.2 ⟨hg, hg'⟩
  have e2 : h0 ∈ B.filter (fun g => IsHigh (decode n k g)) := Finset.mem_filter.2 ⟨hh0, hh0'⟩
  rw [ha, Finset.mem_singleton] at e1 e2
  rw [e1, e2]

theorem not_contains_high {n k : ℕ} (B : Finset (Fin (n + 5 * k))) (h1 : highCount B = 1)
    (h0 : Fin (n + 5 * k)) (hh0 : h0 ∈ B) (hh0' : IsHigh (decode n k h0))
    (x : Good k) (hx : IsHigh x) (hne : x ≠ decode n k h0) : ¬ Contains B x := by
  rintro ⟨g, hg, hgx⟩
  have := only_high B h1 h0 hh0 hh0' g hg (hgx ▸ hx)
  exact hne (by rw [← hgx, this])

theorem card_ite {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ j : α, if P j then (if j ∈ s then (1 : ℝ) else 0) else 0) = (s.filter P).card := by
  rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ s)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos hj]; split_ifs <;> simp
  · intro j _ hj; rw [if_neg hj]; split_ifs <;> simp

theorem card_ite' {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∑ j : α, if P j then (1 : ℝ) else 0) = (Finset.univ.filter P).card := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem sum_ite_filter {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (P : α → Prop)
    [DecidablePred P] (f : α → ℝ) :
    (∑ j : α, if P j then (if j ∈ s then f j else 0) else 0) = ∑ j ∈ s.filter P, f j := by
  rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ s)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp [hj]
  · intro j _ hj; simp [hj]

end EQAux

open EQAux in
theorem solution (n : ℕ) (hn : 2 ^ 16 ≤ n) (σ : Fin n → (Fin (kOf n) → Fin 2))
    (hσ : ∀ i, σ i ∈ balancedWords (kOf n)) (hinj : Function.Injective σ)
    (A : Fin (n + 5 * kOf n) → Fin n)
    (hA : ∀ i, mu (kOf n) - ell (kOf n) ≤ valuation n σ i (bundle A i))
    (p q : Fin (n + 5 * kOf n)) (hp : decode n (kOf n) p = Good.P)
    (hq : decode n (kOf n) q = Good.Q) :
    (xLabels (bundle A (A q))).card
      ≤ 2 * dCount (labelSet (σ (A q))) (bundle A (A q)) := by
  have hk128 : 128 ≤ (kOf n) := by
    have h1 : 16 ≤ Nat.clog 2 n := by
      have := Nat.clog_mono_right 2 hn
      rwa [Nat.clog_pow 2 16 (by norm_num)] at this
    simp only [kOf]; omega
  have hkpos : (0 : ℝ) < (kOf n : ℝ) := by exact_mod_cast (by omega : 0 < kOf n)
  set BQ := bundle A (A q) with hBQ
  set SQ := labelSet (σ (A q)) with hSQdef
  have hcf := construction_facts n hn (σ (A q)) (hσ (A q))
  have hn2 : 2 * (kOf n) + 2 ≤ n := hcf.2.1
  have hU : ∑ j ∈ SQ, xw (kOf n) j = Uw (kOf n) := hcf.1
  have hSQ : SQ.card = (kOf n) := ((label_sets n hn).1 _ (hσ (A q))).1
  have hex := (exact_aux_weights n hn σ hσ hinj A hA).1 (A q)
  have hqB : q ∈ BQ := (Base.mem_bundle A (A q) q).2 rfl
  have hqH : IsHigh (decode n (kOf n) q) := by rw [hq]; trivial
  have hnot : ∀ x : Good (kOf n), IsHigh x → x ≠ Good.Q → ¬ Contains BQ x := fun x hx hne =>
    not_contains_high BQ hex.1 q hqB hqH x hx (by rw [hq]; exact hne)
  have hQ : Contains BQ Good.Q := ⟨q, hqB, hq⟩
  have hW : weightB BQ = Tw (kOf n) := hex.2.2.1
  unfold weightB at hW
  rw [sum_B hn2] at hW
  have hZ : ∀ j, ¬ Contains BQ (Good.Z j) := fun j => hnot _ trivial (by simp)
  have hD : ∀ t, ¬ Contains BQ (Good.D t) := fun t => hnot _ trivial (by simp)
  have hP : ¬ Contains BQ Good.P := hnot _ trivial (by simp)
  simp only [hZ, hD, hP, if_false, Finset.sum_const_zero, if_pos hQ, zero_add, add_zero] at hW
  -- weights
  have hxlo : ∀ j : Fin (2 * (kOf n)), 6 * ((kOf n) : ℝ) ^ 2 ≤ xw (kOf n) j := by
    intro j; unfold xw; have : (0 : ℝ) ≤ (j : ℝ) := by positivity
    nlinarith
  have hxhi : ∀ j : Fin (2 * (kOf n)), xw (kOf n) j ≤ 8 * ((kOf n) : ℝ) ^ 2 := by
    intro j; unfold xw
    have : (j : ℝ) + 1 ≤ 2 * (kOf n) := by exact_mod_cast (by omega : (j : ℕ) + 1 ≤ 2 * (kOf n))
    nlinarith
  have hYnn : ∀ j : Fin (2 * (kOf n)), 0 ≤ Hw (kOf n) - xw (kOf n) j := by
    intro j; have := hxhi j; unfold Hw; nlinarith
  have hYhi : ∀ j : Fin (2 * (kOf n)), Hw (kOf n) - xw (kOf n) j ≤ 11 * ((kOf n) : ℝ) ^ 2 := by
    intro j; have := hxlo j; unfold Hw; nlinarith
  -- the X-sum
  have hX : 6 * ((kOf n) : ℝ) ^ 2 * (xLabels BQ).card ≤
      ∑ j : Fin (2 * (kOf n)), if Contains BQ (Good.X j) then weight (Good.X j : Good (kOf n)) else 0 := by
    unfold xLabels
    rw [← card_ite', Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · simpa [weight] using hxlo j
    · simp
  have hG : 0 ≤ ∑ h : Fin (kOf n), if Contains BQ (Good.G h) then weight (Good.G h : Good (kOf n)) else 0 := by
    refine Finset.sum_nonneg fun h _ => ?_
    split_ifs
    · simp only [weight, Hw]; positivity
    · exact le_rfl
  have hY : ∑ j ∈ IQ SQ BQ, (Hw (kOf n) - xw (kOf n) j) ≤
      ∑ j : Fin (2 * (kOf n)), if Contains BQ (Good.Y j) then weight (Good.Y j : Good (kOf n)) else 0 := by
    unfold IQ
    rw [← sum_ite_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · simp [weight]
    · simp only [weight]; exact hYnn j
    all_goals exact le_rfl
  have hIS : IQ SQ BQ ⊆ SQ := Finset.filter_subset _ _
  have hsplit : ∑ j ∈ SQ, (Hw (kOf n) - xw (kOf n) j) =
      ∑ j ∈ SQ \ IQ SQ BQ, (Hw (kOf n) - xw (kOf n) j) + ∑ j ∈ IQ SQ BQ, (Hw (kOf n) - xw (kOf n) j) :=
    (Finset.sum_sdiff hIS).symm
  have htot : ∑ j ∈ SQ, (Hw (kOf n) - xw (kOf n) j) = (kOf n) * Hw (kOf n) - Uw (kOf n) := by
    rw [Finset.sum_sub_distrib, hU, Finset.sum_const, hSQ, nsmul_eq_mul]
  have hrest : ∑ j ∈ SQ \ IQ SQ BQ, (Hw (kOf n) - xw (kOf n) j) ≤
      ((SQ \ IQ SQ BQ).card : ℝ) * (11 * ((kOf n) : ℝ) ^ 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j _ => hYhi j
  have hcd : (SQ \ IQ SQ BQ).card = dCount SQ BQ := by
    rw [Finset.card_sdiff_of_subset hIS, hSQ]; rfl
  rw [hcd] at hrest
  have hWQ : weight (Good.Q : Good (kOf n)) = Tw (kOf n) - (kOf n) * Hw (kOf n) + Uw (kOf n) := rfl
  rw [hWQ] at hW
  have key : 6 * ((kOf n) : ℝ) ^ 2 * (xLabels BQ).card ≤ 11 * ((kOf n) : ℝ) ^ 2 * (dCount SQ BQ) := by
    nlinarith
  have hk2 : (0 : ℝ) < ((kOf n) : ℝ) ^ 2 := by positivity
  have key2 : 6 * ((xLabels BQ).card : ℝ) ≤ 11 * (dCount SQ BQ) := by
    nlinarith
  have key3 : 6 * (xLabels BQ).card ≤ 11 * dCount SQ BQ := by exact_mod_cast key2
  omega
