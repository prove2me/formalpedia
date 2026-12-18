-- Prove2me | solution 1 for OracleDistill.corollary_19_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:39:49.187896+00:00
-- url     : https://prove2.me/submissions/668adfd0-dcdc-4801-820e-19ec5641673d

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions
import Definitions.hex_b1.hex_d1.Def_OracleDistill_IidProtocol
import Theorems.hex_dd.hex_5a.Thm_OracleDistill_lemma_19
import Theorems.hex_96.hex_7d.Thm_OracleDistill_lemma_20
import Theorems.hex_30.hex_d4.Thm_OracleDistill_lemma_21
import Theorems.hex_cf.hex_a8.Thm_OracleDistill_theorem_6
import Theorems.hex_1a.hex_5e.Thm_OracleDistill_lemma_34
import Theorems.hex_7e.hex_0d.Thm_OracleDistill_lemma_4

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L30

def supp {n : ℕ} (c : Bits n) : Finset (Fin n) := Finset.univ.filter fun i => c i = true

lemma weight_eq {n : ℕ} (c : Bits n) : weight c = (supp c).card := rfl

lemma dotB_eq {n : ℕ} (a z : Bits n) : dotB a z = (supp a ∩ supp z).card := by
  unfold dotB supp
  congr 1
  ext i
  simp

lemma supp_bij {n : ℕ} (k : ℕ) (f : Finset (Fin n) → ℝ) :
    ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = k), f (supp c) =
      ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), f T := by
  apply Finset.sum_nbij' (fun c => supp c) (fun T i => decide (i ∈ T))
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp [Finset.mem_powersetCard, ← weight_eq, hc]
  · intro T hT
    have hT' := Finset.mem_powersetCard.mp hT
    have hf : supp (fun i => decide (i ∈ T)) = T := by ext i; simp [supp]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [weight_eq, hf]; exact hT'.2
  · intro c _; funext i; simp [supp]
  · intro T _; ext i; simp [supp]
  · intro c _; rfl

lemma count_inter {n : ℕ} (S : Finset (Fin n)) (k j : ℕ) (hj : j ≤ k) :
    ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
      fun T => (T ∩ S).card = j).card = S.card.choose j * (n - S.card).choose (k - j) := by
  have hSc : (Sᶜ).card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [← hSc, ← Finset.card_powersetCard j S, ← Finset.card_powersetCard (k - j) Sᶜ,
    ← Finset.card_product]
  symm
  apply Finset.card_nbij' (fun AB => AB.1 ∪ AB.2) (fun T => (T ∩ S, T \ S))
  · intro AB hAB
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at hAB
    obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ := hAB
    have hdisj : Disjoint AB.1 AB.2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have := hB1 hx2
      rw [Finset.mem_compl] at this
      exact this (hA1 hx1)
    have hBS : AB.2 ∩ S = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hx hxS; have := hB1 hx; rw [Finset.mem_compl] at this; exact this hxS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hA2, hB2]; omega
    · rw [Finset.union_inter_distrib_right, hBS, Finset.union_empty,
        Finset.inter_eq_left.mpr hA1, hA2]
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨-, hTk⟩, hTj⟩ := hT
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_right, hTj⟩, ⟨?_, ?_⟩⟩
    · intro x hx; rw [Finset.mem_sdiff] at hx; exact Finset.mem_compl.mpr hx.2
    · have := Finset.card_sdiff_add_card_inter T S
      omega
  · intro AB hAB
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at hAB
    obtain ⟨⟨hA1, -⟩, ⟨hB1, -⟩⟩ := hAB
    ext x
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxS⟩
        · exact hx
        · have := hB1 hx; rw [Finset.mem_compl] at this; exact absurd hxS this
      · intro hx; exact ⟨Or.inl hx, hA1 hx⟩
    · simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxS⟩
        · exact absurd (hA1 hx) hxS
        · exact hx
      · intro hx
        have := hB1 hx; rw [Finset.mem_compl] at this
        exact ⟨Or.inr hx, this⟩
  · intro T _
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto

lemma kraw_eq {n : ℕ} (k : ℕ) (z : Bits n) :
    ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = k), (-1 : ℝ) ^ dotB c z =
      kraw n k (weight z) := by
  simp_rw [dotB_eq]
  rw [supp_bij k (fun T => (-1 : ℝ) ^ (T ∩ supp z).card)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun T => (T ∩ supp z).card) (t := Finset.range (k + 1))]
  · unfold kraw
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := by simp at hj; omega
    rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2]),
      Finset.sum_const, nsmul_eq_mul, count_inter (supp z) k j hjk, ← weight_eq]
    push_cast
    ring
  · intro T hT
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := T) (s₂ := supp z))
    rw [(Finset.mem_powersetCard.mp hT).2] at this
    simp only [Finset.mem_range]; omega

lemma chi_prod {n : ℕ} (a z : Bits n) :
    (-1 : ℝ) ^ dotB a z = ∏ i, (if (a i && z i) = true then (-1 : ℝ) else 1) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

lemma chi_xor {n : ℕ} (a b z : Bits n) :
    (-1 : ℝ) ^ dotB a z * (-1 : ℝ) ^ dotB b z = (-1 : ℝ) ^ dotB (xorB a b) z := by
  rw [chi_prod, chi_prod, chi_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold xorB
  cases a i <;> cases b i <;> cases z i <;> simp

lemma xor_self_eq {n : ℕ} (a b : Bits n) : xorB a b = (fun _ => false) ↔ a = b := by
  constructor
  · intro h; funext i; have := congrFun h i; unfold xorB at this
    cases ha : a i <;> cases hb : b i <;> simp_all
  · intro h; subst h; funext i; unfold xorB; simp

lemma weight_zero_iff {n : ℕ} (c : Bits n) : weight c = 0 ↔ c = fun _ => false := by
  unfold weight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; have := h (Finset.mem_univ i); simpa using this
  · intro h i _; rw [h]; simp

lemma weight_le {n : ℕ} (c : Bits n) : weight c ≤ n := by
  unfold weight
  have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => c i = true)
  rwa [Finset.card_univ, Fintype.card_fin] at this

lemma card_weight {n : ℕ} (j : ℕ) :
    (Finset.univ.filter fun a : Bits n => weight a = j).card = n.choose j := by
  have := supp_bij (n := n) j (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this


lemma chi_sum {n : ℕ} (d : Bits n) :
    ∑ z : Bits n, (-1 : ℝ) ^ dotB d z = if d = (fun _ => false) then (2 : ℝ) ^ n else 0 := by
  simp_rw [chi_prod]
  have := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun i b => if (d i && b) = true then (-1 : ℝ) else 1)).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]
  have e : ∀ i, ∑ b ∈ (Finset.univ : Finset Bool), (if (d i && b) = true then (-1 : ℝ) else 1) =
      if d i = true then 0 else 2 := by
    intro i; cases d i <;> simp <;> norm_num
  simp_rw [e]
  split_ifs with hd
  · subst hd; simp
  · obtain ⟨i, hi⟩ : ∃ i, d i = true := by
      by_contra hc; push_neg at hc; apply hd; funext i; simpa using hc i
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

lemma sum_weight {n : ℕ} (f : ℕ → ℝ) :
    ∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ) * f w = ∑ z : Bits n, f (weight z) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := fun z : Bits n => weight z) (fun z _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le z)))]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]), Finset.sum_const,
    nsmul_eq_mul, card_weight]

lemma kraw_sq_sum {n : ℕ} (k : ℕ) :
    ∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ) * kraw n k w ^ 2 = 2 ^ n * n.choose k := by
  rw [sum_weight (fun w => kraw n k w ^ 2)]
  simp_rw [← kraw_eq, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ c ∈ (Finset.univ.filter fun c : Bits n => weight c = k),
      ∑ c' ∈ (Finset.univ.filter fun c : Bits n => weight c = k), ∑ z : Bits n,
        (-1 : ℝ) ^ dotB c z * (-1 : ℝ) ^ dotB c' z = 2 ^ n := by
    intro c hc
    simp_rw [chi_xor, chi_sum, xor_self_eq]
    rw [Finset.sum_ite_eq]
    rw [if_pos hc]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.filter fun c : Bits n => weight c = k)]
  rw [Finset.sum_congr rfl e, Finset.sum_const, card_weight, nsmul_eq_mul]
  ring

lemma orth {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    ∑ w ∈ Finset.range (n + 1), piBin n w * Rk n k w ^ 2 = 1 := by
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have e : ∀ w, piBin n w * Rk n k w ^ 2 = ((n.choose w : ℝ) * kraw n k w ^ 2) / (2 ^ n * n.choose k) := by
    intro w
    unfold piBin Rk
    rw [div_pow, Real.sq_sqrt hc.le]
    field_simp
  simp_rw [e]
  rw [← Finset.sum_div, kraw_sq_sum, div_self (by positivity)]

lemma Rk_big {n : ℕ} (k w : ℕ) (hk : n < k) : Rk n k w = 0 := by
  unfold Rk
  rw [Nat.choose_eq_zero_of_lt hk]
  simp

lemma kraw_zero {n : ℕ} (k : ℕ) : kraw n k 0 = n.choose k := by
  unfold kraw
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; rw [Nat.choose_eq_zero_of_lt (by omega : 0 < j)]; simp
  · intro h; simp at h

lemma ZW_le {n : ℕ} (β : ℝ) : 0 ≤ ZW n β ∧ ZW n β ≤ 1 := by
  unfold ZW
  constructor
  · apply Finset.sum_nonneg; intro w _; split_ifs
    · unfold piBin; positivity
    · exact le_rfl
  · calc ∑ w ∈ Finset.range (n + 1), (if InWindow n β w then piBin n w else 0)
        ≤ ∑ w ∈ Finset.range (n + 1), piBin n w := by
          apply Finset.sum_le_sum; intro w _; split_ifs
          · exact le_rfl
          · unfold piBin; positivity
      _ = 1 := by
          unfold piBin
          rw [← Finset.sum_div]
          have : (∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ)) = 2 ^ n := by
            exact_mod_cast Nat.sum_range_choose n
          rw [this, div_self (by positivity)]

/-- The binomial mass outside the window. -/
lemma tail_mass (n : ℕ) (hn : 1 ≤ n) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    ∑ w ∈ Finset.range (n + 1), (if InWindow n β w then 0 else piBin n w) ≤
      2 * (2 : ℝ) ^ (-((n : ℝ) * Ibeta β)) := by
  set lam := 1 / 2 - β with hlam
  have hl0 : 0 < lam := by rw [hlam]; linarith
  have hl1 : lam ≤ 1 / 2 := by rw [hlam]; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM := (lemma_4 n hn).2.1 lam hl0 hl1 (Nat.floor (lam * n)) (Nat.floor_le (by positivity))
  -- the lower tail
  have hlow : ∑ w ∈ Finset.range (n + 1), (if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) ≤
      (Mr n (Nat.floor (lam * n)) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    unfold Mr; push_cast
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_range] at hw ⊢
      have := Nat.le_floor hw.2
      omega
    · intro w _ _; positivity
  have hup : ∑ w ∈ Finset.range (n + 1), (if (n : ℝ) - w ≤ lam * n then (n.choose w : ℝ) else 0) =
      ∑ w ∈ Finset.range (n + 1), (if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro w hw
    have hw' : w ≤ n := by simp at hw; omega
    have e1 : n + 1 - 1 - w = n - w := by omega
    rw [e1, Nat.choose_symm hw']
    have : ((n - w : ℕ) : ℝ) = (n : ℝ) - w := by push_cast [Nat.cast_sub hw']; ring
    rw [this]
    congr 1
    apply propext
    constructor <;> intro h <;> linarith
  have hsplit : ∀ w ∈ Finset.range (n + 1), (if InWindow n β w then 0 else (n.choose w : ℝ)) ≤
      (if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) +
        (if (n : ℝ) - w ≤ lam * n then (n.choose w : ℝ) else 0) := by
    intro w hw
    have hw' : w ≤ n := by simp at hw; omega
    have hc : (0 : ℝ) ≤ n.choose w := by positivity
    have hi1 : (0 : ℝ) ≤ (if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) := by
      split_ifs <;> linarith
    have hi2 : (0 : ℝ) ≤ (if (n : ℝ) - w ≤ lam * n then (n.choose w : ℝ) else 0) := by
      split_ifs <;> linarith
    by_cases hW : InWindow n β w
    · rw [if_pos hW]; linarith
    · rw [if_neg hW]
      have hor : (w : ℝ) ≤ lam * n ∨ (n : ℝ) - w ≤ lam * n := by
        unfold InWindow at hW
        push_neg at hW
        by_cases hw0 : 1 ≤ w
        · have := hW hw0 hw'
          rw [le_abs] at this
          rcases this with h | h
          · right; rw [hlam]; linarith
          · left; rw [hlam]; linarith
        · have : w = 0 := by omega
          subst this
          left; simp; positivity
      rcases hor with h | h
      · rw [if_pos h]; linarith
      · rw [if_pos h]; linarith
  have hsum : ∑ w ∈ Finset.range (n + 1), (if InWindow n β w then 0 else (n.choose w : ℝ)) ≤
      2 * (2 : ℝ) ^ ((n : ℝ) * H2 lam) := by
    calc _ ≤ ∑ w ∈ Finset.range (n + 1), ((if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) +
          (if (n : ℝ) - w ≤ lam * n then (n.choose w : ℝ) else 0)) := Finset.sum_le_sum hsplit
      _ = 2 * ∑ w ∈ Finset.range (n + 1), (if (w : ℝ) ≤ lam * n then (n.choose w : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, hup]; ring
      _ ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * H2 lam) := by linarith
  have e : ∀ w, (if InWindow n β w then 0 else piBin n w) =
      (if InWindow n β w then 0 else (n.choose w : ℝ)) / 2 ^ n := by
    intro w; unfold piBin; split_ifs <;> simp
  simp_rw [e]
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
  have h2n : (2 : ℝ) ^ (-((n : ℝ) * Ibeta β)) * 2 ^ n = (2 : ℝ) ^ ((n : ℝ) * H2 lam) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    congr 1
    unfold Ibeta; rw [hlam]; ring
  nlinarith [h2n]

lemma sqrt_two_rpow (x : ℝ) : Real.sqrt ((2 : ℝ) ^ x) = (2 : ℝ) ^ (x / 2) := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← Real.rpow_add (by norm_num)]
  ring_nf

end L30

namespace W42K

open L30

lemma kraw_mul_sum {n : ℕ} (i j : ℕ) :
    ∑ w ∈ Finset.range (n + 1), (n.choose w : ℝ) * (kraw n i w * kraw n j w) =
      if i = j then (2 : ℝ) ^ n * n.choose i else 0 := by
  rw [sum_weight (fun w => kraw n i w * kraw n j w)]
  simp_rw [← kraw_eq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.filter fun c : Bits n => weight c = j)]
  have e : ∀ c c' : Bits n, ∑ z : Bits n, (-1 : ℝ) ^ dotB c z * (-1 : ℝ) ^ dotB c' z =
      if c = c' then (2 : ℝ) ^ n else 0 := by
    intro c c'
    simp_rw [chi_xor, chi_sum]
    by_cases h : c = c'
    · rw [if_pos ((xor_self_eq c c').mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((xor_self_eq c c').mp h')), if_neg h]
  simp_rw [e]
  simp_rw [Finset.sum_ite_eq]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    rw [Finset.sum_congr rfl (fun c hc => if_pos hc), Finset.sum_const, card_weight, nsmul_eq_mul]
    ring
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro c hc
    rw [if_neg]
    intro hc'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
    exact hij (hc.symm.trans hc')

lemma orthonormal {n : ℕ} (i j : ℕ) :
    ∑ w ∈ Finset.range (n + 1), piBin n w * Rk n i w * Rk n j w =
      if i = j ∧ i ≤ n then 1 else 0 := by
  by_cases hi : n < i
  · rw [if_neg (by omega)]
    apply Finset.sum_eq_zero; intro w _
    rw [Rk_big i w hi]; ring
  by_cases hj : n < j
  · rw [if_neg (by omega)]
    apply Finset.sum_eq_zero; intro w _
    rw [Rk_big j w hj]; ring
  have hci : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos (by omega)
  have hcj : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have e : ∀ w, piBin n w * Rk n i w * Rk n j w =
      ((n.choose w : ℝ) * (kraw n i w * kraw n j w)) /
        (2 ^ n * (Real.sqrt (n.choose i) * Real.sqrt (n.choose j))) := by
    intro w
    unfold piBin Rk
    field_simp
  simp_rw [e]
  rw [← Finset.sum_div, kraw_mul_sum]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos ⟨rfl, by omega⟩, Real.mul_self_sqrt hci.le, div_self (by positivity)]
  · rw [if_neg hij, if_neg (fun h => hij h.1), zero_div]

noncomputable def Kpoly (n k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k + 1), Polynomial.C ((-1 : ℝ) ^ j / ((j.factorial : ℝ) * ((k - j).factorial : ℝ))) *
    (descPochhammer ℝ j * (descPochhammer ℝ (k - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X))

lemma Kpoly_eval (n k w : ℕ) (hw : w ≤ n) : (Kpoly n k).eval (w : ℝ) = kraw n k w := by
  unfold Kpoly kraw
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl; intro j hj
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_comp,
    descPochhammer_eval_eq_descFactorial, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  rw [show ((n : ℝ) - w) = ((n - w : ℕ) : ℝ) by push_cast [Nat.cast_sub hw]; ring,
    descPochhammer_eval_eq_descFactorial]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have h1 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h2 : ((k - j).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - j)
  field_simp

lemma Kpoly_natDegree (n k : ℕ) : (Kpoly n k).natDegree ≤ k := by
  unfold Kpoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (descPochhammer ℝ j).natDegree = j := descPochhammer_natDegree ℝ j
  have h2 : ((descPochhammer ℝ (k - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X)).natDegree ≤
      k - j := by
    refine (Polynomial.natDegree_comp_le).trans ?_
    rw [descPochhammer_natDegree]
    have : (Polynomial.C (n : ℝ) - Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_; simp
    calc (k - j) * (Polynomial.C (n : ℝ) - Polynomial.X).natDegree ≤ (k - j) * 1 :=
          Nat.mul_le_mul_left _ this
      _ = k - j := mul_one _
  simp only [Finset.mem_range] at hj
  omega

end W42K

namespace W42T

open L30 W42K

lemma weight_xor_le'' {k : ℕ} (a b : Bits k) : weight (xorB a b) ≤ weight a + weight b := by
  unfold weight xorB
  calc (Finset.univ.filter fun i => xor (a i) (b i) = true).card
      ≤ ((Finset.univ.filter fun i => a i = true) ∪ (Finset.univ.filter fun i => b i = true)).card := by
        apply Finset.card_le_card
        intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        cases a i <;> cases b i <;> simp
    _ ≤ _ := Finset.card_union_le _ _

lemma dotB_symm' {k : ℕ} (a z : Bits k) : dotB a z = dotB z a := by
  unfold dotB; congr 1; ext i; simp [Bool.and_comm]

lemma kraw_symm (n j w : ℕ) :
    (n.choose j : ℝ) * kraw n w j = (n.choose w : ℝ) * kraw n j w := by
  have h1 : ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = j),
      ∑ z ∈ (Finset.univ.filter fun z : Bits n => weight z = w), (-1 : ℝ) ^ dotB c z =
      (n.choose j : ℝ) * kraw n w j := by
    have e : ∀ c ∈ (Finset.univ.filter fun c : Bits n => weight c = j),
        ∑ z ∈ (Finset.univ.filter fun z : Bits n => weight z = w), (-1 : ℝ) ^ dotB c z = kraw n w j := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp_rw [dotB_symm' c]
      rw [kraw_eq w c, hc]
    rw [Finset.sum_congr rfl e, Finset.sum_const, card_weight, nsmul_eq_mul]
  have h2 : ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = j),
      ∑ z ∈ (Finset.univ.filter fun z : Bits n => weight z = w), (-1 : ℝ) ^ dotB c z =
      (n.choose w : ℝ) * kraw n j w := by
    rw [Finset.sum_comm]
    have e : ∀ z ∈ (Finset.univ.filter fun z : Bits n => weight z = w),
        ∑ c ∈ (Finset.univ.filter fun c : Bits n => weight c = j), (-1 : ℝ) ^ dotB c z = kraw n j w := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [kraw_eq j z, hz]
    rw [Finset.sum_congr rfl e, Finset.sum_const, card_weight, nsmul_eq_mul]
  rw [← h1, ← h2]

lemma sum_chi_weight (n : ℕ) (d : Bits n) (g : ℕ → ℝ) :
    ∑ z : Bits n, (-1 : ℝ) ^ dotB d z * g (weight z) =
      ∑ w ∈ Finset.range (n + 1), g w * kraw n w (weight d) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := fun z : Bits n => weight z)
    (fun z _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le z)))]
  apply Finset.sum_congr rfl; intro w _
  rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]), ← Finset.sum_mul,
    mul_comm]
  congr 1
  simp_rw [dotB_symm' d]
  exact kraw_eq w d

noncomputable def stateOf (n : ℕ) (p : ℕ → ℝ) (z : Bits n) : ℂ :=
  (Real.sqrt (p (weight z) / (n.choose (weight z) : ℝ)) : ℂ)

lemma norm_stateOf_sq (n : ℕ) (p : ℕ → ℝ) (hp : ∀ w, 0 ≤ p w) (z : Bits n) :
    ‖stateOf n p z‖ ^ 2 = p (weight z) / (n.choose (weight z) : ℝ) := by
  unfold stateOf
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (div_nonneg (hp _) (Nat.cast_nonneg _))]

lemma stateOf_props (n r : ℕ) (p : ℕ → ℝ) (hp : ∀ w, 0 ≤ p w) (hr : 2 * r ≤ n)
    (hmom : ∀ k, k ≤ 2 * r → ∑ w ∈ Finset.range (n + 1), p w * kraw n k w = if k = 0 then 1 else 0) :
    IsUnitVec (stateOf n p) ∧ EOC (stateOf n p) r ∧ matchedPower (stateOf n p) = p 0 := by
  -- generic expectation formula
  have hexp : ∀ d : Bits n, weight d ≤ 2 * r →
      ∑ z : Bits n, (-1 : ℝ) ^ dotB d z * (p (weight z) / (n.choose (weight z) : ℝ)) =
        if weight d = 0 then 1 else 0 := by
    intro d hd
    rw [sum_chi_weight n d (fun w => p w / (n.choose w : ℝ))]
    have hdn : weight d ≤ n := by omega
    have hCd : (0 : ℝ) < n.choose (weight d) := by exact_mod_cast Nat.choose_pos hdn
    have e : ∀ w ∈ Finset.range (n + 1), p w / (n.choose w : ℝ) * kraw n w (weight d) =
        p w * kraw n (weight d) w / (n.choose (weight d) : ℝ) := by
      intro w hw
      have hwn : w ≤ n := by simp at hw; omega
      have hCw : (0 : ℝ) < n.choose w := by exact_mod_cast Nat.choose_pos hwn
      have hs := kraw_symm n (weight d) w
      field_simp
      linear_combination p w * hs
    rw [Finset.sum_congr rfl e, ← Finset.sum_div, hmom (weight d) hd]
    split_ifs with h0
    · rw [h0]; simp
    · simp
  refine ⟨?_, ?_, ?_⟩
  · unfold IsUnitVec
    simp_rw [norm_stateOf_sq n p hp]
    have := hexp (zeroB n) (by simp [weight, zeroB])
    have hw0 : weight (zeroB n) = 0 := by simp [weight, zeroB]
    rw [if_pos hw0] at this
    rw [← this]
    apply Finset.sum_congr rfl; intro z _
    have : dotB (zeroB n) z = 0 := by simp [dotB, zeroB]
    rw [this, pow_zero, one_mul]
  · intro a b ha hb
    have hmul : zStr a * zStr b = zStr (xorB a b) := by
      unfold zStr
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext z
      unfold sgn
      have := chi_xor a b z
      exact_mod_cast this
    rw [hmul]
    have hd : weight (xorB a b) ≤ 2 * r := by
      have := weight_xor_le'' a b
      omega
    have hterm : ∀ z, star (stateOf n p z) * (zStr (xorB a b) *ᵥ stateOf n p) z =
        (((-1 : ℝ) ^ dotB (xorB a b) z * (p (weight z) / (n.choose (weight z) : ℝ)) : ℝ) : ℂ) := by
      intro z
      rw [zStr, Matrix.mulVec_diagonal]
      unfold stateOf sgn
      simp only [Complex.star_def, Complex.conj_ofReal]
      push_cast
      have : ((Real.sqrt (p (weight z) / (n.choose (weight z) : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (p (weight z) / (n.choose (weight z) : ℝ)) : ℝ) : ℂ) =
          (((p (weight z) / (n.choose (weight z) : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hp _) (Nat.cast_nonneg _))]
      push_cast at this
      linear_combination ((-1 : ℂ) ^ dotB (xorB a b) z) * this
    unfold ip
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, hexp _ hd]
    by_cases hab : a = b
    · subst hab
      have : weight (xorB a a) = 0 := by
        rw [weight_zero_iff]; exact (xor_self_eq a a).mpr rfl
      simp [this]
    · have : weight (xorB a b) ≠ 0 := by
        intro h; rw [weight_zero_iff] at h; exact hab ((xor_self_eq a b).mp h)
      simp [this, hab]
  · unfold matchedPower
    rw [norm_stateOf_sq n p hp]
    have hw0 : weight (zeroB n) = 0 := by simp [weight, zeroB]
    rw [hw0]; simp

end W42T

namespace W42T

open L30 W42K

/-! ### A fallback seed for small `n`: the uniform state `|+⟩^{⊗n}` -/

lemma piBin_moment (n k : ℕ) (hk : k ≤ n) :
    ∑ w ∈ Finset.range (n + 1), piBin n w * kraw n k w = if k = 0 then 1 else 0 := by
  have h := orthonormal (n := n) k 0
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have e : ∀ w ∈ Finset.range (n + 1), piBin n w * kraw n k w =
      Real.sqrt (n.choose k : ℝ) * (piBin n w * Rk n k w * Rk n 0 w) := by
    intro w _
    have h0 : Rk n 0 w = 1 := by unfold Rk kraw; simp
    rw [h0]; unfold Rk; field_simp
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, h]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · simp [hk0]

lemma piBin_nonneg' (n w : ℕ) : 0 ≤ piBin n w := by unfold piBin; positivity

lemma fallback_props (n r : ℕ) (hr : 2 * r ≤ n) :
    IsUnitVec (stateOf n (piBin n)) ∧ EOC (stateOf n (piBin n)) r ∧
      0 < matchedPower (stateOf n (piBin n)) := by
  obtain ⟨h1, h2, h3⟩ := stateOf_props n r (piBin n) (piBin_nonneg' n) hr
    (fun k hk => piBin_moment n k (by omega))
  refine ⟨h1, h2, ?_⟩
  rw [h3]; unfold piBin; simp

/-! ### EReal and asymptotic helpers -/

lemma two_mul_ereal_ge (x : EReal) (c : ℝ) (h : (c : EReal) ≤ x) :
    ((2 * c : ℝ) : EReal) ≤ 2 * x := by
  by_cases hx : x = ⊤
  · rw [hx, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl,
      EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact le_top
  · have hxb : x ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) h
    obtain ⟨y, rfl⟩ : ∃ y : ℝ, (y : EReal) = x := ⟨x.toReal, EReal.coe_toReal hx hxb⟩
    rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr (by have := EReal.coe_le_coe_iff.mp h; linarith)

lemma logb_succ_div_tendsto :
    Tendsto (fun n : ℕ => Real.logb 2 ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h3 := (h.comp h2).div_const (Real.log 2)
  rw [zero_div] at h3
  apply h3.congr
  intro n
  simp only [Function.comp, pow_one, one_mul, Real.logb]
  rw [show ((n : ℝ) + 1 + -1) = n by ring]
  ring

/-- Lower bound on the decay exponent from a uniform bound on the high-weight expectations. -/
lemma bDecay_lower {n : ℕ} (Θ : Bits n → ℂ) (r rseq : ℕ) (M0 : ℝ) (hM0 : 0 < M0)
    (hb : ∀ a : Bits n, 2 * r < weight a → weight a ≤ min (2 * rseq) n →
      ‖ip Θ (zStr a *ᵥ Θ)‖ ≤ M0) :
    ((-(Real.logb 2 M0) / n : ℝ) : EReal) ≤ bDecay Θ r rseq := by
  unfold bDecay
  simp only
  split_ifs with hS hM
  · exact le_top
  · apply EReal.coe_le_coe_iff.mpr
    have hle : (Finset.univ.filter fun a : Bits n => 2 * r < weight a ∧ weight a ≤ min (2 * rseq) n).sup'
        hS (fun a => ‖ip Θ (zStr a *ᵥ Θ)‖) ≤ M0 := by
      apply Finset.sup'_le
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact hb a ha.1 ha.2
    have hpos : 0 < (Finset.univ.filter fun a : Bits n => 2 * r < weight a ∧ weight a ≤ min (2 * rseq) n).sup'
        hS (fun a => ‖ip Θ (zStr a *ᵥ Θ)‖) := by
      obtain ⟨a, ha⟩ := hS
      have h0 := Finset.le_sup' (fun a => ‖ip Θ (zStr a *ᵥ Θ)‖) ha
      exact lt_of_le_of_ne (le_trans (norm_nonneg _) h0) (Ne.symm hM)
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hle
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    linarith
  · exact le_top

end W42T

namespace W42T

open L30 W42K

noncomputable def Fn (α : ℝ) (ξ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ξ n + (1 - α) / α * Real.sqrt (n + 1) * (2 * Real.sqrt 2 + 8 * Real.sqrt (α * n) + 8 * ξ n)

lemma Fn_ge_one (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (ξ : ℕ → ℝ) (hξ : AdmissibleXi ξ) (n : ℕ) :
    1 ≤ Fn α ξ n := by
  unfold Fn
  have hA : 0 ≤ (1 - α) / α := div_nonneg (by linarith) hα0.le
  have hξ1 := hξ.1 n
  have h0 : 0 ≤ 2 * Real.sqrt 2 + 8 * Real.sqrt (α * n) + 8 * ξ n :=
    add_nonneg (add_nonneg (by positivity) (by positivity)) (by linarith)
  have : 0 ≤ (1 - α) / α * Real.sqrt (n + 1) * (2 * Real.sqrt 2 + 8 * Real.sqrt (α * n) + 8 * ξ n) :=
    mul_nonneg (mul_nonneg hA (Real.sqrt_nonneg _)) h0
  linarith

lemma Fn_le (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (ξ : ℕ → ℝ) (hξ : AdmissibleXi ξ) (n : ℕ) :
    Fn α ξ n ≤ (1 + 19 * ((1 - α) / α)) * (((n : ℝ) + 1) ^ 2 * ξ n) := by
  unfold Fn
  set A := (1 - α) / α with hAdef
  have hA : 0 ≤ A := div_nonneg (by linarith) hα0.le
  have hξ1 := hξ.1 n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs1 : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hs2 : Real.sqrt (α * n) ≤ (n : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hs3 : 2 * Real.sqrt 2 ≤ 3 := by
    have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hin : 2 * Real.sqrt 2 + 8 * Real.sqrt (α * n) + 8 * ξ n ≤ 19 * (((n : ℝ) + 1) * ξ n) := by
    nlinarith
  have h1 : A * Real.sqrt ((n : ℝ) + 1) * (2 * Real.sqrt 2 + 8 * Real.sqrt (α * n) + 8 * ξ n) ≤
      A * ((n : ℝ) + 1) * (19 * (((n : ℝ) + 1) * ξ n)) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hs1 hA) hin
      (add_nonneg (add_nonneg (by positivity) (by positivity)) (by linarith))
      (mul_nonneg hA (by positivity))
  have h2 : ξ n ≤ ((n : ℝ) + 1) ^ 2 * ξ n := by
    have h1' : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h1' (by linarith : (0 : ℝ) ≤ ξ n)
    linarith
  push_cast at h1 ⊢
  nlinarith

lemma Fn_tendsto (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (ξ : ℕ → ℝ) (hξ : AdmissibleXi ξ) :
    Tendsto (fun n : ℕ => Real.logb 2 (Fn α ξ n) / n) atTop (𝓝 0) := by
  set K := 1 + 19 * ((1 - α) / α) with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ (1 - α) / α := div_nonneg (by linarith) hα0.le
    linarith
  have hup : Tendsto (fun n : ℕ => Real.logb 2 K / n + 2 * (Real.logb 2 ((n : ℝ) + 1) / n) +
      (Real.log (ξ n) / n) / Real.log 2) atTop (𝓝 0) := by
    have t1 := tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 K)
    have t2 := logb_succ_div_tendsto.const_mul 2
    have t3 := hξ.2.div_const (Real.log 2)
    have := (t1.add t2).add t3
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply div_nonneg _ (Nat.cast_nonneg n)
    exact Real.logb_nonneg (by norm_num) (Fn_ge_one α hα0 hα1 ξ hξ n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hξ0 : 0 < ξ n := lt_of_lt_of_le one_pos (hξ.1 n)
    have hF := Fn_le α hα0 hα1 ξ hξ n
    have hFpos : 0 < Fn α ξ n := lt_of_lt_of_le one_pos (Fn_ge_one α hα0 hα1 ξ hξ n)
    have hlog : Real.logb 2 (Fn α ξ n) ≤ Real.logb 2 K + 2 * Real.logb 2 ((n : ℝ) + 1) +
        Real.logb 2 (ξ n) := by
      calc Real.logb 2 (Fn α ξ n) ≤ Real.logb 2 (K * (((n : ℝ) + 1) ^ 2 * ξ n)) :=
            Real.logb_le_logb_of_le (b := 2) (by norm_num) hFpos hF
        _ = Real.logb 2 K + 2 * Real.logb 2 ((n : ℝ) + 1) + Real.logb 2 (ξ n) := by
            have hK0 : K ≠ 0 := ne_of_gt (by linarith)
            have hP0 : ((n : ℝ) + 1) ^ 2 * ξ n ≠ 0 := ne_of_gt (by positivity)
            have hQ0 : ((n : ℝ) + 1) ^ 2 ≠ 0 := ne_of_gt (by positivity)
            rw [Real.logb_mul hK0 hP0, Real.logb_mul hQ0 hξ0.ne', Real.logb_pow]
            push_cast; ring
    have e : Real.logb 2 K / n + 2 * (Real.logb 2 ((n : ℝ) + 1) / n) + (Real.log (ξ n) / n) / Real.log 2 =
        (Real.logb 2 K + 2 * Real.logb 2 ((n : ℝ) + 1) + Real.logb 2 (ξ n)) / n := by
      unfold Real.logb; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hlog hn0.le

lemma hBb_c3 (α αseq : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 4 / 25) (hαs0 : α < αseq)
    (hαs1 : αseq ≤ 1 / 2 - α) (ξ : ℕ → ℝ) (hξ : AdmissibleXi ξ) (Θ' : (n : ℕ) → Bits n → ℂ)
    (n₀ : ℕ) (hΘ' : ∀ n ≥ n₀, Θ' n = c3Seed n α ξ) :
    ((6 * α + α ^ 2 + H2 (2 * α) : ℝ) : EReal) ≤
      liminf (fun n : ℕ => 2 * bDecay (Θ' n) (Nat.floor (α * n)) (Nat.floor (αseq * n))) atTop := by
  obtain ⟨n₃, h34⟩ := lemma_34 α hα0 hα1 ξ hξ
  set B := 6 * α + α ^ 2 + H2 (2 * α) with hB
  set v : ℕ → ℝ := fun n => B - 2 * (Real.logb 2 (Fn α ξ n) / n) with hv
  have hvt : Tendsto v atTop (𝓝 B) := by
    have := (Fn_tendsto α hα0 (by linarith) ξ hξ).const_mul 2
    have := (tendsto_const_nhds (x := B)).sub this
    simpa [hv] using this
  have hvE : Tendsto (fun n => ((v n : ℝ) : EReal)) atTop (𝓝 ((B : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr hvt
  rw [← hvE.liminf_eq]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop (max (max n₀ n₃) 1)] with n hn
  have hn0' : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn3 : n₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [hΘ' n hn0']
  set T := 3 * α + α ^ 2 / 2 + H2 (2 * α) / 2 with hT
  have hFpos : 0 < Fn α ξ n := lt_of_lt_of_le one_pos (Fn_ge_one α hα0 (by linarith) ξ hξ n)
  set M0 := Fn α ξ n * (2 : ℝ) ^ (-((n : ℝ) * T)) with hM0
  have hM0pos : 0 < M0 := by positivity
  have hb : ∀ a : Bits n, 2 * Nat.floor (α * n) < weight a →
      weight a ≤ min (2 * Nat.floor (αseq * n)) n → ‖ip (c3Seed n α ξ) (zStr a *ᵥ c3Seed n α ξ)‖ ≤ M0 := by
    intro a ha1 ha2
    have hrs : 2 * Nat.floor (αseq * n) + 2 * Nat.floor (α * n) ≤ n := by
      have h1 := Nat.floor_le (mul_nonneg (by linarith : (0 : ℝ) ≤ αseq) (Nat.cast_nonneg n))
      have h2 := Nat.floor_le (by positivity : (0 : ℝ) ≤ α * n)
      have : (2 * Nat.floor (αseq * n) + 2 * Nat.floor (α * n) : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    have ha3 : weight a ≤ n - 2 * Nat.floor (α * n) := by
      have := le_trans ha2 (min_le_left _ _); omega
    have := h34 n hn3 a ha1 ha3
    unfold Fn at hM0
    rw [hM0]
    exact this
  have hlow := bDecay_lower (c3Seed n α ξ) (Nat.floor (α * n)) (Nat.floor (αseq * n)) M0 hM0pos hb
  have hval : -(Real.logb 2 M0) / n = T - Real.logb 2 (Fn α ξ n) / n := by
    rw [hM0, Real.logb_mul hFpos.ne' (by positivity), Real.logb_rpow (by norm_num) (by norm_num)]
    field_simp
    ring
  rw [hval] at hlow
  have h2 := two_mul_ereal_ge _ _ hlow
  have e : 2 * (T - Real.logb 2 (Fn α ξ n) / n) = v n := by
    simp only [hv, hT, hB]; ring
  rw [e] at h2
  exact h2

lemma hhη_c3 (α : ℝ) (hα0 : 0 < α) (ξ : ℕ → ℝ) (hξ : AdmissibleXi ξ)
    (Θ' : (n : ℕ) → Bits n → ℂ) (n₀ : ℕ)
    (hΘ' : ∀ n ≥ n₀, matchedPower (Θ' n) = ξ n * (2 : ℝ) ^ (-((n : ℝ) * (H2 α + 2 * α)))) :
    limsup (fun n : ℕ => ((Real.logb 2 (1 / matchedPower (Θ' n)) / n : ℝ) : EReal)) atTop ≤
      ((H2 α + 2 * α : ℝ) : EReal) := by
  refine Filter.limsup_le_of_le (h := ?_)
  filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn
  have hn0' : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  apply EReal.coe_le_coe_iff.mpr
  rw [hΘ' n hn0']
  have hξ1 := hξ.1 n
  have hξ0 : 0 < ξ n := lt_of_lt_of_le one_pos hξ1
  have e : 1 / (ξ n * (2 : ℝ) ^ (-((n : ℝ) * (H2 α + 2 * α)))) =
      (2 : ℝ) ^ ((n : ℝ) * (H2 α + 2 * α)) / ξ n := by
    rw [Real.rpow_neg (by norm_num)]; field_simp
  rw [e, Real.logb_div (by positivity) hξ0.ne', Real.logb_rpow (by norm_num) (by norm_num),
    div_le_iff₀ hnpos]
  have := Real.logb_nonneg (b := 2) (by norm_num) hξ1
  nlinarith

end W42T

namespace W42T

open L30 W42K

lemma decayRate_nonneg' (ϵ : ℕ → ℝ) (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1) (ν : ℝ)
    (hν : decayRate ϵ = (ν : EReal)) : 0 ≤ ν := by
  have h : (0 : EReal) ≤ decayRate ϵ := by
    unfold decayRate
    refine Filter.le_limsup_of_frequently_le ?_
    apply Filter.Frequently.of_forall
    intro n
    apply EReal.coe_nonneg.mpr
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.logb_nonneg (by norm_num)
    rw [one_div, one_le_inv₀ (hϵ n).1]
    exact (hϵ n).2.le
  rw [hν] at h
  exact EReal.coe_nonneg.mp h

lemma H2_nonneg'' (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : 0 ≤ H2 α := by
  unfold H2
  exact div_nonneg (Real.binEntropy_nonneg h0 h1) (Real.log_pos (by norm_num)).le

theorem main_c19_1 (α αseq : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 4 / 25) (hαs0 : α < αseq)
    (hαs1 : αseq ≤ 1 / 2 - α) (ϵ : ℕ → ℝ) (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1) (ν : ℝ)
    (hν : decayRate ϵ = (ν : EReal)) (m : ℕ → ℕ) (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m)
    (ξ : ℕ → ℝ) (hξ : AdmissibleXi ξ) (p : ℝ) (hp0 : 0 ≤ p) (hp : p < p3th α αseq ν) :
    (∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ (ord : List (Bits n)), AdmissibleOrder n (Nat.floor (αseq * n)) ord →
        ∀ f : Bits n → Bits (m n),
          dnorm (iidDistilled (c3Seed n α ξ) ord p (ϵ n) (iidDepolOracle p f) - boolOracle f)
            ≤ ϵ n) ∧
      2 * Liid p (matchedPower (c3Seed n α ξ)) (m n) (ϵ n) =
        2 * Nat.ceil (16 * (3 - 2 * (2 * p / 3)) / (1 - 2 * (2 * p / 3)) ^ 2 * (1 / ξ n) *
          (2 : ℝ) ^ ((n : ℝ) * (H2 α + 2 * α)) * Real.log (12 * (m n) / ϵ n))) ∧
    (∃! q : ℝ, q ∈ Set.Ioo 0 (3 / 4) ∧
      ThrSolves α αseq (H2 α + 2 * α) (6 * α + α ^ 2 + H2 (2 * α)) ν q) ∧
    ThrSolves α αseq (H2 α + 2 * α) (6 * α + α ^ 2 + H2 (2 * α)) ν (p3th α αseq ν) := by
  have hν0 := decayRate_nonneg' ϵ hϵ ν hν
  have hHα := H2_nonneg'' α hα0.le (by linarith)
  have hH2α := H2_nonneg'' (2 * α) (by linarith) (by linarith)
  have hh : 0 < H2 α + 2 * α := by linarith
  have hB : 0 ≤ 6 * α + α ^ 2 + H2 (2 * α) := by positivity
  have hcond : (0 < α ∧ α < αseq ∧ αseq ≤ 1 / 2) ∨
      (0 < α ∧ α ≤ 1 / 2 ∧ αseq = 1 ∧ 6 * α + α ^ 2 + H2 (2 * α) - 1 < H2 α + 2 * α + ν) :=
    Or.inl ⟨hα0, hαs0, by linarith⟩
  obtain ⟨huniq, -, hthr, -⟩ :=
    lemma_20 α αseq (H2 α + 2 * α) (6 * α + α ^ 2 + H2 (2 * α)) ν hh hB hν0 hcond
  refine ⟨?_, huniq, hthr⟩
  obtain ⟨n₀, h6⟩ := theorem_6 α hα0 hα1 ξ hξ
  set Θ' : (n : ℕ) → Bits n → ℂ := fun n => if n₀ ≤ n then c3Seed n α ξ else stateOf n (piBin n)
    with hΘ'def
  have hΘ'eq : ∀ n ≥ n₀, Θ' n = c3Seed n α ξ := fun n hn => by simp only [hΘ'def, if_pos hn]
  have h2r : ∀ n : ℕ, 2 * Nat.floor (α * n) ≤ n := by
    intro n
    have h1 := Nat.floor_le (by positivity : (0 : ℝ) ≤ α * n)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (2 * Nat.floor (α * n) : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hEOC' : ∀ n, EOC (Θ' n) (Nat.floor (α * n)) := by
    intro n
    by_cases hn : n₀ ≤ n
    · rw [hΘ'eq n hn]; exact (h6 n hn).2.1
    · simp only [hΘ'def, if_neg hn]; exact (fallback_props n _ (h2r n)).2.1
  have hη' : ∀ n, 0 < matchedPower (Θ' n) := by
    intro n
    by_cases hn : n₀ ≤ n
    · rw [hΘ'eq n hn, (h6 n hn).2.2]
      have : (0 : ℝ) < ξ n := lt_of_lt_of_le one_pos (hξ.1 n)
      positivity
    · simp only [hΘ'def, if_neg hn]; exact (fallback_props n _ (h2r n)).2.2
  have hhη' := hhη_c3 α hα0 ξ hξ Θ' n₀ (fun n hn => by rw [hΘ'eq n hn]; exact (h6 n hn).2.2)
  have hBb' := hBb_c3 α αseq hα0 hα1 hαs0 hαs1 ξ hξ Θ' n₀ hΘ'eq
  obtain ⟨n₁, h21⟩ := lemma_21 α αseq (H2 α + 2 * α) (6 * α + α ^ 2 + H2 (2 * α)) ν hh hB hcond
    ϵ hϵ hν m hm1 hm Θ' hEOC' hη' hhη' hBb' p hp0 hp
  refine ⟨max (max n₀ n₁) (Nat.ceil (1 / (αseq - α))), fun n hn => ?_⟩
  have hn0 : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnc : 1 / (αseq - α) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  obtain ⟨hp34, hpeff, h35⟩ := h21 n hn1
  rw [hΘ'eq n hn0] at h35
  obtain ⟨hU, hE, hmp⟩ := h6 n hn0
  have hξ0 : (0 : ℝ) < ξ n := lt_of_lt_of_le one_pos (hξ.1 n)
  have hηpos : 0 < matchedPower (c3Seed n α ξ) := by rw [hmp]; positivity
  refine ⟨fun ord hord f => ?_, ?_⟩
  · exact lemma_19 (hm1 n) α αseq hα0 (by linarith) hαs0 (by linarith) hnc (c3Seed n α ξ)
      hU hE hηpos (ϵ n) (hϵ n).1 p hp0 hp34 hpeff h35 ord hord f
  · unfold Liid L0iid
    rw [hmp]
    have e : 1 / (ξ n * (2 : ℝ) ^ (-((n : ℝ) * (H2 α + 2 * α)))) =
        1 / ξ n * (2 : ℝ) ^ ((n : ℝ) * (H2 α + 2 * α)) := by
      rw [Real.rpow_neg (by norm_num)]; field_simp
    rw [e]
    congr 2
    ring

end W42T

/-- **Corollary 19.1** (Distillation under i.i.d. depolarizing noise via Construction 3;
arXiv:2609.31596v1, Corollary 19.1, p. 57). For constants `0 < α ≤ 0.16`, `α < α_seq ≤ 1/2 − α`, any
precision `ϵ(n) ∈ (0,1)` with finite decay rate `ν`, any `m` with `log₂ m = o(n)`, any constant
`p < p^(3)_th(α, α_seq, ν)` and all sufficiently large `n`, the two-stage protocol with the query
states of Construction 3, the sequential recovery with `r_seq = ⌊α_seq n⌋` and `L` of (C34) distills
`Õ^iid_F` into `O_F` with precision `ϵ` and query complexity
`T_OD = 2⌈(16(3 − 2p_t)/(1 − 2p_t)²)(1/ξ(n)) N^{H(α)+2α} ln(12m/ϵ)⌉` (C44), `p_t = 2p/3`, where
`ξ(n) ≥ 1`, `log ξ(n) = o(n)` is the free function of Construction 3. The threshold
`p^(3)_th(α, α_seq, ν)` is the unique solution of
`min{6α + α² + H(2α) + E₀, D(α_seq‖p_eff)} = H(α) + 2α + ν` with `p_eff < α_seq` (C45).
Encoded: `p ≥ 0`, `ν` real, `m(n) ≥ 1`; every admissible test order. -/
theorem solution (α αseq : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 4 / 25) (hαs0 : α < αseq)
    (hαs1 : αseq ≤ 1 / 2 - α) (ϵ : ℕ → ℝ) (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1) (ν : ℝ)
    (hν : decayRate ϵ = (ν : EReal)) (m : ℕ → ℕ) (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m)
    (ξ : ℕ → ℝ) (hξ : AdmissibleXi ξ) (p : ℝ) (hp0 : 0 ≤ p) (hp : p < p3th α αseq ν) :
    (∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ (ord : List (Bits n)), AdmissibleOrder n (Nat.floor (αseq * n)) ord →
        ∀ f : Bits n → Bits (m n),
          dnorm (iidDistilled (c3Seed n α ξ) ord p (ϵ n) (iidDepolOracle p f) - boolOracle f)
            ≤ ϵ n) ∧
      2 * Liid p (matchedPower (c3Seed n α ξ)) (m n) (ϵ n) =
        2 * Nat.ceil (16 * (3 - 2 * (2 * p / 3)) / (1 - 2 * (2 * p / 3)) ^ 2 * (1 / ξ n) *
          (2 : ℝ) ^ ((n : ℝ) * (H2 α + 2 * α)) * Real.log (12 * (m n) / ϵ n))) ∧
    (∃! q : ℝ, q ∈ Set.Ioo 0 (3 / 4) ∧
      ThrSolves α αseq (H2 α + 2 * α) (6 * α + α ^ 2 + H2 (2 * α)) ν q) ∧
    ThrSolves α αseq (H2 α + 2 * α) (6 * α + α ^ 2 + H2 (2 * α)) ν (p3th α αseq ν) :=
  W42T.main_c19_1 α αseq hα0 hα1 hαs0 hαs1 ϵ hϵ ν hν m hm1 hm ξ hξ p hp0 hp
