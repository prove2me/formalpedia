-- Prove2me | solution 1 for GeneralQPA.lemma_S6_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:40:26.632628+00:00
-- url     : https://prove2.me/submissions/eb886bf2-51fa-4e64-af76-a7fcb1f1b425

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams
import Theorems.hex_2f.hex_b2.Thm_GeneralQPA_lemma_S4_27

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open GeneralQPA
open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

namespace S61

variable {d : ℕ}

/-- The factor `(x_i - x_j + R_j)/(x_i - x_j)`. -/
noncomputable def fac (x Rv : Fin d → ℝ) (i j : Fin d) : ℝ := (x i - x j + Rv j) / (x i - x j)

lemma acoef_eq (x Rv : Fin d → ℝ) (i : Fin d) :
    Acoef x Rv i = (1 / ∑ j, Rv j) * Rv i *
      ((∏ j ∈ univ.filter (· < i), fac x Rv i j) * ∏ j ∈ univ.filter (i < ·), fac x Rv i j) := by
  unfold Acoef nGap
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  simp only [sub_self, zero_add]
  have h1 : (∏ j ∈ univ.erase i, (x i - x j + Rv j)) / ∏ j ∈ univ.erase i, (x i - x j) =
      ∏ j ∈ univ.erase i, fac x Rv i j := by
    rw [← Finset.prod_div_distrib]; rfl
  have h2 : ∏ j ∈ univ.erase i, fac x Rv i j =
      (∏ j ∈ univ.filter (· < i), fac x Rv i j) * ∏ j ∈ univ.filter (i < ·), fac x Rv i j := by
    rw [← Finset.prod_filter_mul_prod_filter_not (univ.erase i) (· < i)]
    congr 1
    · congr 1; ext j; simp only [mem_filter, mem_erase, mem_univ, Fin.lt_iff_val_lt_val, ne_eq, and_true, true_and, not_lt, Fin.le_iff_val_le_val,
        Fin.ext_iff]; omega
    · congr 1; ext j; simp only [mem_filter, mem_erase, mem_univ, Fin.lt_iff_val_lt_val, ne_eq, and_true, true_and, not_lt, Fin.le_iff_val_le_val,
        Fin.ext_iff]; omega
  rw [mul_div_assoc, mul_div_assoc, h1, h2]
  ring

section
variable (p : Fin d → ℝ) (ϵ : ℝ) (x Rv : Fin d → ℝ) (hx : x ∈ typicalRegion p ϵ)
  (hRv : IsValidRates x Rv)
include hx

lemma x_le_one (j : Fin d) : x j ≤ 1 := by
  obtain ⟨_, hnn, hs, _, _⟩ := hx
  rw [← hs]
  exact Finset.single_le_sum (fun i _ => hnn i) (mem_univ j)

lemma gap_pos {i j : Fin d} (h : i < j) (hϵ : 0 < ϵ) : 0 < x i - x j := by
  obtain ⟨_, _, _, hg, _⟩ := hx
  linarith [hg i j h]

include hRv

/-- factors above `i` lie in `[0, 1 - R_j]`. -/
lemma fac_above (hϵ : 0 < ϵ) {i j : Fin d} (hji : j < i) :
    0 ≤ fac x Rv i j ∧ fac x Rv i j ≤ 1 - Rv j := by
  have hg := gap_pos p ϵ x hx hji hϵ
  have hj1 : j.val + 1 < d := by have := i.isLt; omega
  have hR := (hRv j).2 hj1
  have hR0 := (hRv j).1
  obtain ⟨hanti, hnn, _, _, _⟩ := hx
  have hmono : x i ≤ x (nextRow j hj1) := hanti (show nextRow j hj1 ≤ i by
    simp only [nextRow, Fin.le_def]; omega)
  have hxj := x_le_one p ϵ x ⟨hanti, hnn, by assumption, by assumption, by assumption⟩ j
  unfold fac
  have hneg : x i - x j < 0 := by linarith
  constructor
  · apply div_nonneg_of_nonpos _ hneg.le
    linarith
  · rw [div_le_iff_of_neg hneg]
    have hxi := hnn i
    nlinarith
end

lemma prod_le_inv {s : Finset (Fin d)} (r f : Fin d → ℝ) (hr : ∀ j ∈ s, 0 ≤ r j)
    (hf : ∀ j ∈ s, 0 ≤ f j ∧ f j ≤ 1 - r j) :
    ∏ j ∈ s, f j ≤ 1 / (1 + ∑ j ∈ s, r j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have ih' := ih (fun j hj => hr j (mem_insert_of_mem hj)) (fun j hj => hf j (mem_insert_of_mem hj))
    have hra := hr a (mem_insert_self a s)
    have hfa := hf a (mem_insert_self a s)
    have hS : 0 ≤ ∑ j ∈ s, r j := sum_nonneg (fun j hj => hr j (mem_insert_of_mem hj))
    have hP : 0 ≤ ∏ j ∈ s, f j := prod_nonneg (fun j hj => (hf j (mem_insert_of_mem hj)).1)
    calc f a * ∏ j ∈ s, f j ≤ (1 - r a) * (1 / (1 + ∑ j ∈ s, r j)) :=
          mul_le_mul hfa.2 ih' hP (by linarith [hfa.1, hfa.2])
      _ ≤ 1 / (1 + (r a + ∑ j ∈ s, r j)) := by
          rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_nonneg hra hS, sq_nonneg (r a)]

section
variable (p : Fin d → ℝ) (ϵ : ℝ) (x Rv : Fin d → ℝ) (hx : x ∈ typicalRegion p ϵ)
  (hRv : IsValidRates x Rv)
include hx hRv

lemma tele (hϵ : 0 < ϵ) (i : Fin d) (hi : i.val + 1 < d) :
    ∏ j ∈ univ.filter (i < ·), fac x Rv i j ≤
      1 + (∑ j ∈ univ.filter (i < ·), Rv j) / (x i - x (nextRow i hi)) := by
  set G := x i - x (nextRow i hi) with hG
  have hG0 : 0 < G := gap_pos p ϵ x hx (show i < nextRow i hi by
    simp only [nextRow, Fin.lt_iff_val_lt_val]; omega) hϵ
  set J : ℕ → Finset (Fin d) := fun t => univ.filter (fun j : Fin d => i < j ∧ j.val < t) with hJ
  have key : ∀ t, i.val + 1 ≤ t → t ≤ d →
      (∏ j ∈ J t, fac x Rv i j ≤ (G + ∑ j ∈ J t, Rv j) / G) ∧
      (∀ ht : t < d, G + ∑ j ∈ J t, Rv j ≤ x i - x ⟨t, ht⟩) := by
    intro t ht1
    induction t, ht1 using Nat.le_induction with
    | base =>
      intro _
      have hJe : J (i.val + 1) = ∅ := by
        ext j; simp only [hJ, mem_filter, mem_univ, true_and, Fin.lt_iff_val_lt_val]
        simp only [Finset.notMem_empty, iff_false]; omega
      rw [hJe]
      simp only [prod_empty, sum_empty, add_zero, div_self (ne_of_gt hG0), le_refl, true_and]
      intro ht
      rfl
    | succ t ht1 ih =>
      intro htd
      have htd' : t < d := by omega
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hH := ih2 htd'
      set H := G + ∑ j ∈ J t, Rv j with hHdef
      have hS0 : 0 ≤ ∑ j ∈ J t, Rv j := sum_nonneg (fun j _ => (hRv j).1)
      have hH0 : 0 < H := by linarith
      have hins : J (t + 1) = insert (⟨t, htd'⟩ : Fin d) (J t) := by
        ext j
        simp only [hJ, mem_filter, mem_univ, true_and, mem_insert, Fin.lt_iff_val_lt_val, Fin.ext_iff]
        omega
      have hnot : (⟨t, htd'⟩ : Fin d) ∉ J t := by
        simp only [hJ, mem_filter, mem_univ, true_and]; omega
      have hit : i < (⟨t, htd'⟩ : Fin d) := by simp only [Fin.lt_iff_val_lt_val]; omega
      have hgt := gap_pos p ϵ x hx hit hϵ
      have hRt := (hRv ⟨t, htd'⟩).1
      have hfac : fac x Rv i ⟨t, htd'⟩ ≤ (H + Rv ⟨t, htd'⟩) / H := by
        unfold fac
        rw [div_le_div_iff₀ hgt hH0]
        nlinarith
      have hfac0 : 0 ≤ fac x Rv i ⟨t, htd'⟩ := by
        unfold fac; apply div_nonneg _ hgt.le; linarith
      have hP0 : 0 ≤ ∏ j ∈ J t, fac x Rv i j := by
        apply prod_nonneg
        intro j hj
        simp only [hJ, mem_filter, mem_univ, true_and] at hj
        have := gap_pos p ϵ x hx hj.1 hϵ
        unfold fac; apply div_nonneg _ this.le; linarith [(hRv j).1]
      rw [hins, prod_insert hnot, sum_insert hnot]
      constructor
      · calc fac x Rv i ⟨t, htd'⟩ * ∏ j ∈ J t, fac x Rv i j
            ≤ ((H + Rv ⟨t, htd'⟩) / H) * (H / G) :=
              mul_le_mul hfac ih1 hP0 (by positivity)
          _ = (G + (Rv ⟨t, htd'⟩ + ∑ j ∈ J t, Rv j)) / G := by
              field_simp
              ring
      · intro ht2
        have hv := (hRv ⟨t, htd'⟩).2 (by simp only; omega)
        have : nextRow (⟨t, htd'⟩ : Fin d) (by simp only; omega) = ⟨t + 1, ht2⟩ := rfl
        rw [this] at hv
        linarith
  have hJd : J d = univ.filter (i < ·) := by
    ext j; simp only [hJ, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, _⟩; exact h
    · intro h; exact ⟨h, j.isLt⟩
  have := (key d (by omega) le_rfl).1
  rw [hJd] at this
  rw [add_div, div_self (ne_of_gt hG0)] at this
  exact this

end

end S61

open S61 in
theorem solution {d : ℕ} (p : Fin d → ℝ) (ϵ : ℝ) (hϵ : 0 < ϵ) (k : Fin d)
    (x : Fin d → ℝ) (hx : x ∈ typicalRegion p ϵ) (R : ℝ) (hR : 0 < R) (Rv : Fin d → ℝ)
    (hRv : IsValidRates x Rv) (hsum : ∑ i, Rv i = R) :
    let δ : ℝ := ∑ i ∈ Finset.univ.filter (· < k), Rv i
    (1 / 8 : ℝ) * min δ (ϵ * R / (R + ϵ)) * (1 + 1 / R) ≤
        Acoef x (overhangRates x k R) k - Acoef x Rv k ∧
      ∀ i, i < k → Acoef x Rv i ≤ 2 * δ * (R + ϵ) / (R * ϵ) := by
  intro δ
  have hx' := hx
  obtain ⟨hanti, hnn, hs, hgap, _⟩ := hx'
  have hR0 : ∀ j, 0 ≤ Rv j := fun j => (hRv j).1
  have hδ0 : 0 ≤ δ := sum_nonneg (fun j _ => hR0 j)
  have hδ1 : δ ≤ 1 := by
    calc δ ≤ ∑ j ∈ univ.filter (· < k), x j := by
          apply sum_le_sum
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          have hj1 : j.val + 1 < d := by have := k.isLt; simp only [Fin.lt_iff_val_lt_val] at hj; omega
          have := (hRv j).2 hj1
          linarith [hnn (nextRow j hj1)]
      _ ≤ ∑ j, x j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hnn j)
      _ = 1 := hs
  have hsplit : ∀ i : Fin d, ∑ j, Rv j =
      (∑ j ∈ univ.filter (· < i), Rv j) + Rv i + ∑ j ∈ univ.filter (i < ·), Rv j := by
    intro i
    rw [← sum_filter_add_sum_filter_not univ (· < i)]
    have : univ.filter (fun j => ¬ j < i) = insert i (univ.filter (i < ·)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, not_lt, Fin.le_iff_val_le_val,
        Fin.lt_iff_val_lt_val, Fin.ext_iff]
      omega
    rw [this, sum_insert (by simp)]
    ring
  constructor
  · have hinj : ∀ i j : Fin d, i ≠ j → x i ≠ x j := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · have := hgap i j h; intro he; rw [he] at this; linarith
      · have := hgap j i h; intro he; rw [he] at this; linarith
    have hov : Acoef x (overhangRates x k R) k = 1 := by
      have := (lemma_S4_27 k).2.2 x hanti hinj R hR k
      simpa using this
    -- bound on A_k
    have hAk : Acoef x Rv k ≤ (R - δ) / (R * (1 + δ)) := by
      rw [acoef_eq, hsum]
      set a := ∏ j ∈ univ.filter (· < k), fac x Rv k j with ha
      set b := ∏ j ∈ univ.filter (k < ·), fac x Rv k j with hb
      have ha0 : 0 ≤ a := prod_nonneg (fun j hj => (fac_above p ϵ x Rv hx hRv hϵ
        (by simpa using hj)).1)
      have ha1 : a ≤ 1 / (1 + δ) := prod_le_inv Rv _ (fun j _ => hR0 j)
        (fun j hj => fac_above p ϵ x Rv hx hRv hϵ (by simpa using hj))
      have hb0 : 0 ≤ b := by
        apply prod_nonneg
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj
        have := gap_pos p ϵ x hx hj hϵ
        unfold fac; apply div_nonneg _ this.le; linarith [hR0 j]
      have hsk := hsplit k
      rw [hsum] at hsk
      have hkb : Rv k * b ≤ R - δ := by
        by_cases hk : k.val + 1 < d
        · have ht := tele p ϵ x Rv hx hRv hϵ k hk
          have hG := gap_pos p ϵ x hx (show k < nextRow k hk by
            simp only [nextRow, Fin.lt_iff_val_lt_val]; omega) hϵ
          have hRk := (hRv k).2 hk
          set S := ∑ j ∈ univ.filter (k < ·), Rv j with hS
          have hS0 : 0 ≤ S := sum_nonneg (fun j _ => hR0 j)
          calc Rv k * b ≤ Rv k * (1 + S / (x k - x (nextRow k hk))) :=
                mul_le_mul_of_nonneg_left ht (hR0 k)
            _ = Rv k + (Rv k / (x k - x (nextRow k hk))) * S := by field_simp
            _ ≤ Rv k + 1 * S := by
                gcongr
                rw [div_le_one hG]; exact hRk
            _ = R - δ := by linarith
        · have he : univ.filter (fun j : Fin d => k < j) = ∅ := by
            ext j; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false,
              Fin.lt_iff_val_lt_val]
            have := j.isLt; omega
          have hb1 : b = 1 := by rw [hb, he, prod_empty]
          rw [hb1, mul_one]
          rw [he, sum_empty] at hsk
          linarith
      have hRd : 0 ≤ R - δ := by
        have : 0 ≤ ∑ j ∈ univ.filter (k < ·), Rv j := sum_nonneg (fun j _ => hR0 j)
        linarith [hR0 k]
      calc 1 / R * Rv k * (a * b) = (1 / R) * a * (Rv k * b) := by ring
        _ ≤ (1 / R) * (1 / (1 + δ)) * (R - δ) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left ha1 (by positivity)) hkb
              (mul_nonneg (hR0 k) hb0) (by positivity)
        _ = (R - δ) / (R * (1 + δ)) := by field_simp
    rw [hov]
    set m := min δ (ϵ * R / (R + ϵ)) with hm
    have hm1 : m ≤ δ := min_le_left _ _
    have hm0 : 0 ≤ m := le_min hδ0 (by positivity)
    have h2 : m * (1 + δ) ≤ 8 * δ := by nlinarith
    have key : 1 - (R - δ) / (R * (1 + δ)) = δ * (R + 1) / (R * (1 + δ)) := by
      field_simp; ring
    have hL : 1 / 8 * m * (1 + 1 / R) = m * (R + 1) / (8 * R) := by field_simp
    calc 1 / 8 * m * (1 + 1 / R) = m * (R + 1) / (8 * R) := hL
      _ ≤ δ * (R + 1) / (R * (1 + δ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (R + 1) * R)]
      _ = 1 - (R - δ) / (R * (1 + δ)) := key.symm
      _ ≤ 1 - Acoef x Rv k := by linarith
  · intro i hik
    have hi1 : i.val + 1 < d := by have := k.isLt; simp only [Fin.lt_iff_val_lt_val] at hik; omega
    rw [acoef_eq, hsum]
    set a := ∏ j ∈ univ.filter (· < i), fac x Rv i j with ha
    set b := ∏ j ∈ univ.filter (i < ·), fac x Rv i j with hb
    have ha0 : 0 ≤ a := prod_nonneg (fun j hj => (fac_above p ϵ x Rv hx hRv hϵ
      (by simpa using hj)).1)
    have ha1 : a ≤ 1 := by
      apply prod_le_one (fun j hj => (fac_above p ϵ x Rv hx hRv hϵ (by simpa using hj)).1)
      intro j hj
      have := fac_above p ϵ x Rv hx hRv hϵ (show j < i by simpa using hj)
      linarith [hR0 j]
    have hb0 : 0 ≤ b := by
      apply prod_nonneg
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      have := gap_pos p ϵ x hx hj hϵ
      unfold fac; apply div_nonneg _ this.le; linarith [hR0 j]
    have ht := tele p ϵ x Rv hx hRv hϵ i hi1
    have hG : ϵ ≤ x i - x (nextRow i hi1) := hgap i _ (by simp only [nextRow, Fin.lt_iff_val_lt_val]; omega)
    set S := ∑ j ∈ univ.filter (i < ·), Rv j with hS
    have hS0 : 0 ≤ S := sum_nonneg (fun j _ => hR0 j)
    have hSR : S ≤ R := by
      have := hsplit i
      have : 0 ≤ ∑ j ∈ univ.filter (· < i), Rv j := sum_nonneg (fun j _ => hR0 j)
      linarith [hR0 i]
    have hb1 : b ≤ 1 + R / ϵ := by
      calc b ≤ 1 + S / (x i - x (nextRow i hi1)) := ht
        _ ≤ 1 + R / ϵ := by
            gcongr
    have hRi : Rv i ≤ δ := by
      apply single_le_sum (f := Rv) (fun j _ => hR0 j)
      simpa using hik
    calc 1 / R * Rv i * (a * b) ≤ 1 / R * δ * (1 * (1 + R / ϵ)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hRi (by positivity))
            (mul_le_mul ha1 hb1 hb0 zero_le_one) (mul_nonneg ha0 hb0) (by positivity)
      _ = δ * (R + ϵ) / (R * ϵ) := by field_simp; ring
      _ ≤ 2 * δ * (R + ϵ) / (R * ϵ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith
