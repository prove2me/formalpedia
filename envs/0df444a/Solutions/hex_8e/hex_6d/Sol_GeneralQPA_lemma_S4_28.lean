-- Prove2me | solution 1 for GeneralQPA.lemma_S4_28
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:52:55.137173+00:00
-- url     : https://prove2.me/submissions/6025ab7c-4832-40fb-97a4-1d71ae8bf507

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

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

namespace S428

open S61

variable {d : ℕ}

lemma prod_diff_le {ι : Type} [DecidableEq ι] (s : Finset ι) (a b c : ι → ℝ)
    (h : ∀ j ∈ s, |a j| ≤ c j ∧ |b j| ≤ c j) :
    |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ ∑ t ∈ s, |a t - b t| * ∏ j ∈ s.erase t, c j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    have ih' := ih (fun j hj => h j (mem_insert_of_mem hj))
    have hl' := h l (mem_insert_self l s)
    have hc : ∀ j ∈ s, 0 ≤ c j := fun j hj => le_trans (abs_nonneg _) (h j (mem_insert_of_mem hj)).1
    have hA : |∏ j ∈ s, a j| ≤ ∏ j ∈ s, c j := by
      rw [Finset.abs_prod]
      exact prod_le_prod (fun j _ => abs_nonneg _) (fun j hj => (h j (mem_insert_of_mem hj)).1)
    rw [prod_insert hl, prod_insert hl, sum_insert hl, erase_insert hl]
    have e : ∀ t ∈ s, ∏ j ∈ (insert l s).erase t, c j = c l * ∏ j ∈ s.erase t, c j := by
      intro t ht
      have : (insert l s).erase t = insert l (s.erase t) := by
        rw [erase_insert_of_ne (fun h' => hl (by rw [h']; exact ht))]
      rw [this, prod_insert (fun h' => hl (mem_of_mem_erase h'))]
    rw [sum_congr rfl (fun t ht => by rw [e t ht])]
    have hcl : 0 ≤ c l := le_trans (abs_nonneg _) hl'.1
    calc |a l * ∏ j ∈ s, a j - b l * ∏ j ∈ s, b j|
        = |(a l - b l) * ∏ j ∈ s, a j + b l * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| := by ring_nf
      _ ≤ |a l - b l| * |∏ j ∈ s, a j| + |b l| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ |a l - b l| * ∏ j ∈ s, c j + c l * ∑ t ∈ s, |a t - b t| * ∏ j ∈ s.erase t, c j := by
          gcongr
          exact hl'.2
      _ = |a l - b l| * ∏ j ∈ s, c j + ∑ t ∈ s, |a t - b t| * (c l * ∏ j ∈ s.erase t, c j) := by
          rw [Finset.mul_sum]
          congr 1
          apply sum_congr rfl
          intro t _
          ring

lemma acoef_erase (x Rv : Fin d → ℝ) (i : Fin d) :
    Acoef x Rv i = (1 / ∑ j, Rv j) * Rv i * ∏ j ∈ univ.erase i, fac x Rv i j := by
  unfold Acoef nGap
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  simp only [sub_self, zero_add]
  have h1 : (∏ j ∈ univ.erase i, (x i - x j + Rv j)) / ∏ j ∈ univ.erase i, (x i - x j) =
      ∏ j ∈ univ.erase i, fac x Rv i j := by
    rw [← Finset.prod_div_distrib]; rfl
  rw [mul_div_assoc, mul_div_assoc, h1]
  ring

/-- the factor of the F-symbol radicand -/
noncomputable def facF (ς lam : YD d) (i j : Fin d) : ℝ :=
  ((ς i - lam j + ((j : ℤ) - (i : ℤ)) : ℤ) : ℝ) / ((ς i - ς j + ((j : ℤ) - (i : ℤ)) : ℤ) : ℝ)

lemma fsq_erase (ς lam : YD d) (m : ℕ) (i : Fin d) :
    fSymbolSqFormula ς lam m i = (1 / (m : ℝ)) * ((ς i - lam i : ℤ) : ℝ) *
      ∏ j ∈ univ.erase i, facF ς lam i j := by
  unfold fSymbolSqFormula
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  have h1 : (∏ j ∈ univ.erase i, ((ς i - lam j + ((j : ℤ) - (i : ℤ)) : ℤ) : ℝ)) /
      ∏ j ∈ univ.erase i, ((ς i - ς j + ((j : ℤ) - (i : ℤ)) : ℤ) : ℝ) =
      ∏ j ∈ univ.erase i, facF ς lam i j := by
    rw [← Finset.prod_div_distrib]; rfl
  rw [mul_div_assoc, mul_div_assoc, h1]
  simp only [sub_self, add_zero]
  ring

end S428

namespace S428

open S61

lemma bound_gt (B M Δ N D : ℝ) (hN : 0 < N) (hB : N ≤ B) (hM : 0 ≤ M) (hΔ1 : 1 ≤ Δ)
    (hΔD : Δ ≤ D) :
    1 ≤ (B + M + Δ) / (B + Δ) ∧ (B + M + Δ) / (B + Δ) ≤ (B + M) / B ∧
      |(B + M + Δ) / (B + Δ) - (B + M) / B| / ((B + M) / B) ≤ D / N := by
  have hB0 : 0 < B := by linarith
  have hBD : 0 < B + Δ := by linarith
  have hBM : 0 < B + M := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hBD]; linarith
  · rw [div_le_div_iff₀ hBD hB0]; nlinarith
  · have e : |(B + M + Δ) / (B + Δ) - (B + M) / B| / ((B + M) / B) =
        (M / (B + M)) * (Δ / (B + Δ)) := by
      have e1 : (B + M + Δ) / (B + Δ) - (B + M) / B = -(M * Δ) / (B * (B + Δ)) := by
        field_simp; ring
      rw [e1, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
      field_simp
    rw [e]
    have h1 : M / (B + M) ≤ 1 := by rw [div_le_one hBM]; linarith
    have h2 : Δ / (B + Δ) ≤ Δ / B :=
      div_le_div_of_nonneg_left (by linarith) hB0 (by linarith)
    have h3 : Δ / B ≤ D / N := div_le_div₀ (by linarith) hΔD hN hB
    have h4 : 0 ≤ Δ / (B + Δ) := by positivity
    calc M / (B + M) * (Δ / (B + Δ)) ≤ 1 * (Δ / (B + Δ)) :=
          mul_le_mul_of_nonneg_right h1 h4
      _ ≤ D / N := by linarith

lemma bound_lt (B M Δ N D : ℝ) (hN : 0 < N) (hB : N ≤ -B) (hM : 0 ≤ M) (hMB : M ≤ -B)
    (hΔ1 : Δ ≤ -1) (hΔD : -Δ ≤ D) :
    0 ≤ (B + M + Δ) / (B + Δ) ∧ (B + M + Δ) / (B + Δ) ≤ 1 ∧
      |(B + M + Δ) / (B + Δ) - (B + M) / B| ≤ D / N := by
  have hB0 : B < 0 := by linarith
  have hBD : B + Δ < 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · apply div_nonneg_of_nonpos _ hBD.le; linarith
  · rw [div_le_one_of_neg hBD]; linarith
  · have hB' : B ≠ 0 := hB0.ne
    have hBD' : B + Δ ≠ 0 := hBD.ne
    have e : |(B + M + Δ) / (B + Δ) - (B + M) / B| = (M / (-B)) * ((-Δ) / ((-B) + (-Δ))) := by
      have e1 : (B + M + Δ) / (B + Δ) - (B + M) / B = -(M * Δ) / (B * (B + Δ)) := by
        field_simp; ring
      have hpos : 0 < B * (B + Δ) := mul_pos_of_neg_of_neg hB0 hBD
      have hnum : 0 ≤ -(M * Δ) := by nlinarith
      rw [e1, abs_of_nonneg (div_nonneg hnum hpos.le)]
      have h5 : -B ≠ 0 := by linarith
      have h6 : -B + -Δ ≠ 0 := by linarith
      field_simp
      ring
    rw [e]
    have hnB : 0 < -B := by linarith
    have h1 : M / (-B) ≤ 1 := by rw [div_le_one hnB]; exact hMB
    have h2 : (-Δ) / ((-B) + (-Δ)) ≤ (-Δ) / (-B) :=
      div_le_div_of_nonneg_left (by linarith) hnB (by linarith)
    have h3 : (-Δ) / (-B) ≤ D / N := div_le_div₀ (by linarith) hΔD hN hB
    have h4 : 0 ≤ (-Δ) / ((-B) + (-Δ)) := div_nonneg (by linarith) (by linarith)
    calc M / (-B) * ((-Δ) / ((-B) + (-Δ))) ≤ 1 * ((-Δ) / ((-B) + (-Δ))) :=
          mul_le_mul_of_nonneg_right h1 h4
      _ ≤ D / N := by linarith

end S428

namespace S428

open S61

variable {d : ℕ}

theorem part1 (p : Fin d → ℝ) (ϵ : ℝ) (hϵ : 0 < ϵ) (n : ℕ) (hn : 1 ≤ n) (ς : YD d)
    (hς : ς ∈ partitionsOf d n) (hx : normalized ς n ∈ typicalRegion p ϵ) (m : ℕ) (hm : 1 ≤ m)
    (lam : YD d) (hlam : IsValidEnv ς lam m) (i : Fin d) :
    |fSymbol ς lam m i ^ 2 -
        Acoef (normalized ς n) (fun j => ((ς j - lam j : ℤ) : ℝ) / n) i| ≤
      4 * (d : ℝ) ^ 3 / (n * ϵ) := by
  set x := normalized ς n with hxdef
  set Rv : Fin d → ℝ := fun j => ((ς j - lam j : ℤ) : ℝ) / n with hRvdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hanti : Antitone ς := (Finset.mem_filter.mp hς).2.1
  obtain ⟨hxanti, hxnn, hxs, hgap, _⟩ := hx
  have hxv : ∀ j, x j = (ς j : ℝ) / n := fun j => rfl
  have hRsum : ∑ j, Rv j = (m : ℝ) / n := by
    simp only [hRvdef]
    rw [← Finset.sum_div]
    congr 1
    have := hlam.2.2
    exact_mod_cast this
  have hval : IsValidRates x Rv := by
    intro j
    constructor
    · simp only [hRvdef]
      apply div_nonneg _ hn0.le
      have := hlam.1 j
      exact_mod_cast (by omega : (0 : ℤ) ≤ ς j - lam j)
    · intro h
      simp only [hRvdef, hxv, nextRow]
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ hn0.le
      have := hlam.2.1 j h
      simp only [nextRow] at this
      have : ((ς j - lam j : ℤ) : ℝ) ≤ ((ς j - ς ⟨j.val + 1, h⟩ : ℤ) : ℝ) := by
        exact_mod_cast (by omega)
      push_cast at this ⊢
      linarith
  have hxT : x ∈ typicalRegion p ϵ := ⟨hxanti, hxnn, hxs, hgap, by assumption⟩
  set N : ℝ := n * ϵ with hN
  have hN0 : 0 < N := by positivity
  -- real data
  set B : Fin d → ℝ := fun j => (ς i : ℝ) - ς j with hB
  set M : Fin d → ℝ := fun j => (ς j : ℝ) - lam j with hM
  set Δ : Fin d → ℝ := fun j => ((j : ℤ) : ℝ) - ((i : ℤ) : ℝ) with hΔ
  have hfac : ∀ j, j ≠ i → fac x Rv i j = (B j + M j) / B j := by
    intro j hj
    simp only [fac, hxv, hRvdef, hB, hM]
    push_cast
    have hne : (ς i : ℝ) - ς j ≠ 0 := by
      intro h0
      rcases lt_or_gt_of_ne hj with h | h
      · have := hgap j i h; simp only [hxv] at this
        have : (ς j : ℝ) / n - ς i / n = 0 := by rw [← sub_div]; rw [show (ς j : ℝ) - ς i = 0 by linarith]; simp
        linarith
      · have := hgap i j h; simp only [hxv] at this
        have : (ς i : ℝ) / n - ς j / n = 0 := by rw [← sub_div, h0]; simp
        linarith
    rw [div_eq_div_iff (by rw [← sub_div]; exact div_ne_zero hne hn0.ne') hne]
    field_simp
  have hfacF : ∀ j, facF ς lam i j = (B j + M j + Δ j) / (B j + Δ j) := by
    intro j
    simp only [facF, hB, hM, hΔ]
    push_cast
    ring_nf
  -- gap bounds
  have hBgt : ∀ j, i < j → N ≤ B j := by
    intro j h
    have := hgap i j h
    simp only [hxv] at this
    rw [← sub_div, le_div_iff₀ hn0] at this
    simp only [hB, hN]; linarith
  have hBlt : ∀ j, j < i → N ≤ -B j := by
    intro j h
    have := hgap j i h
    simp only [hxv] at this
    rw [← sub_div, le_div_iff₀ hn0] at this
    simp only [hB, hN]; linarith
  have hM0 : ∀ j, 0 ≤ M j := by
    intro j; simp only [hM]; have := hlam.1 j; exact_mod_cast (by omega : (0 : ℤ) ≤ ς j - lam j)
  have hMB : ∀ j, j < i → M j ≤ -B j := by
    intro j h
    have hj1 : j.val + 1 < d := by have := i.isLt; simp only [Fin.lt_iff_val_lt_val] at h; omega
    have h1 := hlam.2.1 j hj1
    have h2 : ς i ≤ ς (nextRow j hj1) := hanti (by simp only [nextRow, Fin.le_def]; simp only [Fin.lt_iff_val_lt_val] at h; omega)
    simp only [hM, hB]
    have : (lam j : ℝ) ≥ ς i := by exact_mod_cast (le_trans h2 h1)
    linarith
  have hΔgt : ∀ j, i < j → 1 ≤ Δ j ∧ Δ j ≤ d := by
    intro j h
    simp only [hΔ, Fin.lt_iff_val_lt_val] at h ⊢
    have := j.isLt
    constructor
    · have : ((i : ℕ) : ℤ) + 1 ≤ ((j : ℕ) : ℤ) := by omega
      have : (((i : ℕ) : ℤ) : ℝ) + 1 ≤ (((j : ℕ) : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢; linarith
    · have : ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ (d : ℤ) := by omega
      have : ((((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) : ℤ) : ℝ) ≤ ((d : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢; linarith
  have hΔlt : ∀ j, j < i → Δ j ≤ -1 ∧ -Δ j ≤ d := by
    intro j h
    simp only [hΔ, Fin.lt_iff_val_lt_val] at h ⊢
    have := i.isLt
    constructor
    · have : ((j : ℕ) : ℤ) + 1 ≤ ((i : ℕ) : ℤ) := by omega
      have : (((j : ℕ) : ℤ) : ℝ) + 1 ≤ (((i : ℕ) : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢; linarith
    · have : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≤ (d : ℤ) := by omega
      have : ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℝ) ≤ ((d : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢; linarith
  -- the dominating weights
  set c : Fin d → ℝ := fun j => if j < i then 1 else fac x Rv i j with hc
  have hcpos : ∀ j ∈ univ.erase i, 0 < c j := by
    intro j hj
    have hji := (mem_erase.mp hj).1
    simp only [hc]
    split_ifs with h
    · exact one_pos
    · have hij : i < j := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hji)
      rw [hfac j hji]
      have := hBgt j hij
      apply div_pos _ (by linarith); linarith [hM0 j]
  have hdom : ∀ j ∈ univ.erase i, |facF ς lam i j| ≤ c j ∧ |fac x Rv i j| ≤ c j := by
    intro j hj
    have hji := (mem_erase.mp hj).1
    simp only [hc]
    split_ifs with h
    · obtain ⟨f0, f1⟩ := fac_above p ϵ x Rv hxT hval hϵ h
      have hb := bound_lt (B j) (M j) (Δ j) N d hN0 (hBlt j h) (hM0 j) (hMB j h) (hΔlt j h).1 (hΔlt j h).2
      rw [hfacF j, abs_of_nonneg hb.1, abs_of_nonneg f0]
      exact ⟨hb.2.1, by linarith [hval j |>.1]⟩
    · have hij : i < j := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hji)
      have hb := bound_gt (B j) (M j) (Δ j) N d hN0 (hBgt j hij) (hM0 j) (hΔgt j hij).1 (hΔgt j hij).2
      rw [hfacF j, hfac j hji, abs_of_nonneg (by linarith [hb.1]),
        abs_of_nonneg (by linarith [hb.1, hb.2.1])]
      exact ⟨hb.2.1, le_rfl⟩
  have hterm : ∀ t ∈ univ.erase i, |facF ς lam i t - fac x Rv i t| / c t ≤ d / N := by
    intro t ht
    have hti := (mem_erase.mp ht).1
    simp only [hc]
    split_ifs with h
    · rw [div_one, hfacF t, hfac t hti]
      exact (bound_lt (B t) (M t) (Δ t) N d hN0 (hBlt t h) (hM0 t) (hMB t h) (hΔlt t h).1
        (hΔlt t h).2).2.2
    · have hit : i < t := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hti)
      rw [hfacF t, hfac t hti]
      exact (bound_gt (B t) (M t) (Δ t) N d hN0 (hBgt t hit) (hM0 t) (hΔgt t hit).1
        (hΔgt t hit).2).2.2
  set P := ∏ j ∈ univ.erase i, c j with hP
  have hP0 : 0 ≤ P := prod_nonneg (fun j hj => (hcpos j hj).le)
  have hdiff : |∏ j ∈ univ.erase i, facF ς lam i j - ∏ j ∈ univ.erase i, fac x Rv i j| ≤
      ((d : ℝ) - 1) * (d / N) * P := by
    refine (prod_diff_le _ _ _ c hdom).trans ?_
    have hsum : ∀ t ∈ univ.erase i, |facF ς lam i t - fac x Rv i t| * ∏ j ∈ (univ.erase i).erase t, c j ≤
        (d / N) * P := by
      intro t ht
      have hct := hcpos t ht
      have e : ∏ j ∈ (univ.erase i).erase t, c j = P / c t := by
        rw [hP, ← Finset.mul_prod_erase (univ.erase i) c ht]
        field_simp
      rw [e]
      calc |facF ς lam i t - fac x Rv i t| * (P / c t)
          = P * (|facF ς lam i t - fac x Rv i t| / c t) := by ring
        _ ≤ P * (d / N) := mul_le_mul_of_nonneg_left (hterm t ht) hP0
        _ = d / N * P := by ring
    calc ∑ t ∈ univ.erase i, |facF ς lam i t - fac x Rv i t| * ∏ j ∈ (univ.erase i).erase t, c j
        ≤ ∑ t ∈ univ.erase i, (d / N) * P := sum_le_sum hsum
      _ = ((d : ℝ) - 1) * (d / N) * P := by
          rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hd : 1 ≤ d := by have := i.isLt; omega
          push_cast [Nat.cast_sub hd]
          ring
  -- (m_i / m) P ≤ 1
  have hPsplit : P = ∏ j ∈ univ.filter (i < ·), fac x Rv i j := by
    rw [hP, ← Finset.prod_filter_mul_prod_filter_not (univ.erase i) (· < i)]
    have h1 : ∏ j ∈ (univ.erase i).filter (· < i), c j = 1 := by
      apply prod_eq_one
      intro j hj
      simp only [mem_filter] at hj
      simp only [hc, if_pos hj.2]
    have h2 : (univ.erase i).filter (fun j => ¬ j < i) = univ.filter (i < ·) := by
      ext j
      simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, not_lt, ne_eq,
        Fin.lt_iff_val_lt_val, Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    rw [h1, one_mul, h2]
    apply prod_congr rfl
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    simp only [hc, if_neg (not_lt.mpr hj.le)]
  have hRi : Rv i = M i / n := by simp only [hRvdef, hM]; push_cast; ring
  have hsplit : ∑ j, Rv j =
      (∑ j ∈ univ.filter (· < i), Rv j) + Rv i + ∑ j ∈ univ.filter (i < ·), Rv j := by
    rw [← sum_filter_add_sum_filter_not univ (· < i)]
    have : univ.filter (fun j => ¬ j < i) = insert i (univ.filter (i < ·)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, not_lt, Fin.le_iff_val_le_val,
        Fin.lt_iff_val_lt_val, Fin.ext_iff]
      omega
    rw [this, sum_insert (by simp)]
    ring
  have hRvP : Rv i * P ≤ (m : ℝ) / n := by
    have hR0 : ∀ j, 0 ≤ Rv j := fun j => (hval j).1
    have hlow : 0 ≤ ∑ j ∈ univ.filter (· < i), Rv j := sum_nonneg (fun j _ => hR0 j)
    by_cases hi : i.val + 1 < d
    · have ht := tele p ϵ x Rv hxT hval hϵ i hi
      have hG := gap_pos p ϵ x hxT (show i < nextRow i hi by
        simp only [nextRow, Fin.lt_iff_val_lt_val]; omega) hϵ
      have hRi' := (hval i).2 hi
      set S := ∑ j ∈ univ.filter (i < ·), Rv j with hS
      have hS0 : 0 ≤ S := sum_nonneg (fun j _ => hR0 j)
      rw [hPsplit]
      calc Rv i * ∏ j ∈ univ.filter (i < ·), fac x Rv i j
          ≤ Rv i * (1 + S / (x i - x (nextRow i hi))) := mul_le_mul_of_nonneg_left ht (hR0 i)
        _ = Rv i + (Rv i / (x i - x (nextRow i hi))) * S := by field_simp
        _ ≤ Rv i + 1 * S := by
            gcongr
            rw [div_le_one hG]; exact hRi'
        _ ≤ (m : ℝ) / n := by rw [← hRsum, hsplit]; linarith
    · have he : univ.filter (fun j : Fin d => i < j) = ∅ := by
        ext j; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false,
          Fin.lt_iff_val_lt_val]
        have := j.isLt; omega
      rw [hPsplit, he, prod_empty, mul_one, ← hRsum, hsplit, he, sum_empty]
      linarith
  have hMiP : M i / m * P ≤ 1 := by
    have : M i / m * P = (n / m) * (Rv i * P) := by rw [hRi]; field_simp
    rw [this]
    calc (n : ℝ) / m * (Rv i * P) ≤ (n / m) * (m / n) := mul_le_mul_of_nonneg_left hRvP (by positivity)
      _ = 1 := by field_simp
  -- assemble
  have hrem : RemovableAt ς i := by
    intro h
    have := hgap i (nextRow i h) (by simp only [nextRow, Fin.lt_iff_val_lt_val]; omega)
    simp only [hxv] at this
    rw [← sub_div, le_div_iff₀ hn0] at this
    have h2 : (0 : ℝ) < (ς i : ℝ) - ς (nextRow i h) := by nlinarith
    have h3 : (0 : ℤ) < ς i - ς (nextRow i h) := by exact_mod_cast h2
    omega
  have hfq : fSymbolSqFormula ς lam m i = M i / m * ∏ j ∈ univ.erase i, facF ς lam i j := by
    rw [fsq_erase]; simp only [hM]; push_cast; ring
  have hfq0 : 0 ≤ fSymbolSqFormula ς lam m i := by
    rw [hfq]
    apply mul_nonneg (div_nonneg (hM0 i) hm0.le)
    apply prod_nonneg
    intro j hj
    have hd := hdom j hj
    have hji := (mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hji with h | h
    · rw [hfacF j]
      exact (bound_lt (B j) (M j) (Δ j) N d hN0 (hBlt j h) (hM0 j) (hMB j h) (hΔlt j h).1
        (hΔlt j h).2).1
    · rw [hfacF j]
      have := (bound_gt (B j) (M j) (Δ j) N d hN0 (hBgt j h) (hM0 j) (hΔgt j h).1
        (hΔgt j h).2).1
      linarith
  have hfs : fSymbol ς lam m i ^ 2 = fSymbolSqFormula ς lam m i := by
    unfold fSymbol
    rw [if_pos hrem, Real.sq_sqrt hfq0]
  have hA : Acoef x Rv i = M i / m * ∏ j ∈ univ.erase i, fac x Rv i j := by
    rw [acoef_erase, hRsum, hRi]
    field_simp
  rw [hfs, hfq, hA, ← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (hM0 i) hm0.le)]
  have hd1 : (1 : ℝ) ≤ d := by have := i.isLt; exact_mod_cast (by omega : 1 ≤ d)
  calc M i / m * |∏ j ∈ univ.erase i, facF ς lam i j - ∏ j ∈ univ.erase i, fac x Rv i j|
      ≤ M i / m * (((d : ℝ) - 1) * (d / N) * P) :=
        mul_le_mul_of_nonneg_left hdiff (div_nonneg (hM0 i) hm0.le)
    _ = ((d : ℝ) - 1) * (d / N) * (M i / m * P) := by ring
    _ ≤ ((d : ℝ) - 1) * (d / N) * 1 := by
        apply mul_le_mul_of_nonneg_left hMiP
        apply mul_nonneg (by linarith) (by positivity)
    _ ≤ 4 * (d : ℝ) ^ 3 / (n * ϵ) := by
        rw [mul_one, ← hN]
        have e : ((d : ℝ) - 1) * (d / N) = (((d : ℝ) - 1) * d) / N := by ring
        rw [e]
        apply div_le_div_of_nonneg_right _ hN0.le
        have h1 : ((d : ℝ) - 1) * d ≤ d * d := by nlinarith
        have h2 : (d : ℝ) * d ≤ d ^ 3 := by nlinarith
        nlinarith

end S428

namespace S428

open S61

variable {d : ℕ}

section
variable (p : Fin d → ℝ) (ϵ : ℝ) (x v : Fin d → ℝ) (hx : x ∈ typicalRegion p ϵ)
  (hv : IsValidRates x v)
include hx hv

lemma fac_ge_one (hϵ : 0 < ϵ) {i j : Fin d} (h : i < j) : 1 ≤ fac x v i j := by
  have hg := gap_pos p ϵ x hx h hϵ
  unfold fac
  rw [le_div_iff₀ hg]
  linarith [(hv j).1]

/-- `v_i · Π_{j>i} f_{ij} ≤ Σ v` and `Π_{j>i} f_{ij} ≤ 1 + (Σ v)/ϵ`. -/
lemma below_bounds (hϵ : 0 < ϵ) (i : Fin d) :
    v i * ∏ j ∈ univ.filter (i < ·), fac x v i j ≤ ∑ j, v j ∧
      ∏ j ∈ univ.filter (i < ·), fac x v i j ≤ 1 + (∑ j, v j) / ϵ := by
  have hv0 : ∀ j, 0 ≤ v j := fun j => (hv j).1
  have hsplit : ∑ j, v j =
      (∑ j ∈ univ.filter (· < i), v j) + v i + ∑ j ∈ univ.filter (i < ·), v j := by
    rw [← sum_filter_add_sum_filter_not univ (· < i)]
    have : univ.filter (fun j => ¬ j < i) = insert i (univ.filter (i < ·)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, not_lt, Fin.le_iff_val_le_val,
        Fin.lt_iff_val_lt_val, Fin.ext_iff]
      omega
    rw [this, sum_insert (by simp)]
    ring
  have hlow : 0 ≤ ∑ j ∈ univ.filter (· < i), v j := sum_nonneg (fun j _ => hv0 j)
  set S := ∑ j ∈ univ.filter (i < ·), v j with hS
  have hS0 : 0 ≤ S := sum_nonneg (fun j _ => hv0 j)
  have hT : 0 ≤ ∑ j, v j := sum_nonneg (fun j _ => hv0 j)
  by_cases hi : i.val + 1 < d
  · have ht := tele p ϵ x v hx hv hϵ i hi
    have hG := gap_pos p ϵ x hx (show i < nextRow i hi by
      simp only [nextRow, Fin.lt_iff_val_lt_val]; omega) hϵ
    have hGe : ϵ ≤ x i - x (nextRow i hi) := hx.2.2.2.1 i _ (by
      simp only [nextRow, Fin.lt_iff_val_lt_val]; omega)
    have hvi := (hv i).2 hi
    constructor
    · calc v i * ∏ j ∈ univ.filter (i < ·), fac x v i j
          ≤ v i * (1 + S / (x i - x (nextRow i hi))) := mul_le_mul_of_nonneg_left ht (hv0 i)
        _ = v i + (v i / (x i - x (nextRow i hi))) * S := by field_simp
        _ ≤ v i + 1 * S := by
            gcongr
            rw [div_le_one hG]; exact hvi
        _ ≤ ∑ j, v j := by rw [hsplit]; linarith
    · calc ∏ j ∈ univ.filter (i < ·), fac x v i j ≤ 1 + S / (x i - x (nextRow i hi)) := ht
        _ ≤ 1 + (∑ j, v j) / ϵ := by
            gcongr
            rw [hsplit]; linarith [hv0 i]
  · have he : univ.filter (fun j : Fin d => i < j) = ∅ := by
      ext j; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false,
        Fin.lt_iff_val_lt_val]
      have := j.isLt; omega
    rw [he, prod_empty, mul_one]
    have hS' : S = 0 := by rw [hS, he, sum_empty]
    constructor
    · rw [hsplit]; linarith
    · have : 0 ≤ (∑ j, v j) / ϵ := div_nonneg hT hϵ.le
      linarith

/-- the bound on the partial derivatives of `A_i` -/
lemma pd_bound (hϵ : 0 < ϵ) (R : ℝ) (hR : 0 < R) (hsum : ∑ j, v j = R) (i l : Fin d) :
    |1 / R * (∏ j ∈ univ.erase l, (x i - x j + v j)) / ∏ j ∈ univ.erase i, (x i - x j)| ≤
      (R + ϵ) / (R * ϵ) := by
  have hv0 : ∀ j, 0 ≤ v j := fun j => (hv j).1
  obtain ⟨hb1, hb2⟩ := below_bounds p ϵ x v hx hv hϵ i
  rw [hsum] at hb1 hb2
  set b := ∏ j ∈ univ.filter (i < ·), fac x v i j with hb
  set c : Fin d → ℝ := fun j => if j < i then 1 else fac x v i j with hc
  have hc1 : ∀ j ∈ univ.erase i, 1 ≤ c j := by
    intro j hj
    have hji := (mem_erase.mp hj).1
    simp only [hc]
    split_ifs with h
    · exact le_rfl
    · exact fac_ge_one p ϵ x v hx hv hϵ (lt_of_le_of_ne (not_lt.mp h) (Ne.symm hji))
  have habs : ∀ j ∈ univ.erase i, |fac x v i j| ≤ c j := by
    intro j hj
    have hji := (mem_erase.mp hj).1
    simp only [hc]
    split_ifs with h
    · obtain ⟨f0, f1⟩ := fac_above p ϵ x v hx hv hϵ h
      rw [abs_of_nonneg f0]; linarith [hv0 j]
    · have := fac_ge_one p ϵ x v hx hv hϵ (lt_of_le_of_ne (not_lt.mp h) (Ne.symm hji))
      rw [abs_of_nonneg (by linarith)]
  have hPc : ∏ j ∈ univ.erase i, c j = b := by
    rw [← Finset.prod_filter_mul_prod_filter_not (univ.erase i) (· < i)]
    have h1 : ∏ j ∈ (univ.erase i).filter (· < i), c j = 1 := by
      apply prod_eq_one
      intro j hj
      simp only [mem_filter] at hj
      simp only [hc, if_pos hj.2]
    have h2 : (univ.erase i).filter (fun j => ¬ j < i) = univ.filter (i < ·) := by
      ext j
      simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, not_lt, ne_eq,
        Fin.lt_iff_val_lt_val, Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    rw [h1, one_mul, h2, hb]
    apply prod_congr rfl
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    simp only [hc, if_neg (not_lt.mpr hj.le)]
  have hb0 : 0 ≤ b := by rw [← hPc]; exact prod_nonneg (fun j hj => le_trans zero_le_one (hc1 j hj))
  have hRe : 0 < R * ϵ := mul_pos hR hϵ
  by_cases hli : l = i
  · subst hli
    have e : 1 / R * (∏ j ∈ univ.erase l, (x l - x j + v j)) / ∏ j ∈ univ.erase l, (x l - x j) =
        1 / R * ∏ j ∈ univ.erase l, fac x v l j := by
      rw [mul_div_assoc, ← Finset.prod_div_distrib]; rfl
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / R)]
    have hprod : |∏ j ∈ univ.erase l, fac x v l j| ≤ b := by
      rw [Finset.abs_prod, ← hPc]
      exact prod_le_prod (fun j _ => abs_nonneg _) habs
    calc 1 / R * |∏ j ∈ univ.erase l, fac x v l j| ≤ 1 / R * (1 + R / ϵ) :=
          mul_le_mul_of_nonneg_left (hprod.trans hb2) (by positivity)
      _ = (R + ϵ) / (R * ϵ) := by field_simp; ring
  · -- l ≠ i
    have hl : l ∈ univ.erase i := mem_erase.mpr ⟨hli, mem_univ l⟩
    have hil : i ∈ univ.erase l := mem_erase.mpr ⟨Ne.symm hli, mem_univ i⟩
    set E := (univ.erase i).erase l with hE
    have hE' : (univ.erase l).erase i = E := by
      rw [hE]; ext j; simp only [mem_erase, mem_univ, and_true]; tauto
    have hgl : ϵ ≤ |x i - x l| := by
      rcases lt_or_gt_of_ne hli with h | h
      · have := hx.2.2.2.1 l i h; rw [abs_of_neg (by linarith)]; linarith
      · have := hx.2.2.2.1 i l h; rw [abs_of_pos (by linarith)]; linarith
    have hgl0 : x i - x l ≠ 0 := by intro h0; rw [h0, abs_zero] at hgl; linarith
    have e : 1 / R * (∏ j ∈ univ.erase l, (x i - x j + v j)) / ∏ j ∈ univ.erase i, (x i - x j) =
        1 / R * (v i / (x i - x l)) * ∏ j ∈ E, fac x v i j := by
      rw [← Finset.mul_prod_erase (univ.erase l) _ hil, ← Finset.mul_prod_erase (univ.erase i) _ hl,
        hE', ← hE]
      simp only [sub_self, zero_add]
      have hEne : ∏ j ∈ E, (x i - x j) ≠ 0 := by
        apply prod_ne_zero_iff.mpr
        intro j hj
        rw [hE, mem_erase, mem_erase] at hj
        intro h0
        rcases lt_or_gt_of_ne hj.2.1 with h | h
        · have := hx.2.2.2.1 j i h; linarith
        · have := hx.2.2.2.1 i j h; linarith
      have : ∏ j ∈ E, fac x v i j = (∏ j ∈ E, (x i - x j + v j)) / ∏ j ∈ E, (x i - x j) := by
        rw [← Finset.prod_div_distrib]; rfl
      rw [this]
      field_simp
    rw [e, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / R), abs_div,
      abs_of_nonneg (hv0 i)]
    have hEprod : |∏ j ∈ E, fac x v i j| ≤ b := by
      rw [Finset.abs_prod]
      calc ∏ j ∈ E, |fac x v i j| ≤ ∏ j ∈ E, c j :=
            prod_le_prod (fun j _ => abs_nonneg _) (fun j hj => habs j (mem_of_mem_erase hj))
        _ ≤ ∏ j ∈ univ.erase i, c j := by
            rw [← Finset.mul_prod_erase (univ.erase i) c hl, ← hE]
            have hcl := hc1 l hl
            have : 0 ≤ ∏ j ∈ E, c j := prod_nonneg (fun j hj =>
              le_trans zero_le_one (hc1 j (mem_of_mem_erase hj)))
            nlinarith
        _ = b := hPc
    have hpos : 0 < |x i - x l| := lt_of_lt_of_le hϵ hgl
    calc 1 / R * (v i / |x i - x l|) * |∏ j ∈ E, fac x v i j|
        ≤ 1 / R * (v i / ϵ) * b := by
          apply mul_le_mul _ hEprod (abs_nonneg _) (mul_nonneg (by positivity) (div_nonneg (hv0 i) hϵ.le))
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_left (hv0 i) hϵ hgl
      _ = (v i * b) / (R * ϵ) := by field_simp
      _ ≤ R / (R * ϵ) := div_le_div_of_nonneg_right hb1 hRe.le
      _ ≤ (R + ϵ) / (R * ϵ) := div_le_div_of_nonneg_right (by linarith) hRe.le

end

theorem part2 (p : Fin d → ℝ) (ϵ : ℝ) (hϵ : 0 < ϵ) (x : Fin d → ℝ) (hx : x ∈ typicalRegion p ϵ)
    (Rv Rv' : Fin d → ℝ) (hRv : IsValidRates x Rv) (hRv' : IsValidRates x Rv') (R : ℝ)
    (hR : 0 < R) (hs : ∑ j, Rv j = R) (hs' : ∑ j, Rv' j = R) (i : Fin d) :
    |Acoef x Rv i - Acoef x Rv' i| ≤ (R + ϵ) / (R * ϵ) * ∑ j, |Rv j - Rv' j| := by
  set D := ∏ j ∈ univ.erase i, (x i - x j) with hD
  set w : ℝ → Fin d → ℝ := fun t j => Rv j + t * (Rv' j - Rv j) with hw
  set G : ℝ → ℝ := fun t => 1 / R * (∏ j, (x i - x j + w t j)) / D with hG
  set G' : ℝ → ℝ := fun t => 1 / R * (∑ l, (∏ j ∈ univ.erase l, (x i - x j + w t j)) *
    (Rv' l - Rv l)) / D with hG'
  have hderiv : ∀ t, HasDerivAt G (G' t) t := by
    intro t
    have hf : ∀ j ∈ (univ : Finset (Fin d)), HasDerivAt (fun s => x i - x j + w s j)
        (Rv' j - Rv j) t := by
      intro j _
      have h1 : HasDerivAt (fun s : ℝ => s * (Rv' j - Rv j)) (1 * (Rv' j - Rv j)) t :=
        (hasDerivAt_id t).mul_const _
      have h2 := (h1.const_add (Rv j)).const_add (x i - x j)
      simp only [one_mul] at h2
      convert h2 using 1
    have hp := HasDerivAt.fun_finsetProd hf
    have hp' : HasDerivAt (fun s => ∏ j, (x i - x j + w s j))
        (∑ l, (∏ j ∈ univ.erase l, (x i - x j + w t j)) * (Rv' l - Rv l)) t :=
      hp.congr_deriv (Finset.sum_congr rfl (fun l _ => rfl))
    exact (hp'.const_mul (1 / R)).div_const D
  have hG0 : G 0 = Acoef x Rv i := by
    simp only [hG, hw, zero_mul, add_zero, Acoef, nGap, hs, hD]
  have hG1 : G 1 = Acoef x Rv' i := by
    simp only [hG, hw, one_mul, Acoef, nGap, hs', hD]
    congr 3; funext j; ring
  obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope G G' zero_lt_one
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt) (fun t _ => hderiv t)
  rw [hG0, hG1, sub_zero, div_one] at hmvt
  rw [abs_sub_comm, ← hmvt]
  -- validity of the intermediate point
  have hξ0 : 0 ≤ ξ := hξ.1.le
  have hξ1 : ξ ≤ 1 := hξ.2.le
  have hwv : IsValidRates x (w ξ) := by
    intro j
    have e : w ξ j = (1 - ξ) * Rv j + ξ * Rv' j := by simp only [hw]; ring
    constructor
    · rw [e]; have := (hRv j).1; have := (hRv' j).1; positivity
    · intro h
      rw [e]
      have h1 := (hRv j).2 h
      have h2 := (hRv' j).2 h
      nlinarith
  have hws : ∑ j, w ξ j = R := by
    simp only [hw, sum_add_distrib, ← mul_sum, sum_sub_distrib, hs, hs']; ring
  simp only [hG']
  rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro l _
  have hb := pd_bound p ϵ x (w ξ) hx hwv hϵ R hR hws i l
  have e : 1 / R * ((∏ j ∈ univ.erase l, (x i - x j + w ξ j)) * (Rv' l - Rv l) / D) =
      (1 / R * (∏ j ∈ univ.erase l, (x i - x j + w ξ j)) / D) * (Rv' l - Rv l) := by ring
  rw [e, abs_mul, abs_sub_comm (Rv' l) (Rv l)]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

end S428
theorem solution {d : ℕ} (p : Fin d → ℝ) (ϵ : ℝ) (hϵ : 0 < ϵ) :
    (∀ n : ℕ, 1 ≤ n → ∀ ς ∈ partitionsOf d n, normalized ς n ∈ typicalRegion p ϵ →
      ∀ m : ℕ, 1 ≤ m → ∀ lam : YD d, IsValidEnv ς lam m → ∀ i : Fin d,
        |fSymbol ς lam m i ^ 2 -
            Acoef (normalized ς n) (fun j => ((ς j - lam j : ℤ) : ℝ) / n) i| ≤
          4 * (d : ℝ) ^ 3 / (n * ϵ)) ∧
    (∀ x ∈ typicalRegion p ϵ, ∀ Rv Rv' : Fin d → ℝ, IsValidRates x Rv → IsValidRates x Rv' →
      ∀ R : ℝ, 0 < R → ∑ j, Rv j = R → ∑ j, Rv' j = R → ∀ i,
        |Acoef x Rv i - Acoef x Rv' i| ≤ (R + ϵ) / (R * ϵ) * ∑ j, |Rv j - Rv' j|) :=
  ⟨fun n hn ς hς hx m hm lam hlam i => S428.part1 p ϵ hϵ n hn ς hς hx m hm lam hlam i,
   fun x hx Rv Rv' hRv hRv' R hR hs hs' i => S428.part2 p ϵ hϵ x hx Rv Rv' hRv hRv' R hR hs hs' i⟩
