-- Prove2me | solution 1 for KMPMixing.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @SuperCat
-- created : 2026-12-01T20:23:07.214856+00:00
-- url     : https://prove2.me/submissions/2cac3d94-27d7-4b55-939a-3ecf54cf43d0

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
open MeasureTheory


/-- A shared uniform draw gives the two uniform marginals and preserves the endpoint distance. -/
private theorem floorSplit (B D : ℕ) :
    ((∀ z : ℕ, z ≤ B →
        volume {ξ : ℝ | ξ ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊((B : ℝ) + 1) * ξ⌋₊ = z} =
          ENNReal.ofReal (1 / ((B : ℝ) + 1))) ∧
      (∀ z : ℕ, z ≤ D →
        volume {ξ : ℝ | ξ ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊((D : ℝ) + 1) * ξ⌋₊ = z} =
          ENNReal.ofReal (1 / ((D : ℝ) + 1))) ∧
      ∀ ξ ∈ Set.Ico (0 : ℝ) 1,
        |((⌊((B : ℝ) + 1) * ξ⌋₊ : ℕ) : ℤ) - ((⌊((D : ℝ) + 1) * ξ⌋₊ : ℕ) : ℤ)| +
          |((B : ℤ) - ((⌊((B : ℝ) + 1) * ξ⌋₊ : ℕ) : ℤ)) -
            ((D : ℤ) - ((⌊((D : ℝ) + 1) * ξ⌋₊ : ℕ) : ℤ))| =
          |(B : ℤ) - (D : ℤ)|) := by
  have uniform (N z : ℕ) (hz : z ≤ N) :
      volume {ξ : ℝ | ξ ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊((N : ℝ) + 1) * ξ⌋₊ = z} =
        ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
    have hN : 0 < (N : ℝ) + 1 := by positivity
    have hset : {ξ : ℝ | ξ ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊((N : ℝ) + 1) * ξ⌋₊ = z} =
        Set.Ico ((z : ℝ) / (N + 1)) (((z : ℝ) + 1) / (N + 1)) := by
      ext ξ
      change (ξ ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊((N : ℝ) + 1) * ξ⌋₊ = z) ↔ _ ∧ _
      constructor
      · rintro ⟨hξ, hf⟩
        obtain ⟨hl, hu⟩ := (Nat.floor_eq_iff (mul_nonneg hN.le hξ.1)).1 hf
        exact ⟨(div_le_iff₀ hN).2 (by simpa only [mul_comm] using hl),
          (lt_div_iff₀ hN).2 (by simpa only [mul_comm] using hu)⟩
      · rintro ⟨hl, hu⟩
        have hξ : 0 ≤ ξ := le_trans (by positivity : 0 ≤ (z : ℝ) / (N + 1)) hl
        have hzN : (z : ℝ) ≤ N := by exact_mod_cast hz
        refine ⟨⟨hξ, hu.trans_le ((div_le_iff₀ hN).2 (by linarith))⟩,
          (Nat.floor_eq_iff (mul_nonneg hN.le hξ)).2 ⟨?_, ?_⟩⟩
        · simpa only [mul_comm] using (div_le_iff₀ hN).1 hl
        · simpa only [mul_comm] using (lt_div_iff₀ hN).1 hu
    rw [hset, Real.volume_Ico, ← sub_div]
    norm_num
  refine ⟨uniform B, uniform D, ?_⟩
  intro ξ hξ
  have slope (m n : ℕ) (hmn : m ≤ n) :
      ⌊((m : ℝ) + 1) * ξ⌋₊ ≤ ⌊((n : ℝ) + 1) * ξ⌋₊ ∧
      ⌊((n : ℝ) + 1) * ξ⌋₊ + m ≤ ⌊((m : ℝ) + 1) * ξ⌋₊ + n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    push_cast
    constructor
    · exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) hξ.1)
    · have he : ((m : ℝ) + k + 1) * ξ ≤ ((m : ℝ) + 1) * ξ + k := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hξ.2.le)]
      have hs := Nat.floor_mono he
      rw [Nat.floor_add_natCast (mul_nonneg (by positivity) hξ.1)] at hs
      omega
  rcases le_total B D with h | h
  · obtain ⟨h₁, h₂⟩ := slope B D h
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> omega
  · obtain ⟨h₁, h₂⟩ := slope D B h
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> omega

/-- Complete a partial coupling by pairing the unused row and column masses. -/
private theorem completePartialCoupling
    {I J : Type*} [Fintype I] [Fintype J]
    (u : I → ℝ) (v : J → ℝ) (g : I × J → ℝ)
    (bad : I × J → Prop) [DecidablePred bad]
    (hu : ∑ i, u i = 1) (hv : ∑ j, v j = 1)
    (hg : ∀ p, 0 ≤ g p)
    (hr : ∀ i, ∑ j, g (i, j) ≤ u i)
    (hc : ∀ j, ∑ i, g (i, j) ≤ v j)
    (hz : ∀ p, bad p → g p = 0) :
    ∃ q : I × J → ℝ, (∀ p, 0 ≤ q p) ∧
      (∀ i, ∑ j, q (i, j) = u i) ∧
      (∀ j, ∑ i, q (i, j) = v j) ∧
      (∑ p, if bad p then q p else 0) ≤ 1 - ∑ p, g p := by
  classical
  let r (i : I) := u i - ∑ j, g (i, j)
  let c (j : J) := v j - ∑ i, g (i, j)
  let d := 1 - ∑ p, g p
  have hr0 (i) : 0 ≤ r i := sub_nonneg.mpr (hr i)
  have hc0 (j) : 0 ≤ c j := sub_nonneg.mpr (hc j)
  have hR : ∑ i, r i = d := by
    dsimp [r, d]
    rw [Finset.sum_sub_distrib, hu, Fintype.sum_prod_type]
  have hC : ∑ j, c j = d := by
    dsimp [c, d]
    rw [Finset.sum_sub_distrib, hv, Fintype.sum_prod_type, Finset.sum_comm]
  have hd : 0 ≤ d := hR ▸ Finset.sum_nonneg (fun i _ => hr0 i)
  -- When the residual mass is zero, every residual row and column is already zero.
  let extra (p : I × J) := r p.1 * c p.2 / d
  have he0 (p) : 0 ≤ extra p := div_nonneg (mul_nonneg (hr0 _) (hc0 _)) hd
  have hER (i : I) : ∑ j, extra (i, j) = r i := by
    change (∑ j, r i * c j / d) = r i
    rw [← Finset.sum_div, ← Finset.mul_sum, hC]
    by_cases h : d = 0
    · have hi : r i ≤ d := hR ▸ Finset.single_le_sum (fun k _ => hr0 k) (Finset.mem_univ i)
      rw [h] at hi ⊢
      simp [le_antisymm hi (hr0 i)]
    · exact mul_div_cancel_right₀ _ h
  have hEC (j : J) : ∑ i, extra (i, j) = c j := by
    change (∑ i, r i * c j / d) = c j
    rw [← Finset.sum_div, ← Finset.sum_mul, hR]
    by_cases h : d = 0
    · have hj : c j ≤ d := hC ▸ Finset.single_le_sum (fun k _ => hc0 k) (Finset.mem_univ j)
      rw [h] at hj ⊢
      simp [le_antisymm hj (hc0 j)]
    · rw [mul_comm]
      exact mul_div_cancel_right₀ _ h
  refine ⟨fun p => g p + extra p, fun p => add_nonneg (hg p) (he0 p), ?_, ?_, ?_⟩
  · intro i
    rw [Finset.sum_add_distrib, hER]
    dsimp [r]
    ring
  · intro j
    rw [Finset.sum_add_distrib, hEC]
    dsimp [c]
    ring
  · calc
      (∑ p, if bad p then g p + extra p else 0) ≤ ∑ p, extra p := by
        apply Finset.sum_le_sum
        intro p _
        by_cases h : bad p
        · simp [h, hz p h]
        · simpa [h] using he0 p
      _ = d := by
        rw [Fintype.sum_prod_type]
        simpa only [hER] using hR

private theorem sum_over_injective_fiber {I J : Type*} [Fintype I] [DecidableEq J]
    (f : I → J) (hf : Function.Injective f) (j : J) (w : ℝ) (hw : 0 ≤ w) :
    (∑ i, if f i = j then w else 0) ≤ w := by
  classical
  by_cases hj : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := hj
    simp [hf.eq_iff]
  · have hn (i : I) : f i ≠ j := fun he => hj ⟨i, he⟩
    simpa [hn] using hw

private theorem nat_gap_le {a b : ℕ} {h : ℝ} (hab : |(a : ℝ) - b| ≤ h) :
    ((max a b - min a b : ℕ) : ℝ) ≤ h := by
  rcases le_total a b with hle | hle
  · rw [max_eq_right hle, min_eq_left hle, Nat.cast_sub hle]
    linarith [(abs_le.mp hab).1]
  · rw [max_eq_left hle, min_eq_right hle, Nat.cast_sub hle]
    exact (abs_le.mp hab).2

/-- Place equal atoms at target positions shared by the two shifted intervals. -/
private theorem alignedMass (B D A C : ℕ) (h L : ℝ) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hAC : |(A : ℝ) - C| ≤ h) (hBD : |(B : ℝ) - D| ≤ h)
    (hLB : L ≤ B) :
    ∃ g : Fin (B + 1) × Fin (D + 1) → ℝ,
      (∀ p, 0 ≤ g p) ∧
      (∀ x, ∑ y, g (x,y) ≤ 1 / ((B : ℝ) + 1)) ∧
      (∀ y, ∑ x, g (x,y) ≤ 1 / ((D : ℝ) + 1)) ∧
      (∀ p, A + (p.1 : ℕ) ≠ C + (p.2 : ℕ) → g p = 0) ∧
      1 - (∑ p, g p) ≤ 3 * h / (L + 1) := by
  classical
  -- The common atoms start at the larger left endpoint. Truncated subtraction also covers disjoint intervals.
  let gap := max A C - min A C
  let k := min B D + 1 - gap
  let N := max B D + 1
  let w : ℝ := 1 / N
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  let row (i : Fin k) : Fin (B + 1) :=
    ⟨max A C - A + i.val, by have := i.isLt; dsimp [k, gap] at this; omega⟩
  let col (i : Fin k) : Fin (D + 1) :=
    ⟨max A C - C + i.val, by have := i.isLt; dsimp [k, gap] at this; omega⟩
  have hr : Function.Injective row := by
    intro i j he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  have hc : Function.Injective col := by
    intro i j he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  have hequal (i : Fin k) : A + (row i).val = C + (col i).val := by
    dsimp [row, col]; omega
  let g (p : Fin (B + 1) × Fin (D + 1)) : ℝ :=
    ∑ i : Fin k, if row i = p.1 ∧ col i = p.2 then w else 0
  have hrow (x : Fin (B+1)) :
      (∑ y, g (x,y)) = ∑ i, if row i = x then w else 0 := by
    simp only [g]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : row i = x <;> simp [he]
  have hcol (y : Fin (D+1)) :
      (∑ x, g (x,y)) = ∑ i, if col i = y then w else 0 := by
    simp only [g]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : col i = y <;> simp [he]
  have htotal : (∑ p, g p) = (k : ℝ) * w := by
    rw [Fintype.sum_prod_type]
    simp_rw [hrow]
    rw [Finset.sum_comm]
    simp
  have hBN : (B : ℝ) + 1 ≤ N := by exact_mod_cast (show B + 1 ≤ N by dsimp [N]; omega)
  have hDN : (D : ℝ) + 1 ≤ N := by exact_mod_cast (show D + 1 ≤ N by dsimp [N]; omega)
  refine ⟨g, fun p => Finset.sum_nonneg (fun i _ => ?_), ?_, ?_, ?_, ?_⟩
  · change 0 ≤ (if row i = p.1 ∧ col i = p.2 then w else 0)
    split
    · exact hw
    · exact le_rfl
  · intro x
    rw [hrow]
    exact (sum_over_injective_fiber row hr x w hw).trans (one_div_le_one_div_of_le (by positivity) hBN)
  · intro y
    rw [hcol]
    exact (sum_over_injective_fiber col hc y w hw).trans (one_div_le_one_div_of_le (by positivity) hDN)
  · intro p bad
    apply Finset.sum_eq_zero
    intro i _
    have hne : ¬ (row i = p.1 ∧ col i = p.2) := by
      rintro ⟨hr', hc'⟩
      exact bad (by simpa only [← hr', ← hc'] using hequal i)
    simp [hne]
  · have hcount : N ≤ k + gap + (max B D - min B D) := by dsimp [k, gap, N]; omega
    have hreal : (N : ℝ) ≤ (k : ℝ) + (gap : ℝ) + ((max B D - min B D : ℕ) : ℝ) := by
      exact_mod_cast hcount
    have hloss : (N : ℝ) - k ≤ 3 * h := by
      linarith [nat_gap_le hBD, show (gap : ℝ) ≤ h from nat_gap_le hAC]
    rw [htotal]
    calc
      1 - (k : ℝ) * w = ((N : ℝ) - k) / N := by dsimp [w]; field_simp
      _ ≤ 3 * h / N := by gcongr
      _ ≤ 3 * h / (L + 1) := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- **Lemma 4.9** (arXiv:2609.38044, pp.24–25 (PDF pp.26–27)). Let `B, D ∈ ℕ`.

(i) Sample `ξ ∼ Unif[0, 1)` and set `Z = ⌊(B + 1)ξ⌋`, `Z̃ = ⌊(D + 1)ξ⌋`. Then
`Z ∼ Unif{0, …, B}`, `Z̃ ∼ Unif{0, …, D}`, and
`|Z − Z̃| + |(B − Z) − (D − Z̃)| = |B − D|` (Eq. (15)).

(ii) Let `A, C ∈ ℕ` and `h, L ≥ 0` satisfy `|A − C| ≤ h`, `|B − D| ≤ h` and `B, D ≥ L`. There is a
coupling of `Z ∼ Unif{0, …, B}` and `Z̃ ∼ Unif{0, …, D}` with `Pr[A + Z ≠ C + Z̃] ≤ 3h/(L + 1)`.

**Formalization Note** `Unif[0, 1)` is Lebesgue measure on `[0, 1)`; "`Z ∼ Unif{0,…,B}`" is
stated as: for each `z ≤ B` the set `{ξ ∈ [0,1) : ⌊(B+1)ξ⌋ = z}` has measure `1/(B+1)`. Eq. (15)
holds for every `ξ ∈ [0, 1)` and is stated in `ℤ`. A coupling in (ii) is a nonnegative function
on `{0,…,B} × {0,…,D}` (`Fin (B+1) × Fin (D+1)`) whose marginals are the two uniform laws. -/
theorem solution (B D : ℕ) :
    ((∀ z : ℕ, z ≤ B →
        volume {ξ : ℝ | ξ ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊((B : ℝ) + 1) * ξ⌋₊ = z} =
          ENNReal.ofReal (1 / ((B : ℝ) + 1))) ∧
      (∀ z : ℕ, z ≤ D →
        volume {ξ : ℝ | ξ ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊((D : ℝ) + 1) * ξ⌋₊ = z} =
          ENNReal.ofReal (1 / ((D : ℝ) + 1))) ∧
      ∀ ξ ∈ Set.Ico (0 : ℝ) 1,
        |((⌊((B : ℝ) + 1) * ξ⌋₊ : ℕ) : ℤ) - ((⌊((D : ℝ) + 1) * ξ⌋₊ : ℕ) : ℤ)| +
          |((B : ℤ) - ((⌊((B : ℝ) + 1) * ξ⌋₊ : ℕ) : ℤ)) -
            ((D : ℤ) - ((⌊((D : ℝ) + 1) * ξ⌋₊ : ℕ) : ℤ))| =
          |(B : ℤ) - (D : ℤ)|) ∧
    ∀ (A C : ℕ) (h L : ℝ), 0 ≤ h → 0 ≤ L → |(A : ℝ) - (C : ℝ)| ≤ h →
      |(B : ℝ) - (D : ℝ)| ≤ h → L ≤ (B : ℝ) → L ≤ (D : ℝ) →
      ∃ q : Fin (B + 1) × Fin (D + 1) → ℝ,
        (∀ p, 0 ≤ q p) ∧
        (∀ z : Fin (B + 1), ∑ z' : Fin (D + 1), q (z, z') = 1 / ((B : ℝ) + 1)) ∧
        (∀ z' : Fin (D + 1), ∑ z : Fin (B + 1), q (z, z') = 1 / ((D : ℝ) + 1)) ∧
        ∑ p ∈ Finset.univ.filter (fun p : Fin (B + 1) × Fin (D + 1) =>
            A + (p.1 : ℕ) ≠ C + (p.2 : ℕ)), q p ≤ 3 * h / (L + 1) := by
  classical
  refine ⟨floorSplit B D, ?_⟩
  intro A C h L hh hL hAC hBD hLB hLD
  obtain ⟨g, hnonneg, hrow, hcol, hmatch, hmass⟩ :=
    alignedMass B D A C h L hh hL hAC hBD hLB
  let bad (p : Fin (B + 1) × Fin (D + 1)) := A + p.1.val ≠ C + p.2.val
  have uniform_total (n : ℕ) :
      (∑ _ : Fin (n + 1), 1 / ((n : ℝ) + 1)) = 1 := by
    simp [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ne_of_gt (show 0 < (n : ℝ) + 1 by positivity)]
  obtain ⟨q, hq, hrows, hcols, hbad⟩ := completePartialCoupling
    (fun _ : Fin (B + 1) => 1 / ((B : ℝ) + 1))
    (fun _ : Fin (D + 1) => 1 / ((D : ℝ) + 1))
    g bad (uniform_total B) (uniform_total D) hnonneg hrow hcol hmatch
  refine ⟨q, hq, hrows, hcols, ?_⟩
  simpa only [Finset.sum_filter, bad] using hbad.trans hmass
