-- Prove2me | solution 1 for FoundationsML.MultiClass.one_vs_all_convex_isc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:03:50.63124+00:00
-- url     : https://prove2.me/submissions/30efcbaf-1561-4414-9217-814e1ac20cf4

import Mathlib
import Theorems.hex_1d.hex_23.Thm_FoundationsML_MultiClass_one_vs_all_two_class_reduction

open Finset Filter Topology FoundationsML.MultiClass

namespace ZT10Aux

lemma deriv_mono {φ : ℝ → ℝ} (hcv : ConvexOn ℝ Set.univ φ) {a b : ℝ} (hab : a ≤ b)
    (ha : DifferentiableAt ℝ φ a) (hb : DifferentiableAt ℝ φ b) : deriv φ a ≤ deriv φ b := by
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  exact (hcv.deriv_le_slope (Set.mem_univ a) (Set.mem_univ b) h ha).trans
    (hcv.slope_le_deriv (Set.mem_univ a) (Set.mem_univ b) h hb)

lemma tangent {φ : ℝ → ℝ} (hcv : ConvexOn ℝ Set.univ φ) {a : ℝ} (ha : DifferentiableAt ℝ φ a)
    (b : ℝ) : φ a + deriv φ a * (b - a) ≤ φ b := by
  rcases lt_trichotomy a b with h | rfl | h
  · have := hcv.deriv_le_slope (Set.mem_univ a) (Set.mem_univ b) h ha
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · simp
  · have := hcv.slope_le_deriv (Set.mem_univ b) (Set.mem_univ a) h ha
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith

lemma hasDerivAt_V {φ : ℝ → ℝ} (hd : Differentiable ℝ φ) (q t : ℝ) :
    HasDerivAt (fun s => q * φ s + (1 - q) * φ (-s))
      (q * deriv φ t - (1 - q) * deriv φ (-t)) t := by
  have h1 : HasDerivAt φ (deriv φ t) t := (hd t).hasDerivAt
  have h2 : HasDerivAt (fun s => φ (-s)) (deriv φ (-t) * -1) t := by
    have hin : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    exact (hd (-t)).hasDerivAt.comp t hin
  have := (h1.const_mul q).add (h2.const_mul (1 - q))
  exact this.congr_deriv (by ring)

/-- Strict midpoint concavity of `V_φ`. -/
lemma strict_mid {φ : ℝ → ℝ} (hcv : ConvexOn ℝ Set.univ φ) (hd : Differentiable ℝ φ)
    {B : ℝ} (hB : ∀ s, B ≤ φ s) (hd0 : deriv φ 0 < 0)
    (V : ℝ → ℝ) (hV : ∀ q, V q = ⨅ s : ℝ, (q * φ s + (1 - q) * φ (-s)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    V a + V b < 2 * V ((a + b) / 2) := by
  set m := (a + b) / 2 with hm
  have hm0 : 0 < m := by linarith
  have hm1 : m < 1 := by linarith
  have hbdd : ∀ q, 0 ≤ q → q ≤ 1 →
      BddBelow (Set.range fun s : ℝ => q * φ s + (1 - q) * φ (-s)) := by
    intro q h0 h1
    refine ⟨B, ?_⟩
    rintro _ ⟨s, rfl⟩
    have := hB s; have := hB (-s)
    nlinarith
  have hVle : ∀ q s, 0 ≤ q → q ≤ 1 → V q ≤ q * φ s + (1 - q) * φ (-s) := by
    intro q s h0 h1
    rw [hV]; exact ciInf_le (hbdd q h0 h1) s
  set g : ℝ → ℝ := fun s => m * φ s + (1 - m) * φ (-s) with hg
  have hgc : Continuous g :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_V hd m t).continuousAt
  set d := -deriv φ 0 with hdd
  have hd' : 0 < d := by linarith
  have hlow1 : ∀ t, m * B + (1 - m) * (φ 0 + d * t) ≤ g t := by
    intro t
    have h1 := tangent hcv (hd 0) (-t)
    have := hB t
    simp only [hg]
    nlinarith
  have hlow2 : ∀ t, m * (φ 0 - d * t) + (1 - m) * B ≤ g t := by
    intro t
    have h1 := tangent hcv (hd 0) t
    have := hB (-t)
    simp only [hg]
    nlinarith
  have htend : Tendsto g (Filter.cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop]
    refine tendsto_sup.2 ⟨?_, ?_⟩
    · refine tendsto_atTop_mono hlow2 ?_
      have : Tendsto (fun t : ℝ => (m * d) * -t) atBot atTop :=
        tendsto_neg_atBot_atTop.const_mul_atTop (mul_pos hm0 hd')
      have h2 := tendsto_atTop_add_const_left atBot (m * φ 0 + (1 - m) * B) this
      refine h2.congr fun t => by ring
    · refine tendsto_atTop_mono hlow1 ?_
      have : Tendsto (fun t : ℝ => ((1 - m) * d) * t) atTop atTop :=
        tendsto_id.const_mul_atTop (mul_pos (by linarith) hd')
      have h2 := tendsto_atTop_add_const_left atTop (m * B + (1 - m) * φ 0) this
      refine h2.congr fun t => by ring
  obtain ⟨t, ht⟩ := hgc.exists_forall_le htend
  have hVm : V m = g t := by
    apply le_antisymm (hVle m t hm0.le hm1.le)
    rw [hV]; exact le_ciInf ht
  by_contra hcon
  push Not at hcon
  have hsplit : 2 * g t = (a * φ t + (1 - a) * φ (-t)) + (b * φ t + (1 - b) * φ (-t)) := by
    simp only [hg, hm]; ring
  have hVa := hVle a t ha (by linarith)
  have hVb := hVle b t (by linarith) hb
  -- t minimizes both one-dimensional risks
  have hmin : ∀ q, 0 ≤ q → q ≤ 1 → V q = q * φ t + (1 - q) * φ (-t) →
      q * deriv φ t - (1 - q) * deriv φ (-t) = 0 := by
    intro q h0 h1 heq
    have hloc : IsLocalMin (fun s => q * φ s + (1 - q) * φ (-s)) t := by
      refine Filter.Eventually.of_forall fun s => ?_
      show q * φ t + (1 - q) * φ (-t) ≤ q * φ s + (1 - q) * φ (-s)
      rw [← heq]; exact hVle q s h0 h1
    exact hloc.hasDerivAt_eq_zero (hasDerivAt_V hd q t)
  have ea : V a = a * φ t + (1 - a) * φ (-t) := by linarith
  have eb : V b = b * φ t + (1 - b) * φ (-t) := by linarith
  have h1 := hmin a ha (by linarith) ea
  have h2 := hmin b (by linarith) hb eb
  have hsum : deriv φ t + deriv φ (-t) = 0 := by
    have : (b - a) * (deriv φ t + deriv φ (-t)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have hz : deriv φ t = 0 := by nlinarith
  have hz' : deriv φ (-t) = 0 := by linarith
  rcases le_or_gt 0 t with h0 | h0
  · have := deriv_mono hcv (by linarith : -t ≤ 0) (hd _) (hd 0)
    linarith
  · have := deriv_mono hcv h0.le (hd _) (hd 0)
    linarith

end ZT10Aux

open ZT10Aux

theorem solution {K : ℕ} (φ : ℝ → ℝ) (hconv : ConvexOn ℝ Set.univ φ)
    (hdiff : Differentiable ℝ φ) (hbdd : BddBelow (Set.range φ)) (hd0 : deriv φ 0 < 0)
    (q : Fin K → ℝ) (hq0 : ∀ c, 0 ≤ q c) (hq1 : ∑ c, q c = 1)
    (i j : Fin K) (hij : q i < q j) :
    ∃ δ > 0, ∀ f : Fin K → ℝ, (∀ k, f k ≤ f i) → ∃ g : Fin K → ℝ,
      ∑ c, (q c * φ (g c) + (1 - q c) * φ (-g c)) + δ ≤
        ∑ c, (q c * φ (f c) + (1 - q c) * φ (-f c)) := by
  obtain ⟨B, hB⟩ := hbdd
  have hB' : ∀ s, B ≤ φ s := fun s => hB ⟨s, rfl⟩
  set V : ℝ → ℝ := fun r => ⨅ s : ℝ, (r * φ s + (1 - r) * φ (-s)) with hVdef
  have hV : ∀ r, V r = ⨅ s : ℝ, (r * φ s + (1 - r) * φ (-s)) := fun r => rfl
  have hq1' : ∀ c, q c ≤ 1 := by
    intro c; rw [← hq1]; exact Finset.single_le_sum (fun k _ => hq0 k) (mem_univ c)
  have hbddV : ∀ r, 0 ≤ r → r ≤ 1 →
      BddBelow (Set.range fun s : ℝ => r * φ s + (1 - r) * φ (-s)) := by
    intro r h0 h1
    refine ⟨B, ?_⟩
    rintro _ ⟨s, rfl⟩
    have := hB' s; have := hB' (-s)
    nlinarith
  have hVle : ∀ r s, 0 ≤ r → r ≤ 1 → V r ≤ r * φ s + (1 - r) * φ (-s) := by
    intro r s h0 h1
    rw [hV]; exact ciInf_le (hbddV r h0 h1) s
  have hstrict := strict_mid hconv hdiff hB' hd0 V hV (hq0 i) hij (hq1' j)
  set δ := 2 * V ((q i + q j) / 2) - V (q i) - V (q j) with hδ
  have hδ0 : 0 < δ := by linarith
  refine ⟨δ / 2, by linarith, fun f hf => ?_⟩
  have hijne : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
  -- near-minimizers for coordinates i and j
  have hnear : ∀ r, 0 ≤ r → r ≤ 1 → ∃ s, r * φ s + (1 - r) * φ (-s) < V r + δ / 4 := by
    intro r h0 h1
    have : V r < V r + δ / 4 := by linarith
    rw [hV] at this ⊢
    exact exists_lt_of_ciInf_lt this
  obtain ⟨si, hsi⟩ := hnear (q i) (hq0 i) (hq1' i)
  obtain ⟨sj, hsj⟩ := hnear (q j) (hq0 j) (hq1' j)
  obtain ⟨t, -, -, ht⟩ := one_vs_all_two_class_reduction φ hconv hdiff hd0
    (q i) (q j) (f i) (f j) (hq0 i) hij (hq1' j) (hf j)
  have hVm := hVle ((q i + q j) / 2) t (by linarith [hq0 i, hq0 j])
    (by linarith [hq1' i, hq1' j])
  set g : Fin K → ℝ := fun c => if c = i then si else if c = j then sj else f c with hg
  set w : Fin K → ℝ → ℝ := fun c s => q c * φ s + (1 - q c) * φ (-s) with hw
  have hsumf : ∑ c, w c (f c) = w i (f i) + w j (f j) +
      ∑ c ∈ (univ.erase i).erase j, w c (f c) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i),
      ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨hijne.symm, mem_univ j⟩)]
    ring
  have hsumg : ∑ c, w c (g c) = w i si + w j sj +
      ∑ c ∈ (univ.erase i).erase j, w c (f c) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i),
      ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨hijne.symm, mem_univ j⟩)]
    have hgi : g i = si := by simp [hg]
    have hgj : g j = sj := by simp [hg, hijne.symm]
    rw [hgi, hgj]
    have : ∑ c ∈ (univ.erase i).erase j, w c (g c) = ∑ c ∈ (univ.erase i).erase j, w c (f c) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcj : c ≠ j := (mem_erase.1 hc).1
      have hci : c ≠ i := (mem_erase.1 (mem_erase.1 hc).2).1
      simp [hg, hci, hcj]
    rw [this]; ring
  refine ⟨g, ?_⟩
  show ∑ c, w c (g c) + δ / 2 ≤ ∑ c, w c (f c)
  rw [hsumf, hsumg]
  have : w i si + w j sj + δ / 2 ≤ w i (f i) + w j (f j) := by
    simp only [hw]
    linarith
  linarith
