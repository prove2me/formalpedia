-- Prove2me | solution 1 for EthierKurtz.SMI.canon_cov
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:48:18.661534+00:00
-- url     : https://prove2.me/submissions/63e8bc7b-0b71-4281-b1fc-09773da78baf

import Mathlib
import Definitions.hex_8e.hex_92.Def_EthierKurtz_SMI_Canon
import Theorems.hex_4b.hex_14.Thm_EthierKurtz_SMI_mixing_cov_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI.CanonCovAux

lemma meas_shift (k : ℕ) : Measurable (fun (x : ℤ → ℝ) (i : ℤ) => x (i + k)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma map_shiftN (μ : Measure (ℤ → ℝ))
    (hshift : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ) (k : ℕ) :
    Measure.map (fun (x : ℤ → ℝ) (i : ℤ) => x (i + k)) μ = μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (fun (x : ℤ → ℝ) (i : ℤ) => x (i + ((k + 1 : ℕ) : ℤ))) =
        (fun (x : ℤ → ℝ) (i : ℤ) => x (i + k)) ∘ (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) := by
      ext x i; simp only [Function.comp_apply]; congr 1; push_cast; ring
    have hB : Measurable (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    rw [h1, ← Measure.map_map (meas_shift k) hB, hshift, ih]

lemma integral_mul_shift (μ : Measure (ℤ → ℝ))
    (hshift : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ) (k : ℕ)
    (a b a' b' : ℤ) (ha : a' = a + k) (hb : b' = b + k) :
    ∫ x, x a' * x b' ∂μ = ∫ x, x a * x b ∂μ := by
  have hg : Measurable (fun x : ℤ → ℝ => x a * x b) :=
    (measurable_pi_apply a).mul (measurable_pi_apply b)
  conv_rhs => rw [← map_shiftN μ hshift k]
  rw [integral_map (meas_shift k).aemeasurable hg.aestronglyMeasurable]
  subst ha hb
  rfl

lemma eLpNorm_shift (μ : Measure (ℤ → ℝ))
    (hshift : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ) (k : ℕ) (p : ℝ≥0∞) :
    eLpNorm (fun x : ℤ → ℝ => x (k : ℤ)) p μ = eLpNorm (fun x : ℤ → ℝ => x 0) p μ := by
  conv_rhs => rw [← map_shiftN μ hshift k]
  rw [eLpNorm_map_measure (measurable_pi_apply 0).aestronglyMeasurable (meas_shift k).aemeasurable]
  congr 1
  ext x
  simp

lemma double_sum (e : ℕ → ℕ → ℝ) (m0 : ℝ) (c : ℕ → ℝ) (hsym : ∀ i j, e i j = e j i)
    (hdiag : ∀ i, e i i = m0) (hoff : ∀ i j, i < j → e i j = c (j - 1 - i)) (N : ℕ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, e i j =
      N * m0 + 2 * ∑ l ∈ Finset.range N, ((N : ℝ) - 1 - l) * c l := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), e i j =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, e i j +
          ∑ i ∈ Finset.range N, e i N + ∑ i ∈ Finset.range N, e i N + e N N := by
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
      have : ∑ j ∈ Finset.range N, e N j = ∑ i ∈ Finset.range N, e i N :=
        Finset.sum_congr rfl fun j _ => hsym N j
      rw [this]; ring
    have h2 : ∑ i ∈ Finset.range N, e i N = ∑ l ∈ Finset.range N, c l := by
      rw [← Finset.sum_range_reflect c N]
      exact Finset.sum_congr rfl fun i hi => by
        rw [hoff i N (Finset.mem_range.1 hi)]
    have h3 : ∑ l ∈ Finset.range N, (((N + 1 : ℕ) : ℝ) - 1 - l) * c l =
        ∑ l ∈ Finset.range N, ((N : ℝ) - 1 - l) * c l + ∑ l ∈ Finset.range N, c l := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by push_cast; ring
    rw [h1, h2, ih, Finset.sum_range_succ, h3, hdiag]
    push_cast
    ring

end EthierKurtz.SMI.CanonCovAux

open EthierKurtz EthierKurtz.SMI EthierKurtz.SMI.CanonCovAux in
theorem solution (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ] (δ : ℝ)
    (h : CanonHyp μ δ) :
    Summable (fun l : ℕ => ∫ x, x 0 * x ((l : ℤ) + 1) ∂μ) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, (∑ k ∈ Finset.range N, x ((k : ℤ) + 1)) ^ 2 ∂μ)
      atTop (𝓝 (canonVar μ)) := by
  obtain ⟨hshift, hcent, hδ, hm, hsum⟩ := h
  set c : ℕ → ℝ := fun l => ∫ x, x 0 * x ((l : ℤ) + 1) ∂μ with hc_def
  set m0 : ℝ := ∫ x, (x 0) ^ 2 ∂μ with hm0_def
  have hm2 : ∀ k : ℤ, MemLp (fun x : ℤ → ℝ => x k) 2 μ := fun k =>
    (hm k).mono_exponent (by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
      exact ENNReal.ofReal_le_ofReal (by linarith))
  have hint : ∀ i j : ℤ, Integrable (fun x : ℤ → ℝ => x i * x j) μ := fun i j =>
    (hm2 i).integrable_mul (hm2 j)
  -- Part 1: summability
  have hc_sum : Summable c := by
    set φ : ℕ → ℝ≥0∞ := fun m =>
      stationaryLpMixing μ (fun k (x : ℤ → ℝ) => x k) ((2 + δ) / (1 + δ)) m with hφ_def
    have hs : Summable fun m => (φ m).toReal ^ (δ / (1 + δ)) :=
      (ENNReal.summable_toReal hsum.ne).congr fun m => (ENNReal.toReal_rpow _ _).symm
    have hs1 : Summable fun m => (φ (m + 1)).toReal ^ (δ / (1 + δ)) :=
      (summable_nat_add_iff 1).2 hs
    set K : ℝ := 4 * (1 + 1 / δ) *
      (eLpNorm (fun x : ℤ → ℝ => x 0) (ENNReal.ofReal (2 + δ)) μ).toReal *
      (eLpNorm (fun x : ℤ → ℝ => x 0) (ENNReal.ofReal (2 + δ)) μ).toReal with hK
    refine Summable.of_norm_bounded (hs1.mul_left K) fun l => ?_
    have hZ : Measurable[⨆ k : {k : ℤ // k ≤ 0},
        MeasurableSpace.comap ((fun k (x : ℤ → ℝ) => x k) k.val) inferInstance]
        (fun x : ℤ → ℝ => x 0) := by
      rw [measurable_iff_comap_le]
      exact le_iSup_of_le (⟨0, le_rfl⟩ : {k : ℤ // k ≤ 0}) le_rfl
    have hb := mixing_cov_bound μ (fun k (x : ℤ → ℝ) => x k) (fun k => measurable_pi_apply k)
      δ hδ (l + 1) (hm _) (fun x => x 0) hZ (hm 0)
    simp only [hcent 0, zero_mul, sub_zero] at hb
    rw [eLpNorm_shift μ hshift (l + 1)] at hb
    have hcast : (((l + 1 : ℕ) : ℤ)) = (l : ℤ) + 1 := by push_cast; ring
    rw [hcast] at hb
    rw [Real.norm_eq_abs]
    exact hb
  refine ⟨hc_sum, ?_⟩
  -- Part 2
  set e : ℕ → ℕ → ℝ := fun i j => ∫ x, x ((i : ℤ) + 1) * x ((j : ℤ) + 1) ∂μ with he_def
  have hsq : ∀ N : ℕ, ∫ x, (∑ k ∈ Finset.range N, x ((k : ℤ) + 1)) ^ 2 ∂μ =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, e i j := by
    intro N
    simp_rw [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint _ _]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hint _ _
  have hdiag : ∀ i, e i i = m0 := by
    intro i
    simp only [he_def, hm0_def, sq]
    exact integral_mul_shift μ hshift (i + 1) 0 0 _ _ (by push_cast; ring) (by push_cast; ring)
  have hsym : ∀ i j, e i j = e j i := by
    intro i j
    simp only [he_def, mul_comm]
  have hoff : ∀ i j, i < j → e i j = c (j - 1 - i) := by
    intro i j hij
    simp only [he_def, hc_def]
    exact integral_mul_shift μ hshift (i + 1) 0 _ _ _ (by push_cast; ring) (by omega)
  have hds := double_sum e m0 c hsym hdiag hoff
  -- weights
  set f : ℕ → ℕ → ℝ := fun N l =>
    (if l < N then ((N : ℝ) - 1 - l) / N else 0) * c l with hf_def
  have hEq : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ)⁻¹ * ∫ x, (∑ k ∈ Finset.range N, x ((k : ℤ) + 1)) ^ 2 ∂μ =
        m0 + 2 * ∑' l, f N l := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [hsq, hds, tsum_eq_sum (s := Finset.range N)]
    · rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      simp only [hf_def, if_pos (Finset.mem_range.1 hl)]
      field_simp
    · intro l hl
      have hl' : ¬ l < N := by simp at hl; omega
      simp only [hf_def, if_neg hl', zero_mul]
  have hlim : Tendsto (fun N => ∑' l, f N l) atTop (𝓝 (∑' l, c l)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun l => ‖c l‖) hc_sum.norm ?_ ?_
    · intro l
      have h1 : Tendsto (fun N : ℕ => (1 - ((l : ℝ) + 1) * (N : ℝ)⁻¹) * c l) atTop
          (𝓝 ((1 - ((l : ℝ) + 1) * 0) * c l)) :=
        ((tendsto_const_nhds.sub
          (tendsto_const_nhds.mul tendsto_inv_atTop_nhds_zero_nat)).mul tendsto_const_nhds)
      simp only [mul_zero, sub_zero, one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop l] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le l) hN)
      simp only [hf_def, if_pos hN]
      field_simp
      ring
    · refine Eventually.of_forall fun N l => ?_
      simp only [hf_def, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      split_ifs with hl
      · have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le l) hl)
        have hl' : (l : ℝ) + 1 ≤ N := by exact_mod_cast hl
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · rw [le_div_iff₀ hNpos]; linarith
        · rw [div_le_iff₀ hNpos]; linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
      · simp
  have hfinal : Tendsto (fun N => m0 + 2 * ∑' l, f N l) atTop (𝓝 (canonVar μ)) := by
    have := (hlim.const_mul 2).const_add m0
    simpa [canonVar, hm0_def, hc_def] using this
  refine hfinal.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (hEq N hN).symm
