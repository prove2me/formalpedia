-- Prove2me | solution 1 for EthierKurtz.SMI.canonical_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:31:35.267462+00:00
-- url     : https://prove2.me/submissions/cb9ce472-5d77-4c75-835f-a09821c841ee

import Definitions.hex_78.hex_30.Def_EthierKurtz_ConvergesToContinuousGaussian
import Definitions.hex_03.hex_f0.Def_EthierKurtz_stationaryLpMixing
import Definitions.hex_02.hex_67.Def_EthierKurtz_stationaryPartialSums
import Definitions.hex_8e.hex_92.Def_EthierKurtz_SMI_Canon
import Theorems.hex_70.hex_4c.Thm_EthierKurtz_SMI_canon_cov
import Theorems.hex_00.hex_9e.Thm_EthierKurtz_SMI_canon_fidi
import Theorems.hex_29.hex_5b.Thm_EthierKurtz_SMI_canon_modulus
import Theorems.hex_37.hex_23.Thm_EthierKurtz_SMI_canon_tail
import Theorems.hex_e3.hex_96.Thm_EthierKurtz_SMI_canon_growth
import Theorems.hex_d1.hex_ec.Thm_EthierKurtz_SMI_fclt_of_fidi_modulus_tail

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI.CanonAux

/-- `t ↦ g ⌊c t⌋₊` is right-continuous. -/
lemma floor_rightCts {E : Type*} [TopologicalSpace E] (g : ℕ → E) (c : ℝ) (hc : 0 ≤ c)
    (t : ℝ≥0) : ContinuousWithinAt (fun s : ℝ≥0 => g ⌊c * (s : ℝ)⌋₊) (Set.Ici t) t := by
  have hev : ∀ᶠ s : ℝ≥0 in 𝓝[Set.Ici t] t, g ⌊c * (s : ℝ)⌋₊ = g ⌊c * (t : ℝ)⌋₊ := by
    rcases eq_or_lt_of_le hc with hc0 | hcpos
    · filter_upwards with s; simp [← hc0]
    set m := ⌊c * (t : ℝ)⌋₊
    have hlt : c * (t : ℝ) < m + 1 := Nat.lt_floor_add_one _
    have hpos : 0 < ((m : ℝ) + 1) / c - t := by
      rw [sub_pos, lt_div_iff₀ hcpos]; linarith [mul_comm c (t : ℝ)]
    have hmem : {s : ℝ≥0 | (s : ℝ) < ((m : ℝ) + 1) / c} ∈ 𝓝 t := by
      have : IsOpen {s : ℝ≥0 | (s : ℝ) < ((m : ℝ) + 1) / c} :=
        isOpen_lt NNReal.continuous_coe continuous_const
      exact this.mem_nhds (by simp only [Set.mem_ofPred_eq]; linarith)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with s hs1 hs2
    congr 1
    simp only [Set.mem_Ici] at hs1 hs2
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.floor_lt' (Nat.succ_ne_zero _)]
      push_cast
      rw [lt_div_iff₀ hcpos] at hs2; linarith [mul_comm c (s : ℝ)]
    · apply Nat.floor_le_floor
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs1) hc
  exact (continuousWithinAt_const.congr_of_eventuallyEq hev rfl)

/-- `t ↦ g ⌊c t⌋₊` has left limits. -/
lemma floor_leftLim {E : Type*} [TopologicalSpace E] (g : ℕ → E) (c : ℝ) (hc : 0 ≤ c)
    (t : ℝ≥0) (ht : 0 < t) : ∃ a, Tendsto (fun s : ℝ≥0 => g ⌊c * (s : ℝ)⌋₊) (𝓝[<] t) (𝓝 a) := by
  rcases eq_or_lt_of_le hc with hc0 | hcpos
  · exact ⟨g 0, tendsto_const_nhds.congr' (by filter_upwards with s; simp [← hc0])⟩
  have hct : 0 < c * (t : ℝ) := mul_pos hcpos (by exact_mod_cast ht)
  set m := ⌈c * (t : ℝ)⌉₊ - 1
  have hm1 : (m : ℝ) < c * t := by
    have h1 : 1 ≤ ⌈c * (t : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : ((⌈c * (t : ℝ)⌉₊ - 1 : ℕ) : ℝ) = (⌈c * (t : ℝ)⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub h1]; simp
    rw [this]; linarith [Nat.ceil_lt_add_one hct.le]
  have hm2 : c * (t : ℝ) ≤ m + 1 := by
    have h1 : 1 ≤ ⌈c * (t : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : ((⌈c * (t : ℝ)⌉₊ - 1 : ℕ) : ℝ) = (⌈c * (t : ℝ)⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub h1]; simp
    rw [this]; linarith [Nat.le_ceil (c * (t : ℝ))]
  refine ⟨g m, tendsto_const_nhds.congr' ?_⟩
  have hmem : {s : ℝ≥0 | (m : ℝ) / c < (s : ℝ)} ∈ 𝓝 t := by
    have : IsOpen {s : ℝ≥0 | (m : ℝ) / c < (s : ℝ)} :=
      isOpen_lt continuous_const NNReal.continuous_coe
    refine this.mem_nhds ?_
    simp only [Set.mem_ofPred_eq]; rw [div_lt_iff₀ hcpos]; linarith [mul_comm c (t : ℝ)]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with s hs1 hs2
  simp only [Set.mem_Iio] at hs1 hs2
  congr 1
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [div_lt_iff₀ hcpos] at hs2; linarith [mul_comm c (s : ℝ)]
  · have : c * (s : ℝ) < c * t := mul_lt_mul_of_pos_left (by exact_mod_cast hs1) hcpos
    linarith

end EthierKurtz.SMI.CanonAux

open EthierKurtz EthierKurtz.SMI EthierKurtz.SMI.CanonAux in
theorem solution (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ]
    (hshift : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ)
    (hcentered : ∀ k, ∫ x, x k ∂μ = 0) (δ : ℝ) (hδ : 0 < δ)
    (hmoment : ∀ k, MemLp (fun x : ℤ → ℝ => x k) (ENNReal.ofReal (2 + δ)) μ)
    (hmixing : (∑' m : ℕ, (stationaryLpMixing μ (fun k (x : ℤ → ℝ) => x k)
      ((2 + δ) / (1 + δ)) m) ^ (δ / (1 + δ))) < ∞) :
    ∃ c : ℝ,
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
        ∫ x, x 1 * x ((k : ℤ) + 2) ∂μ) atTop (𝓝 c) ∧
      0 ≤ (∫ x, (x 1) ^ 2 ∂μ) + 2 * c ∧
      ConvergesToContinuousGaussian (fun _ : ℕ => μ)
        (stationaryPartialSums (fun k (x : ℤ → ℝ) => x k))
        (fun t _ _ => (t : ℝ) * ((∫ x, (x 1) ^ 2 ∂μ) + 2 * c)) := by
  have h : CanonHyp μ δ := ⟨hshift, hcentered, hδ, hmoment, hmixing⟩
  obtain ⟨hsum, hvar⟩ := canon_cov μ δ h
  have hshm : Measurable (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply _
  have hinv : ∀ g : (ℤ → ℝ) → ℝ, Measurable g →
      ∫ x, g x ∂μ = ∫ x, g (fun k => x (k + 1)) ∂μ := by
    intro g hg
    conv_lhs => rw [← hshift]
    rw [integral_map hshm.aemeasurable hg.aestronglyMeasurable]
  have hc1 : ∀ k : ℕ, ∫ x, x 1 * x ((k : ℤ) + 2) ∂μ = ∫ x, x 0 * x ((k : ℤ) + 1) ∂μ := by
    intro k
    rw [hinv (fun x => x 0 * x ((k : ℤ) + 1)) ((measurable_pi_apply _).mul (measurable_pi_apply _))]
    congr 1
  have hsq : ∫ x, (x 1) ^ 2 ∂μ = ∫ x, (x 0) ^ 2 ∂μ := by
    rw [hinv (fun x => (x 0) ^ 2) ((measurable_pi_apply _).pow_const 2)]
    simp
  set c := ∑' l : ℕ, ∫ x, x 0 * x ((l : ℤ) + 1) ∂μ with hcdef
  have hvareq : (∫ x, (x 1) ^ 2 ∂μ) + 2 * c = canonVar μ := by
    rw [hsq]; rfl
  refine ⟨c, ?_, ?_, ?_⟩
  · simp_rw [hc1]; exact hsum.hasSum.tendsto_sum_nat
  · rw [hvareq]
    refine ge_of_tendsto' hvar fun N => ?_
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (integral_nonneg fun x => sq_nonneg _)
  · rw [hvareq]
    have hv : 0 ≤ canonVar μ := by
      refine ge_of_tendsto' hvar fun N => ?_
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (integral_nonneg fun x => sq_nonneg _)
    have key := fclt_of_fidi_modulus_tail μ (fun n t x => canonX n t x)
      (fun n t => by
        unfold canonX
        exact measurable_const.mul (Finset.measurable_sum _ fun k _ => measurable_pi_apply _))
      (fun n x => by
        refine ⟨fun t => ?_, fun t ht => ?_⟩
        · exact floor_rightCts (fun N => (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
            ∑ k ∈ Finset.range N, x ((k : ℤ) + 1)) _ (Nat.cast_nonneg _) t
        · exact floor_leftLim (fun N => (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
            ∑ k ∈ Finset.range N, x ((k : ℤ) + 1)) _ (Nat.cast_nonneg _) t ht)
      (fun n x => by simp [canonX])
      (fun n => canon_growth μ δ h n) (canonVar μ) hv
      (fun q t => canon_fidi μ δ h q t)
      (fun T ε hε η hη => canon_modulus μ δ h T ε hε η hη)
      (fun ε hε η hη => canon_tail μ δ h ε hε η hη)
    exact key
