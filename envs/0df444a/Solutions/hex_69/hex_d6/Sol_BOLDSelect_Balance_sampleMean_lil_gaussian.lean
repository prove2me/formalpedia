-- Prove2me | solution 1 for BOLDSelect.Balance.sampleMean_lil_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:19:00.914924+00:00
-- url     : https://prove2.me/submissions/69132d52-1fcf-4491-8766-b6ddb8e2ad82

import Mathlib
import Definitions.hex_89.hex_be.Def_AzumaWeightedSums_IteratedLog_ClassG
import Definitions.hex_a9.hex_29.Def_AzumaWeightedSums_IteratedLog_WeightedSums
import Theorems.hex_3c.hex_81.Thm_AzumaWeightedSums_IteratedLog_theorem2_limsup_le_one

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℝ) (v : ℝ≥0) (hv : 0 < v) (Y : ℕ → Ω → ℝ)
    (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y P)
    (hlaw : ∀ k, P.map (Y k) = gaussianReal m v) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      |(∑ j ∈ Finset.range k, Y j ω) / k - m|
        ≤ (1 + ε) * Real.sqrt (2 * v * Real.log (Real.log k) / k) := by
  set s : ℝ := Real.sqrt v with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hv)
  let x : ℕ → Ω → ℝ := fun n ω => (Y (n - 1) ω - m) / s
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun n => ⨆ k ∈ {k : ℕ | k < n}, MeasurableSpace.comap (Y k) inferInstance
      mono' := fun i j hij => biSup_mono (fun k hk => lt_of_lt_of_le hk hij)
      le' := fun n => iSup₂_le (fun k _ => (hY k).comap_le) }
  have hindep : ∀ k, Indep (MeasurableSpace.comap (Y k) inferInstance) (ℱ k) P := by
    intro k
    have h := indep_iSup_of_disjoint (m := fun j => MeasurableSpace.comap (Y j) inferInstance)
      (fun j => (hY j).comap_le) hind (S := {k}) (T := {j : ℕ | j < k})
      (by simp)
    rwa [iSup_singleton] at h
  -- conditional expectations of functions of `Y k` given the past
  have hce : ∀ k (f : ℝ → ℝ), Measurable f →
      P[fun ω => f (Y k ω) | ℱ k] =ᵐ[P] fun _ => P[fun ω => f (Y k ω)] := by
    intro k f hf
    exact condExp_indep_eq (hY k).comap_le (ℱ.le k)
      ((hf.comp (comap_measurable (Y k))).stronglyMeasurable) (hindep k)
  have hint : ∀ k (g : ℝ → ℝ), Measurable g →
      ∫ ω, g (Y k ω) ∂P = ∫ y, g y ∂(gaussianReal m v) := by
    intro k g hg
    rw [← hlaw k, integral_map (hY k).aemeasurable hg.aestronglyMeasurable]
  have hintg : ∀ k (g : ℝ → ℝ), Measurable g → Integrable g (gaussianReal m v) →
      Integrable (fun ω => g (Y k ω)) P := by
    intro k g hg hgi
    rw [← hlaw k] at hgi
    exact (integrable_map_measure hg.aestronglyMeasurable (hY k).aemeasurable).1 hgi
  have hid : Integrable (fun y : ℝ => y) (gaussianReal m v) :=
    (memLp_one_iff_integrable).1 (memLp_id_gaussianReal (μ := m) (v := v) 1)
  have hexp : ∀ t : ℝ, Integrable (fun y : ℝ => Real.exp (t * ((y - m) / s))) (gaussianReal m v) := by
    intro t
    have h := (integrable_exp_mul_gaussianReal (μ := m) (v := v) (t / s)).const_mul
      (Real.exp (-(t * m / s)))
    refine h.congr (ae_of_all _ (fun y => ?_))
    simp only
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hmgf : ∀ t : ℝ, ∫ y, Real.exp (t * ((y - m) / s)) ∂(gaussianReal m v) = Real.exp (t ^ 2 / 2) := by
    intro t
    have h1 : (fun y : ℝ => Real.exp (t * ((y - m) / s))) =
        fun y => Real.exp (-(t * m / s)) * Real.exp ((t / s) * y) := by
      funext y; rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [h1, integral_const_mul]
    have h2 := congrFun (mgf_id_gaussianReal (μ := m) (v := v)) (t / s)
    simp only [mgf, id] at h2
    rw [h2, ← Real.exp_add]
    congr 1
    have hv' : (v : ℝ) = s ^ 2 := by rw [hs, Real.sq_sqrt v.coe_nonneg]
    rw [hv']; field_simp; ring
  have hG : AzumaWeightedSums.IteratedLog.IsCondSubgaussianOne P ℱ x := by
    refine ⟨fun n hn => ⟨?_, ?_, ?_⟩, fun n hn t => ?_, fun n hn t => ?_⟩
    · have hle : MeasurableSpace.comap (Y (n - 1)) inferInstance ≤ ℱ n :=
        le_iSup₂ (f := fun k (_ : k ∈ {k : ℕ | k < n}) =>
          MeasurableSpace.comap (Y k) inferInstance) (n - 1) (by simp; omega)
      exact (((comap_measurable (Y (n - 1))).mono hle le_rfl).sub_const m).div_const s
        |>.stronglyMeasurable
    · exact hintg (n - 1) (fun y => (y - m) / s) (by fun_prop) ((hid.sub (integrable_const m)).div_const s)
    · have h := hce (n - 1) (fun y => (y - m) / s) (by fun_prop)
      refine h.trans (ae_of_all _ (fun ω => ?_))
      simp only [Pi.zero_apply]
      rw [hint (n - 1) (fun y => (y - m) / s) (by fun_prop), integral_div,
        integral_sub hid (integrable_const m), integral_id_gaussianReal]
      simp
    · exact hintg (n - 1) (fun y => Real.exp (t * ((y - m) / s))) (by fun_prop) (hexp t)
    · have h := hce (n - 1) (fun y => Real.exp (t * ((y - m) / s))) (by fun_prop)
      refine h.trans_le (ae_of_all _ (fun ω => le_of_eq ?_))
      simp only
      rw [hint (n - 1) (fun y => Real.exp (t * ((y - m) / s))) (by fun_prop), hmgf t]
  have hsq : ∀ n, AzumaWeightedSums.IteratedLog.sqWeightSum (fun _ => (1 : ℝ)) n = n := by
    intro n; simp [AzumaWeightedSums.IteratedLog.sqWeightSum]
  have hws : ∀ n ω, AzumaWeightedSums.IteratedLog.weightedSum (fun _ => (1 : ℝ)) x n ω =
      ((∑ j ∈ Finset.range n, Y j ω) - n * m) / s := by
    intro n ω
    simp only [AzumaWeightedSums.IteratedLog.weightedSum, one_mul, x]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel]; push_cast; ring
  have hA := AzumaWeightedSums.IteratedLog.theorem2_limsup_le_one hG (fun _ => (1 : ℝ))
    (by
      simp only [hsq, one_pow]
      exact tendsto_one_div_atTop_nhds_zero_nat)
    (by simp only [hsq]; exact tendsto_natCast_atTop_atTop) ε hε
  filter_upwards [hA] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
  rw [hws, hsq] at hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set L := Real.log (Real.log n)
  have heq : (∑ j ∈ Finset.range n, Y j ω) / n - m =
      s * (((∑ j ∈ Finset.range n, Y j ω) - n * m) / s) / n := by
    field_simp
  rw [heq, abs_div, abs_mul, abs_of_pos hs0, abs_of_pos hnpos]
  have hR : Real.sqrt (2 * v * L / n) = s * Real.sqrt (2 * n * L) / n := by
    rw [show (2 * (v : ℝ) * L / n) = ((v : ℝ) * (2 * n * L)) / (n : ℝ) ^ 2 by
      field_simp, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hnpos.le,
      Real.sqrt_mul v.coe_nonneg]
  rw [hR, div_le_iff₀ hnpos]
  have := mul_le_mul_of_nonneg_left hn hs0.le
  calc s * |((∑ j ∈ Finset.range n, Y j ω) - n * m) / s|
      ≤ s * ((1 + ε) * Real.sqrt (2 * n * L)) := this
    _ = (1 + ε) * (s * Real.sqrt (2 * n * L) / n) * n := by field_simp


