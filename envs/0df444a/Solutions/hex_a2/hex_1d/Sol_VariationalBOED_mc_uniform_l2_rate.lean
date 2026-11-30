-- Prove2me | solution 1 for VariationalBOED.mc_uniform_l2_rate
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:18:02.971528+00:00
-- url     : https://prove2.me/submissions/c19dc7a5-15a9-4ca2-a021-7b46c54ed876

import Mathlib
import Definitions.hex_f2.hex_54.Def_VariationalBOED_Basic

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

namespace VariationalBOED

theorem _root_.solution {Ω S E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [MeasurableSpace S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (Phi : Set E) (hPhi : Convex ℝ Phi)
    (X : ℕ → Ω → S) (hXm : ∀ n, Measurable (X n)) (hXind : iIndepFun X P)
    (hXid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (f : S → Phi → ℝ) (hf : Measurable (Function.uncurry f))
    (hbd : (⨆ φ : Phi, eLpNorm (fun ω => f (X 0 ω) φ) 2 P) < ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ N : ℕ in atTop,
      (⨆ φ : Phi, eLpNorm (fun ω => mcEstimate f X N φ ω - mcMean P f X φ) 2 P) ≤
        C * ENNReal.ofReal (1 / Real.sqrt N) := by
  classical
  let B := ⨆ φ : Phi, eLpNorm (fun ω => f (X 0 ω) φ) 2 P
  refine ⟨B, hbd, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  apply iSup_le
  intro φ
  let Z (n : ℕ) (ω : Ω) := f (X n ω) φ
  have hm : Measurable (fun s => f s φ) := hf.comp (measurable_id.prodMk measurable_const)
  have hd (i) : IdentDistrib (Z i) (Z 0) P P := (hXid i).comp hm
  have hB : eLpNorm (Z 0) 2 P ≤ B := le_iSup (fun φ : Phi => eLpNorm (fun ω => f (X 0 ω) φ) 2 P) φ
  have h0 : MemLp (Z 0) 2 P := ⟨(hm.comp (hXm 0)).aestronglyMeasurable, hB.trans_lt hbd⟩
  have hz (i) := (hd i).symm.memLp_snd h0
  let A := mcEstimate f X N φ
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have ha : MemLp A 2 P := (memLp_finsetSum (Finset.range N) (fun i _ => hz i)).const_mul _
  have he : (∫ ω, A ω ∂P) = mcMean P f X φ := by
    change (∫ ω, (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, Z i ω ∂P) = ∫ ω, Z 0 ω ∂P
    rw [integral_const_mul, integral_finsetSum]
    · simp_rw [fun i => (hd i).integral_eq]
      simp [hn, nsmul_eq_mul]
    · exact fun i _ => (hz i).integrable (by norm_num)
  have hv : variance A P = variance (Z 0) P / N := by
    change variance (fun ω => (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, Z i ω) P = _
    simp_rw [← Finset.sum_apply]
    rw [variance_const_mul, IndepFun.variance_sum (fun i _ => hz i)]
    · simp_rw [fun i => (hd i).variance_eq]
      simp [nsmul_eq_mul]
      field_simp
    · intro i _ j _ hij
      exact (hXind.indepFun hij).comp hm hm
  have norm2 (g : Ω → ℝ) (hg : MemLp g 2 P) :
      eLpNorm g 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, (g ω)^2 ∂P)) := by
    rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
    simp [Real.norm_eq_abs, sq_abs, one_div]
  change eLpNorm (fun ω => A ω - mcMean P f X φ) 2 P ≤ _
  rw [← he, norm2 (fun ω => A ω - ∫ t, A t ∂P) (ha.sub (memLp_const _)), ← variance_eq_integral ha.1.aemeasurable, hv,
    Real.sqrt_div (variance_nonneg _ _), div_eq_mul_one_div, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply mul_le_mul_left
  refine le_trans ?_ hB
  rw [norm2 _ h0]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (variance_le_expectation_sq h0.1))

end VariationalBOED
