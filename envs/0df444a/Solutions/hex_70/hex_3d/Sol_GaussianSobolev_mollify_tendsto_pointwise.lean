-- Prove2me | solution 1 for GaussianSobolev.mollify_tendsto_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:16:26.838897+00:00
-- url     : https://prove2.me/submissions/d69603b1-7d9f-4461-af9f-ca560e8de2d4

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_97.hex_39.Thm_GaussianSobolev_stdMollifierPi_contDiff
import Theorems.hex_45.hex_df.Thm_GaussianSobolev_stdMollifierPi_hasCompactSupport
import Theorems.hex_aa.hex_50.Thm_GaussianSobolev_stdMollifierPi_integral_eq_one
import Theorems.hex_d6.hex_d5.Thm_GaussianSobolev_stdMollifierPi_nonneg
import Theorems.hex_70.hex_80.Thm_GaussianSobolev_stdMollifierPi_tsupport_subset


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {n : ℕ} {g : E n → ℝ} (hg_cont : Continuous g) (x : E n) :
    Filter.Tendsto (fun ε => mollify ε g x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (g x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have hg_cont_x := hg_cont.continuousAt (x := x)
  rw [Metric.continuousAt_iff] at hg_cont_x
  obtain ⟨η, hη_pos, hη_cont⟩ := hg_cont_x δ hδ
  by_cases hn : n = 0
  · subst hn
    use 1
    constructor
    · exact one_pos
    · intro ε _hε_dist hε_pos
      rw [dist_eq_norm, Real.norm_eq_abs]
      simp only [mollify]
      have h_mol_one : ∀ y : E 0, stdMollifierPi 0 ε y = 1 := by
        intro y
        unfold stdMollifierPi
        rw [Finset.prod_eq_one]
        intro i _
        exact Fin.elim0 i
      conv_lhs =>
        arg 1; arg 1; arg 2; ext y
        rw [h_mol_one y, mul_one]
      have h_const : (fun y : E 0 => g (x - y)) = fun _ => g x := by
        ext y
        congr 1
        ext i; exact Fin.elim0 i
      rw [h_const, integral_const, smul_eq_mul]
      have h_vol_one : (volume : Measure (E 0)).real Set.univ = 1 := by
        haveI : Subsingleton (E 0) := by
          haveI : IsEmpty (Fin 0) := Fin.isEmpty
          haveI : Unique (Fin 0 → ℝ) := Pi.uniqueOfIsEmpty _
          exact (Equiv.subsingleton_congr (EuclideanSpace.equiv (Fin 0) ℝ).toEquiv).mpr
            Unique.instSubsingleton
        have h_univ_eq : (Set.univ : Set (E 0)) = {0} := Set.eq_singleton_iff_unique_mem.mpr
          ⟨Set.mem_univ 0, fun y _ => Subsingleton.elim y 0⟩
        let b : OrthonormalBasis (Fin 0) ℝ (E 0) := EuclideanSpace.basisFun (Fin 0) ℝ
        have h_parallel : parallelepiped (b : Fin 0 → E 0) = {0} := by
          ext z
          rw [mem_parallelepiped_iff]
          simp only [Set.mem_singleton_iff]
          constructor
          · intro ⟨_, _, h⟩
            simp only [Fintype.sum_empty] at h
            exact h
          · intro hz
            refine ⟨0, ?_, ?_⟩
            · simp only [Set.mem_Icc, le_refl, zero_le_one, and_self]
            · simp only [Fintype.sum_empty]; exact hz
        rw [Measure.real, h_univ_eq, ← h_parallel, b.volume_parallelepiped, ENNReal.toReal_one]
      rw [h_vol_one, one_mul, sub_self, abs_zero]
      exact hδ
  · obtain ⟨η', hη'_pos, hη'_cont⟩ := hg_cont_x (δ / 2) (by linarith)
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn')
    use η' / Real.sqrt n
    constructor
    · exact div_pos hη'_pos hsqrt_pos
    · intro ε hε_mem hε_dist
      rw [dist_eq_norm, Real.norm_eq_abs] at hε_dist ⊢
      have hε_pos : 0 < ε := hε_mem
      have hε_small : |ε| < η' / Real.sqrt n := by simp only [sub_zero] at hε_dist; exact hε_dist
      have hε_sqrt : ε * Real.sqrt n < η' := by
        have hε_abs : ε = |ε| := (abs_of_pos hε_pos).symm
        rw [hε_abs]
        calc |ε| * Real.sqrt n < (η' / Real.sqrt n) * Real.sqrt n := by
              apply mul_lt_mul_of_pos_right hε_small hsqrt_pos
          _ = η' := by field_simp
      simp only [mollify]
      have h_int_one := stdMollifierPi_integral_eq_one (n := n) hε_pos
      rw [show g x = ∫ y, g x * stdMollifierPi n ε y by
        rw [MeasureTheory.integral_const_mul, h_int_one, mul_one]]
      rw [← integral_sub]
      · have h_bound : |∫ y, g (x - y) * stdMollifierPi n ε y - g x * stdMollifierPi n ε y| ≤ δ / 2 := by
          calc |∫ y, g (x - y) * stdMollifierPi n ε y - g x * stdMollifierPi n ε y|
              = |∫ y, (g (x - y) - g x) * stdMollifierPi n ε y| := by
                congr 1; congr 1; ext y; ring
            _ ≤ ∫ y, |(g (x - y) - g x) * stdMollifierPi n ε y| := abs_integral_le_integral_abs
            _ = ∫ y, |g (x - y) - g x| * stdMollifierPi n ε y := by
                congr 1; ext y
                rw [abs_mul, abs_of_nonneg (stdMollifierPi_nonneg ε hε_pos y)]
            _ ≤ ∫ y, (δ / 2) * stdMollifierPi n ε y := by
                apply integral_mono_of_nonneg
                · filter_upwards with y
                  exact mul_nonneg (abs_nonneg _) (stdMollifierPi_nonneg ε hε_pos y)
                · exact Integrable.const_mul ((stdMollifierPi_contDiff hε_pos).continuous.integrable_of_hasCompactSupport
                    (stdMollifierPi_hasCompactSupport hε_pos)) _
                · filter_upwards with y
                  by_cases hy_supp : y ∈ tsupport (stdMollifierPi n ε)
                  · have hy_norm : ‖y‖ ≤ ε * Real.sqrt n := by
                      have := stdMollifierPi_tsupport_subset hε_pos hy_supp
                      rwa [Metric.mem_closedBall, dist_zero_right] at this
                    have hdist : dist (x - y) x < η' := by
                      simp only [dist_eq_norm]
                      rw [show x - y - x = -y by abel]
                      rw [norm_neg]
                      exact lt_of_le_of_lt hy_norm hε_sqrt
                    have := hη'_cont hdist
                    rw [dist_eq_norm, Real.norm_eq_abs] at this
                    apply mul_le_mul_of_nonneg_right (le_of_lt this)
                    exact stdMollifierPi_nonneg ε hε_pos y
                  · have hy_not_supp : y ∉ Function.support (stdMollifierPi n ε) :=
                      fun h => hy_supp (subset_closure h)
                    have hy_zero : stdMollifierPi n ε y = 0 := Function.notMem_support.mp hy_not_supp
                    simp only [hy_zero, mul_zero, le_refl]
            _ = (δ / 2) * ∫ y, stdMollifierPi n ε y := MeasureTheory.integral_const_mul _ _
            _ = (δ / 2) * 1 := by rw [h_int_one]
            _ = δ / 2 := mul_one _
        linarith [h_bound]
      · have hg_sub_cont : Continuous (fun y => g (x - y)) := hg_cont.comp (continuous_sub_left x)
        have hprod_cont : Continuous (fun y => g (x - y) * stdMollifierPi n ε y) :=
          hg_sub_cont.mul (stdMollifierPi_contDiff hε_pos).continuous
        have hprod_supp : HasCompactSupport (fun y => g (x - y) * stdMollifierPi n ε y) :=
          (stdMollifierPi_hasCompactSupport hε_pos).mul_left
        exact hprod_cont.integrable_of_hasCompactSupport hprod_supp
      · exact Integrable.const_mul ((stdMollifierPi_contDiff hε_pos).continuous.integrable_of_hasCompactSupport
          (stdMollifierPi_hasCompactSupport hε_pos)) (g x)
end GaussianSobolev
