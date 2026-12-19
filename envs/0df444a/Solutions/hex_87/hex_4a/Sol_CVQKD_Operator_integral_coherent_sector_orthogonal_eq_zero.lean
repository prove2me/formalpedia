-- Prove2me | solution 1 for CVQKD.Operator.integral_coherent_sector_orthogonal_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:02.967577+00:00
-- url     : https://prove2.me/submissions/8db9fdca-b03c-4b25-a073-ebe25b498641

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_bc.hex_8b.Thm_CVQKD_Fock_normalizedCoherent_norm
import Theorems.hex_e1.hex_9e.Thm_CVQKD_Operator_ae_mem_matrixBall_truncatedMeasure
import Theorems.hex_cc.hex_f2.Thm_CVQKD_Operator_inner_sector_normalizedCoherent
import Theorems.hex_18.hex_fa.Thm_CVQKD_Operator_integral_truncated_sectorMatrixElement_eq_zero
import Theorems.hex_49.hex_b2.Thm_CVQKD_Operator_isFiniteMeasure_truncatedMeasure
import Theorems.hex_6f.hex_6d.Thm_CVQKD_Operator_tendsto_normalizedCutoff
import Theorems.hex_3c.hex_ae.Thm_CVQKD_Resolution_integrable_sectorMatrixElement
import Theorems.hex_1e.hex_02.Thm_CVQKD_Resolution_pairCutoffProjection_normalizedCoherent
import Theorems.hex_8f.hex_c4.Thm_CVQKD_Resolution_pairSectorProjection_normalizedCoherent

noncomputable section

section
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

private theorem normalizedSector_norm_le_one (n : ℕ) (hn : 0 < n) (k : ℕ)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) : ‖normalizedSector n k A‖ ≤ 1 := by
  rw [← pairSectorProjection_normalizedCoherent n hn A hA k,
    ← normalizedCoherent_norm n hn A hA]
  exact (pairSector n k).norm_starProjection_apply_le _

private theorem normalizedCutoff_norm_le_one (n : ℕ) (hn : 0 < n) (K : ℕ)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) : ‖normalizedCutoff n K A‖ ≤ 1 := by
  rw [← pairCutoffProjection_normalizedCoherent n hn A hA K,
    ← normalizedCoherent_norm n hn A hA]
  exact (pairCutoff n K).norm_starProjection_apply_le _

private theorem integral_sector_cutoff_orthogonal_eq_zero (n : ℕ) (hn : 4 ≤ n)
    (k N : ℕ) (η : ℝ) (u v : PhysicalSpace n) (hv : v ∈ (pairSector n k)ᗮ) :
    (∫ A, inner ℂ u (normalizedSector n k A) * inner ℂ (normalizedCutoff n N A) v
      ∂truncatedMeasure n η) = 0 := by
  classical
  have hf (j : ℕ) : Integrable (sectorMatrixElement n k j u v) (truncatedMeasure n η) :=
    (integrable_sectorMatrixElement hn k j u v).restrict
  simp_rw [normalizedCutoff, sum_inner, Finset.mul_sum]
  change (∫ A, ∑ j ∈ Finset.range (N + 1), sectorMatrixElement n k j u v A
    ∂truncatedMeasure n η) = 0
  rw [integral_finsetSum _ (fun j _ => hf j)]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : k = j
  · subst j
    have hz (A : ParameterMatrix) : inner ℂ (normalizedSector n k A) v = 0 :=
      (Submodule.mem_orthogonal _ _).mp hv _ (normalizedSector_mem_pairSector n k A)
    simp only [sectorMatrixElement, hz, mul_zero, integral_zero]
  · exact integral_truncated_sectorMatrixElement_eq_zero n k j η hj u v
end CVQKD.Operator
end

open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n : ℕ) (hn : 4 ≤ n)
    (k : ℕ) (η : ℝ) (hη : η < 1) (u v : PhysicalSpace n)
    (hu : u ∈ pairSector n k) (hv : v ∈ (pairSector n k)ᗮ) :
    (∫ A, inner ℂ u (normalizedCoherent n A) * inner ℂ (normalizedCoherent n A) v
      ∂truncatedMeasure n η) = 0 := by
  have hn0 : 0 < n := by omega
  let μ := truncatedMeasure n η
  let F : ℕ → ParameterMatrix → ℂ := fun N A =>
    inner ℂ u (normalizedSector n k A) * inner ℂ (normalizedCutoff n N A) v
  have : IsFiniteMeasure μ := isFiniteMeasure_truncatedMeasure n hη
  have hm (N : ℕ) : AEStronglyMeasurable (F N) μ := by
    have hc : Continuous (fun A : ParameterMatrix => normalizedCutoff n N A) := by
      unfold normalizedCutoff
      fun_prop
    exact ((continuous_const.inner (continuous_normalizedSector n k)).mul
      (hc.inner continuous_const)).aestronglyMeasurable
  have hb (N : ℕ) : ∀ᵐ A ∂μ, ‖F N A‖ ≤ ‖u‖ * ‖v‖ := by
    filter_upwards [ae_mem_matrixBall_truncatedMeasure n hη] with A hA
    dsimp only [F]
    calc
      _ ≤ (‖u‖ * ‖normalizedSector n k A‖) * (‖normalizedCutoff n N A‖ * ‖v‖) := by
        rw [norm_mul]
        exact mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (‖u‖ * 1) * (1 * ‖v‖) := by
        gcongr
        · exact normalizedSector_norm_le_one n hn0 k A hA
        · exact normalizedCutoff_norm_le_one n hn0 N A hA
      _ = ‖u‖ * ‖v‖ := by ring
  have hl : ∀ᵐ A ∂μ, Tendsto (fun N => F N A) atTop
      (𝓝 (inner ℂ u (normalizedSector n k A) * inner ℂ (normalizedCoherent n A) v)) := by
    filter_upwards [ae_mem_matrixBall_truncatedMeasure n hη] with A hA
    exact tendsto_const_nhds.mul ((tendsto_normalizedCutoff n hn0 A hA).inner tendsto_const_nhds)
  have ht := tendsto_integral_of_dominated_convergence (fun _ => ‖u‖ * ‖v‖)
    hm (integrable_const _) hb hl
  have hz (N : ℕ) : (∫ A, F N A ∂μ) = 0 :=
    integral_sector_cutoff_orthogonal_eq_zero n hn k N η u v hv
  have hi : (∫ A, inner ℂ u (normalizedSector n k A) * inner ℂ (normalizedCoherent n A) v
      ∂μ) = 0 := by
    simp_rw [hz] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  rw [← hi]
  apply integral_congr_ae
  filter_upwards [ae_mem_matrixBall_truncatedMeasure n hη] with A hA
  rw [inner_sector_normalizedCoherent n hn0 k u hu A hA]
