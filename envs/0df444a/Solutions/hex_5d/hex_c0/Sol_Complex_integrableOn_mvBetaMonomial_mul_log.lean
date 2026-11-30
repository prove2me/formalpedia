-- Prove2me | solution 1 for Complex.integrableOn_mvBetaMonomial_mul_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:48:44.175249+00:00
-- url     : https://prove2.me/submissions/c3e0cbba-4fcb-41e5-8465-18011d980c18

module
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Definitions.hex_c4.hex_50.Def_Dirichlet_Beta_Complex
public import Definitions.hex_62.hex_34.Def_Dirichlet_Integral_Complex
public import Theorems.hex_8c.hex_f8.Thm_Complex_integrableOn_mvBetaMonomial
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_a2.hex_fb.Thm_MeasureTheory_Measure_ae_zero_lt_of_mem_stdSimplex
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex Fintype Filter MeasureTheory MeasureTheory.Measure
open scoped Topology Classical
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]
namespace Complex
theorem _root_.solution
    (b : ι → ℂ) (hb : b ∈ mvBetaConvergent) (i : ι) :
    IntegrableOn
      (fun u : ι → ℝ ↦
        (∏ j, (u j : ℂ) ^ (b j - 1)) * Complex.log (u i : ℂ))
      (Convexity.StdSimplex.coordinateSet ℝ ι) stdSimplexMeasure := by
  let _ : Nonempty ι := ⟨i⟩
  let δ : ℝ := (b i).re / 2
  have hδ : 0 < δ := half_pos (hb i)
  let b' : ι → ℂ := fun j ↦ b j - if j = i then δ else 0
  have hb' : b' ∈ mvBetaConvergent := by
    intro j
    by_cases hji : j = i
    · subst j
      simp [b', δ]
      linarith [hb i]
    · simpa [b', hji] using hb j
  have hdom := (integrableOn_mvBetaMonomial b' hb').norm.const_mul (1 / δ)
  apply Integrable.mono hdom
  · have hmono := (integrableOn_mvBetaMonomial b hb).aestronglyMeasurable
    have hlog : AEStronglyMeasurable
        (fun u : ι → ℝ ↦ Complex.log (u i : ℂ))
        (stdSimplexMeasure.restrict (Convexity.StdSimplex.coordinateSet ℝ ι)) := by
      exact (Complex.measurable_log.comp
        (Complex.measurable_ofReal.comp (measurable_pi_apply i))).aestronglyMeasurable
    exact hmono.mul hlog
  · have hpos := ae_zero_lt_of_mem_stdSimplex (ι := ι)
    filter_upwards [self_mem_ae_restrict (s := Convexity.StdSimplex.coordinateSet ℝ ι)
        (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet, hpos] with u hu hupos
    have hui : 0 < u i := hupos i
    have hui1 : u i ≤ 1 := (hu.2.symm ▸ Finset.single_le_sum (fun j _ ↦ hu.1 j) (Finset.mem_univ i))
    simp only [norm_mul, norm_prod]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,
      Fintype.prod_eq_mul_prod_subtype_ne _ i]
    have hnorm (j : ι) :
        ‖(u j : ℂ) ^ (b j - 1)‖ = u j ^ ((b j).re - 1) := by
      rw [norm_cpow_eq_rpow_re_of_pos (hupos j)]
      simp
    have hnorm' (j : ι) :
        ‖(u j : ℂ) ^ (b' j - 1)‖ = u j ^ ((b' j).re - 1) := by
      rw [norm_cpow_eq_rpow_re_of_pos (hupos j)]
      simp
    rw [hnorm i, hnorm' i]
    simp_rw [hnorm, hnorm']
    have hrest :
        (∏ j : {j : ι // j ≠ i}, u j ^ ((b j).re - 1)) =
          ∏ j : {j : ι // j ≠ i}, u j ^ ((b' j).re - 1) := by
      apply Finset.prod_congr rfl
      intro j _
      simp [b', j.property]
    rw [hrest]
    rw [← Complex.ofReal_log hui.le]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    have hlog := Real.abs_log_mul_self_rpow_lt (u i) δ hui hui1 hδ
    have hpow : u i ^ ((b i).re - 1) =
        u i ^ (((b i).re - δ - 1) + δ) := by
      congr 1
      ring
    rw [hpow, Real.rpow_add hui]
    have hbi' : (b' i).re - 1 = (b i).re - δ - 1 := by simp [b']
    rw [hbi']
    rw [abs_of_pos (one_div_pos.mpr hδ)]
    simp_rw [abs_of_pos (Real.rpow_pos_of_pos (hupos _) _)]
    have hnonneg : 0 ≤ u i ^ ((b i).re - δ - 1) *
        ∏ j : {j : ι // j ≠ i}, u j ^ ((b' j).re - 1) :=
      mul_nonneg (Real.rpow_nonneg (hu.1 i) _)
        (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hu.1 j) _)
    calc
      (u i ^ ((b i).re - δ - 1) * u i ^ δ) *
          (∏ j : {j : ι // j ≠ i}, u j ^ ((b' j).re - 1)) * |Real.log (u i)| =
          (u i ^ δ * |Real.log (u i)|) *
            (u i ^ ((b i).re - δ - 1) *
              ∏ j : {j : ι // j ≠ i}, u j ^ ((b' j).re - 1)) := by ring
      _ ≤ (1 / δ) *
            (u i ^ ((b i).re - δ - 1) *
              ∏ j : {j : ι // j ≠ i}, u j ^ ((b' j).re - 1)) := by
        gcongr
        simpa [abs_mul, mul_comm,
          abs_of_pos (Real.rpow_pos_of_pos hui _)] using hlog.le
end Complex
