-- Prove2me | solution 1 for ProbabilityTheory.betaMarginal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:11:32.463476+00:00
-- url     : https://prove2.me/submissions/f3049d9d-4d0b-47e6-9c3e-6cdc63b3b9e1

module
public import Definitions.hex_b4.hex_ba.Def_Dirichlet_Real_Aggregation
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Moments.Variance
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_23.hex_d8.Def_StdSimplexMeasure_MomentDetermination
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_6b.hex_53.Def_Dirichlet_Real_Marginals
public import Theorems.hex_40.hex_01.Thm_ProbabilityTheory_mem_mvRealBetaDomain_fin_two
public import Theorems.hex_28.hex_86.Thm_ProbabilityTheory_mvRealBeta_fin_two
public import Theorems.hex_02.hex_5b.Thm_ProbabilityTheory_mem_stdSimplexInterior_fin_two
public import Theorems.hex_02.hex_61.Thm_ProbabilityTheory_dirichletPdfReal_fin_two
public import Theorems.hex_1a.hex_fd.Thm_ProbabilityTheory_dirichletPdf_fin_two
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_b9.hex_1a.Thm_MeasureTheory_Measure_stdSimplexMeasure_restrict_stdSimplexAffineSet
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_9b.hex_b9.Thm_ProbabilityTheory_measurePreserving_stdSimplexAggregate_dirichletMeasure
public import Theorems.hex_e9.hex_d9.Thm_isClosed_stdSimplexAffineSet
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


attribute [local simp] ProbabilityTheory.mem_mvRealBetaDomain_fin_two
attribute [local simp] ProbabilityTheory.mvRealBeta_fin_two
attribute [local simp] ProbabilityTheory.mem_stdSimplexInterior_fin_two
attribute [local simp] ProbabilityTheory.dirichletPdfReal_fin_two
attribute [local simp] ProbabilityTheory.dirichletPdf_fin_two
section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
@[expose] public section
noncomputable section DirichletDistribution
namespace ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical
private theorem map_stdSimplexMeasure_fin_two :
    Measure.map (fun u : Fin 2 → ℝ => u 0)
      (stdSimplexMeasure (ι := Fin 2)) = volume := by
  let _ : DecidableEq (Fin 2) := Classical.decEq _
  rw [stdSimplexMeasure_eq_at (1 : Fin 2)]
  unfold stdSimplexMeasureAt
  rw [Measure.map_map]
  · let A := {j : Fin 2 // j ≠ 1}
    let e : A ≃ Fin 1 :=
      Fintype.equivOfCardEq (by simp [A, Fintype.card_subtype_compl])
    let T := MeasurableEquiv.piCongrLeft (fun _ : A => ℝ) e.symm
    have hT : Measure.map T volume = volume :=
      (volume_measurePreserving_piCongrLeft (fun _ : A => ℝ) e.symm).map_eq
    let U := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hU : Measure.map U volume = volume :=
      (volume_preserving_funUnique (Fin 1) ℝ).map_eq
    rw [← hU]
    calc
      Measure.map ((fun u : Fin 2 → ℝ => u 0) ∘ stdSimplexCoordMap 1)
          (volume : Measure (A → ℝ)) =
          Measure.map ((fun u : Fin 2 → ℝ => u 0) ∘ stdSimplexCoordMap 1)
            (Measure.map T volume) := by rw [hT]
      _ = Measure.map
          (((fun u : Fin 2 → ℝ => u 0) ∘ stdSimplexCoordMap 1) ∘ T) volume :=
        Measure.map_map
          ((measurable_pi_apply 0).comp (measurable_stdSimplexCoordMap 1)) T.measurable
      _ = Measure.map U volume := by
        congr 1
        funext x
        simp only [Function.comp_apply]
        rw [stdSimplexCoordMap_apply_of_ne (R := ℝ) (1 : Fin 2) (0 : Fin 2) (by omega)]
        have he : (⟨0, by omega⟩ : A) = e.symm (e ⟨0, by omega⟩) := by simp
        rw [he, MeasurableEquiv.piCongrLeft_apply_apply]
        change x (e ⟨0, by omega⟩) = x default
        exact congrArg x (Subsingleton.elim _ _)
  · exact measurable_pi_apply 0
  · exact measurable_stdSimplexCoordMap (1 : Fin 2)
private theorem map_dirichletMeasure_fin_two_direct (a b : ℝ) :
    Measure.map (fun u : Fin 2 → ℝ => u 0)
      (dirichletMeasure (![a, b])) = betaMeasure a b := by
  let _ : DecidableEq (Fin 2) := Classical.decEq _
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply 0) hs]
  rw [dirichletMeasure, withDensity_apply _ ((measurable_pi_apply 0) hs)]
  rw [betaMeasure, withDensity_apply _ hs]
  rw [← map_stdSimplexMeasure_fin_two]
  rw [← lintegral_indicator hs]
  have hpdf : Measurable (betaPDF a b) :=
    ENNReal.measurable_ofReal.comp (measurable_betaPDFReal a b)
  rw [lintegral_map (hpdf.indicator hs) (measurable_pi_apply 0)]
  rw [← lintegral_indicator ((measurable_pi_apply 0) hs)]
  apply lintegral_congr_ae
  have hmem : ∀ᵐ u ∂(stdSimplexMeasure (ι := Fin 2)),
      u ∈ stdSimplexAffineSet (R := ℝ) := by
    rw [stdSimplexMeasure_restrict_stdSimplexAffineSet]
    exact self_mem_ae_restrict isClosed_stdSimplexAffineSet.measurableSet
  filter_upwards [hmem] with u hu
  by_cases hus : u ∈ (fun u : Fin 2 → ℝ => u 0) ⁻¹' s
  · simp only [Set.mem_preimage] at hus
    simp [hus]
    have hu1 : u 1 = 1 - u 0 := by
      have hsum : ∑ i, u i = 1 := mem_fintypeAffineCoords_iff_sum.mp hu
      simpa [Fin.sum_univ_two] using congrArg (fun x => x - u 0) hsum
    have huv : u = ![u 0, 1 - u 0] := by
      funext j
      fin_cases j <;> simp [hu1]
    rw [huv]
    exact dirichletPdf_fin_two a b _
  · simp only [Set.mem_preimage] at hus
    simp [hus]
end ProbabilityTheory
end DirichletDistribution
end
end

set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical
namespace ProbabilityTheory
theorem _root_.solution [Nontrivial ι] {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (i : ι) :
    Measure.map (fun u ↦ u i) (dirichletMeasure b) =
      betaMeasure (b i) (∑ j ∈ Finset.univ.erase i, b j) := by
  classical
  let q : ι → Fin 2 := fun j => if j = i then 0 else 1
  have hq : Function.Surjective q := by
    intro k
    fin_cases k
    · exact ⟨i, by simp [q]⟩
    · obtain ⟨j, hji⟩ := exists_ne i
      exact ⟨j, by simp [q, hji]⟩
  have hcoord (u : ι → ℝ) : stdSimplexAggregate q u 0 = u i := by
    change (FunOnFinite.linearMap ℝ ℝ q) u 0 = u i
    rw [FunOnFinite.linearMap_apply_apply]
    have hfilter : Finset.univ.filter (fun x => q x = (0 : Fin 2)) = {i} := by
      ext j
      simp [q]
    rw [hfilter]
    simp
  have hparam : stdSimplexAggregate q b =
      (![b i, ∑ j ∈ Finset.univ.erase i, b j] : Fin 2 → ℝ) := by
    funext k
    fin_cases k
    · exact hcoord b
    · change (FunOnFinite.linearMap ℝ ℝ q) b 1 = _
      rw [FunOnFinite.linearMap_apply_apply]
      have hfilter : Finset.univ.filter (fun x => q x = (1 : Fin 2)) =
          Finset.univ.erase i := by
        ext j
        simp [q]
      rw [hfilter]
      simp
  have hp := measurePreserving_stdSimplexAggregate_dirichletMeasure hq hb
  calc
    Measure.map (fun u : ι → ℝ => u i) (dirichletMeasure b) =
        Measure.map (fun v : Fin 2 → ℝ => v 0)
          (Measure.map (stdSimplexAggregate q) (dirichletMeasure b)) := by
            rw [Measure.map_map]
            · congr 1
              funext u
              exact (hcoord u).symm
            · exact measurable_pi_apply 0
            · fun_prop
    _ = Measure.map (fun v : Fin 2 → ℝ => v 0)
          (dirichletMeasure (stdSimplexAggregate q b)) := by rw [hp.map_eq]
    _ = Measure.map (fun v : Fin 2 → ℝ => v 0)
          (dirichletMeasure (![b i, ∑ j ∈ Finset.univ.erase i, b j])) := by rw [hparam]
    _ = betaMeasure (b i) (∑ j ∈ Finset.univ.erase i, b j) :=
      map_dirichletMeasure_fin_two_direct _ _
end ProbabilityTheory
