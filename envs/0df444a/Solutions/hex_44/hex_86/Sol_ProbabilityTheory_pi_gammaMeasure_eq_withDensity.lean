-- Prove2me | solution 1 for ProbabilityTheory.pi_gammaMeasure_eq_withDensity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:33:34.926375+00:00
-- url     : https://prove2.me/submissions/6b557f79-53ae-4d35-bf82-70b442484203

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Definitions.hex_00.hex_15.Def_Dirichlet_Gamma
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
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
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


section
@[expose] public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal Classical
namespace ProbabilityTheory
private theorem lintegral_fin_prod {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, SigmaFinite (μ i)] (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _) (fun x => ∏ i, f i (x i))]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    have hg : Measurable (fun x : Fin n → ℝ => ∏ i, f i.succ (x i)) := by fun_prop
    rw [lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable,
      ih _ (fun i => hf i.succ)]
private theorem lintegral_pi_prod {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, SigmaFinite (μ i)] (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft _ e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) (fun x => ∏ i, f i (x i))]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_prod _ (fun i => hf (e i))
variable {ι : Type*} [Fintype ι]
section RandomVariables
variable [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ι → Ω → ℝ} {b : ι → ℝ} {r : ℝ}
end RandomVariables
end ProbabilityTheory
end
end
end

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal Classical
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
namespace ProbabilityTheory
theorem _root_.solution {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain)
    {r : ℝ} (hr : 0 < r) :
    Measure.pi (fun i => gammaMeasure (b i) r) =
      volume.withDensity (fun x : ι → ℝ => ∏ i, gammaPDF (b i) r (x i)) := by
  let : ∀ i, IsProbabilityMeasure (gammaMeasure (b i) r) :=
    fun i => isProbabilityMeasure_gammaMeasure (hb i) hr
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x, ∏ i, gammaPDF (b i) r (x i)
    ∂(Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict (Set.pi univ s)) = _
  have hf (i : ι) : Measurable (gammaPDF (b i) r) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal (b i) r)
  rw [Measure.restrict_pi_pi, lintegral_pi_prod _ hf]
  congr 1
  funext i
  exact (withDensity_apply _ (hs i)).symm
end ProbabilityTheory
