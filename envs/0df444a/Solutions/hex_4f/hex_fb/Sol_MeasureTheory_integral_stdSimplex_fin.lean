-- Prove2me | solution 1 for MeasureTheory.integral_stdSimplex_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:39:25.10969+00:00
-- url     : https://prove2.me/submissions/01b7157e-7266-4e8d-91ad-cdf2814c0072

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_ca.hex_e3.Thm_MeasureTheory_integral_stdSimplex_eq_integral_freeCoords
public import Theorems.hex_86.hex_79.Thm_measurableSet_posSimplexFin
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
public section
noncomputable section
open MeasureTheory
namespace MeasureTheory
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin (n + 1) → ℝ) → E) :
    ∫ u in Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)), g u ∂stdSimplexMeasure =
      ∫ v in posSimplexFin n 1, g (finSimplexPoint v) := by
  classical
  -- Match the complement's instance used internally by the simplex chart.
  let : Fintype {k : Fin (n + 1) // k ≠ Fin.last n} :=
    @Subtype.fintype _ _ (fun k => @instDecidableNot _ (Classical.propDecidable _)) _
  let e := finSuccAboveEquiv (Fin.last n)
  let T := MeasurableEquiv.piCongrLeft (fun _ : {k : Fin (n + 1) // k ≠ Fin.last n} => ℝ) e
  have hT := volume_measurePreserving_piCongrLeft
    (fun _ : {k : Fin (n + 1) // k ≠ Fin.last n} => ℝ) e
  have happ (v : Fin n → ℝ) (k : {k : Fin (n + 1) // k ≠ Fin.last n}) :
      T v k = v (e.symm k) := by
    simpa only [Equiv.apply_symm_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e v (e.symm k))
  have hsum (v : Fin n → ℝ) : ∑ k, T v k = ∑ k, v k := by
    simp_rw [happ]
    exact Equiv.sum_comp e.symm v
  have hset : T ⁻¹' stdSimplexFreeCoords (Fin.last n) = posSimplexFin n 1 := by
    ext v
    simp only [Set.mem_preimage, stdSimplexFreeCoords, Set.mem_ofPred_eq]
    simp_rw [hsum, happ]
    constructor
    · intro h
      exact ⟨fun k => by simpa using h.1 (e k), h.2⟩
    · intro h
      exact ⟨fun k => h.1 (e.symm k), h.2⟩
  have hpoint (v : Fin n → ℝ) : stdSimplexCoordMap (Fin.last n) (T v) = finSimplexPoint v := by
    ext k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · rw [stdSimplexCoordMap_apply_self, hsum]
      simp [finSimplexPoint]
    · rw [stdSimplexCoordMap_apply_of_ne _ _ (Fin.castSucc_ne_last l)]
      rw [happ]
      simp [e, finSimplexPoint, finSuccAboveEquiv_symm_apply_last]
  rw [integral_stdSimplex_eq_integral_freeCoords (Fin.last n)]
  have H := hT.setIntegral_preimage_emb T.measurableEmbedding
    (fun v => g (stdSimplexCoordMap (Fin.last n) v)) (stdSimplexFreeCoords (Fin.last n))
  rw [hset] at H
  refine H.symm.trans ?_
  apply setIntegral_congr_fun (measurableSet_posSimplexFin _ _)
  intro v _
  exact congrArg g (hpoint v)
end MeasureTheory
