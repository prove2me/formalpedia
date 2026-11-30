-- Prove2me | solution 1 for MeasureTheory.integral_posSimplex_inner_slice
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:45:24.713399+00:00
-- url     : https://prove2.me/submissions/97d82d29-c35a-4db5-87e8-01fe81921450

module
public import Definitions.hex_8b.hex_9a.Def_StdSimplexMeasure_Integral_Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_c1.hex_f4.Def_StdSimplexMeasure_PositiveSimplex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_ce.hex_65.Def_StdSimplexMeasure_Integral_Slicing
public import Theorems.hex_55.hex_c0.Thm_MeasureTheory_stdSimplexCoordMap_split_eq
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_b1.hex_6c.Thm_MeasureTheory_integral_smul_free_coords
public import Theorems.hex_ca.hex_e3.Thm_MeasureTheory_integral_stdSimplex_eq_integral_freeCoords
public import Theorems.hex_fc.hex_63.Thm_measurableSet_posSimplex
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


section
open Fintype (card)
public section
noncomputable section StdSimplexIntegral
namespace MeasureTheory
open Measure MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
open scoped Classical
private theorem sum_stdSimplexDoubleComplementEquiv (i j : ι) (hij : i ≠ j)
    (x : {q : {q : ι // q ≠ i} // q ≠ ⟨j, hij.symm⟩} → ℝ) :
    (∑ q : {q : {q : ι // q ≠ i} // q ≠ ⟨j, hij.symm⟩}, x q) =
      ∑ q : {q : {q : ι // q ≠ j} // q ≠ ⟨i, hij⟩},
        x ((stdSimplexDoubleComplementEquiv i j hij).symm q) := by
  rw [Equiv.sum_comp]
private theorem image_posSimplex_stdSimplexDoubleComplementEquiv
    (i j : ι) (hij : i ≠ j) :
    let D := {q : {q : ι // q ≠ i} // q ≠ ⟨j, hij.symm⟩}
    let C := {q : {q : ι // q ≠ j} // q ≠ ⟨i, hij⟩}
    let T := MeasurableEquiv.piCongrLeft (fun _ : C => ℝ)
      (stdSimplexDoubleComplementEquiv i j hij)
    T '' posSimplex D 1 = posSimplex C 1 := by
  dsimp only
  let e := stdSimplexDoubleComplementEquiv i j hij
  let T := MeasurableEquiv.piCongrLeft (fun _ : _ => ℝ) e
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with ⟨hx0, hxs⟩
    refine ⟨?_, ?_⟩
    · intro q
      change 0 ≤ x (e.symm q)
      exact hx0 (e.symm q)
    · change (∑ q, x (e.symm q)) ≤ 1
      rw [← sum_stdSimplexDoubleComplementEquiv i j hij]
      exact hxs
  · intro hy
    refine ⟨T.symm y, ?_, T.apply_symm_apply y⟩
    rcases hy with ⟨hy0, hys⟩
    refine ⟨?_, ?_⟩
    · intro q
      change 0 ≤ y (e q)
      exact hy0 (e q)
    · change (∑ q, y (e q)) ≤ 1
      rw [Equiv.sum_comp]
      exact hys
private theorem integral_posSimplex_stdSimplexDoubleComplementEquiv
    (i j : ι) (hij : i ≠ j)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ({q : {q : ι // q ≠ j} // q ≠ ⟨i, hij⟩} → ℝ) → E) :
    let D := {q : {q : ι // q ≠ i} // q ≠ ⟨j, hij.symm⟩}
    let C := {q : {q : ι // q ≠ j} // q ≠ ⟨i, hij⟩}
    let T := MeasurableEquiv.piCongrLeft (fun _ : C => ℝ)
      (stdSimplexDoubleComplementEquiv i j hij)
    ∫ y in posSimplex C 1, g y = ∫ x in posSimplex D 1, g (T x) := by
  dsimp only
  let T := MeasurableEquiv.piCongrLeft
    (fun _ : {q : {q : ι // q ≠ j} // q ≠ ⟨i, hij⟩} => ℝ)
    (stdSimplexDoubleComplementEquiv i j hij)
  have hT := volume_measurePreserving_piCongrLeft
    (fun _ : {q : {q : ι // q ≠ j} // q ≠ ⟨i, hij⟩} => ℝ)
    (stdSimplexDoubleComplementEquiv i j hij)
  rw [← image_posSimplex_stdSimplexDoubleComplementEquiv i j hij]
  exact hT.setIntegral_image_emb T.measurableEmbedding g _
private theorem integral_posSimplex_scale
    {α : Type*} [Fintype α] (i : α)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : 0 < c) (g : ({j : α // j ≠ i} → ℝ) → E) :
    ∫ y in posSimplex {j : α // j ≠ i} c, g y =
      (c ^ (Fintype.card α - 1)) •
        ∫ x in posSimplex {j : α // j ≠ i} 1, g (c • x) := by
  let h : ({j : α // j ≠ i} → ℝ) → E :=
    (posSimplex {j : α // j ≠ i} c).indicator g
  have hs : ∀ x : {j : α // j ≠ i} → ℝ,
      x ∈ posSimplex {j : α // j ≠ i} 1 ↔
        c • x ∈ posSimplex {j : α // j ≠ i} c := by
    intro x
    simp only [posSimplex, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨hx, hsum⟩
      refine ⟨fun q => mul_nonneg hc.le (hx q), ?_⟩
      rw [← Finset.mul_sum]
      nlinarith
    · rintro ⟨hx, hsum⟩
      refine ⟨fun q => nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hx q) hc, ?_⟩
      rw [← Finset.mul_sum] at hsum
      nlinarith
  have hi := integral_smul_free_coords i c hc h
  rw [integral_indicator (measurableSet_posSimplex _ _)] at hi
  have hil : (∫ x, h (c • x)) =
      ∫ x in posSimplex {j : α // j ≠ i} 1, g (c • x) := by
    rw [← integral_indicator (measurableSet_posSimplex _ _)]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [h, Set.indicator_apply]
    rw [if_congr (hs x).symm rfl rfl]
  rw [hil] at hi
  have hc_pow : c ^ (Fintype.card α - 1) ≠ 0 := pow_ne_zero _ hc.ne'
  symm
  rw [hi, smul_inv_smul₀ hc_pow]
end MeasureTheory
end StdSimplexIntegral
end
end

set_option autoImplicit true
@[expose] public section
open Fintype (card)
public section
noncomputable section
open MeasureTheory
open Measure MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
open scoped Classical
namespace MeasureTheory
theorem _root_.solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j : ι) (hij : i ≠ j) (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) (f : (ι → ℝ) → E) :
    let C := {q : {q : ι // q ≠ j} // q ≠ ⟨i, hij⟩}
    ∫ y in posSimplex C (1 - t),
      f (stdSimplexCoordMap j ((Homeomorph.funSplitAt ℝ ⟨i, hij⟩).symm (t, y))) =
    ((1 - t) ^ (Fintype.card ι - 2)) •
      ∫ v in Convexity.StdSimplex.coordinateSet ℝ {q : ι // q ≠ i},
        f (stdSimplexCoordMap i (fun q ↦ (1 - t) * v q)) ∂stdSimplexMeasure := by
  dsimp only
  let jj : {q : ι // q ≠ i} := ⟨j, hij.symm⟩
  have hc : 0 < 1 - t := sub_pos.mpr ht.2
  have hs := integral_posSimplex_scale
    (⟨i, hij⟩ : {q : ι // q ≠ j}) (1 - t) hc
    (fun y => f (stdSimplexCoordMap j
      ((Homeomorph.funSplitAt ℝ ⟨i, hij⟩).symm (t, y))))
  convert hs using 1
  · congr <;> funext q <;> apply Subsingleton.elim
  · have hcard : Fintype.card {q : ι // q ≠ j} - 1 = Fintype.card ι - 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    rw [hcard]
    congr 1
    symm
    have hr := integral_posSimplex_stdSimplexDoubleComplementEquiv i j hij
      (fun y => f (stdSimplexCoordMap j
        ((Homeomorph.funSplitAt ℝ ⟨i, hij⟩).symm (t, (1 - t) • y))))
    convert hr using 1
    · congr <;> funext q <;> apply Subsingleton.elim
    · let _ : Nonempty {q : ι // q ≠ i} := ⟨jj⟩
      rw [integral_stdSimplex_eq_integral_freeCoords jj]
      convert MeasureTheory.integral_congr_ae (μ := volume.restrict (stdSimplexFreeCoords jj)) ?_ using 1
      · congr <;> funext q <;> apply Subsingleton.elim
      filter_upwards [] with x
      apply congrArg f
      symm
      have hfun :
          (1 - t) • (MeasurableEquiv.piCongrLeft (fun _ => ℝ)
            (stdSimplexDoubleComplementEquiv i j hij)) x =
            fun q => (1 - t) * stdSimplexCoordMap jj x
              ((stdSimplexDoubleComplementEquiv i j hij).symm q) := by
        funext q
        rw [stdSimplexCoordMap_apply_of_ne jj _
          ((stdSimplexDoubleComplementEquiv i j hij).symm q).property]
        rfl
      rw [hfun]
      exact stdSimplexCoordMap_split_eq i j hij t (stdSimplexCoordMap jj x)
        (sum_stdSimplexCoordMap jj x)
end MeasureTheory
