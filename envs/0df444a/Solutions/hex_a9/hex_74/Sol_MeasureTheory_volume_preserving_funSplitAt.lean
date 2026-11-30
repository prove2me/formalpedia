-- Prove2me | solution 1 for MeasureTheory.volume_preserving_funSplitAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:54:18.26891+00:00
-- url     : https://prove2.me/submissions/8c9e3526-6ddd-4b00-bdba-7f4e1fe9fb7d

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
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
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
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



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
theorem _root_.solution (i : ι) :
    MeasurePreserving (Homeomorph.funSplitAt ℝ i) volume (volume.prod volume) := by
  let eidx : Unit ⊕ {j : ι // j ≠ i} ≃ ι :=
    { toFun := fun q => Sum.elim (fun _ => i) Subtype.val q
      invFun := fun j => if h : j = i then Sum.inl () else Sum.inr ⟨j, h⟩
      left_inv := by
        rintro (_ | j)
        · simp
        · simp [j.property]
      right_inv := by
        intro j
        dsimp
        split_ifs with h
        · exact h.symm
        · rfl }
  let ec := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) eidx
  let es := MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ {j : ι // j ≠ i} => ℝ)
  let eu := MeasurableEquiv.prodCongr
    (MeasurableEquiv.funUnique Unit ℝ)
    (MeasurableEquiv.refl ({j : ι // j ≠ i} → ℝ))
  have hc := (volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) eidx).symm
  have hs := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Unit ⊕ {j : ι // j ≠ i} => ℝ)
  have hu : MeasurePreserving eu volume (volume.prod volume) := by
    rw [Measure.volume_eq_prod]
    exact (volume_preserving_funUnique Unit ℝ).prod (MeasurePreserving.id volume)
  have h := hu.comp (hs.comp hc)
  convert h using 1
  funext x
  apply Prod.ext
  · change x i = x (eidx (Sum.inl ()))
    rfl
  · funext j
    change x j = x (eidx (Sum.inr j))
    rfl
end MeasureTheory
