-- Prove2me | solution 1 for Besicovitch.exists_continuum_surgery_open_holes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:50.399095+00:00
-- url     : https://prove2.me/submissions/1224adcf-16b5-4fb3-8724-77baed411e1d

module
public import Definitions.hex_c0.hex_ee.Def_Besicovitch_Geometry_CompactConvexHull
public import Definitions.hex_2c.hex_c5.Def_Besicovitch_Rectifiability_Continuum
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Analysis.Convex.Hull
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent
public import Definitions.hex_e0.hex_a0.Def_Besicovitch_Rectifiability_HoleMerging
public import Mathlib.Topology.MetricSpace.Closeds
public import Definitions.hex_c3.hex_1c.Def_Besicovitch_Rectifiability_ContinuumSurgery
public import Theorems.hex_29.hex_38.Thm_Besicovitch_exists_continuum_surgery_countable
public import Theorems.hex_ba.hex_da.Thm_Besicovitch_exists_pairwiseDisjoint_convex_hole_cover_countable

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
namespace Besicovitch
theorem _root_.solution [CompleteSpace E] {iota : Type*}
    [Countable iota]
    {C : Set E} (hCcompact : IsCompact C) (hCconnected : IsConnected C)
    {x y : E} (hxC : x ∈ C) (hyC : y ∈ C)
    (hxy : edist x y = Metric.ediam C) (U : iota → Set E)
    (hUopen : ∀ i, IsOpen (U i))
    (hsum : (∑' i, Metric.ediam (U i)) < Metric.ediam C) :
    ∃ D : Set E,
      IsCompact D ∧ IsConnected D ∧ x ∈ D ∧ y ∈ D ∧
        Metric.ediam D = Metric.ediam C ∧ D ⊆ closure (convexHull ℝ C) ∧
        μH[1] (D \ (C \ ⋃ i, U i)) < Metric.ediam C ∧
        μH[1] (D ∩ ⋃ i, U i) < Metric.ediam C ∧
        μH[1] D ≤ μH[1] (C \ ⋃ i, U i) + Metric.ediam C := by
  obtain ⟨W, hWcountable, hWdisjoint, hWproperties, hcover, hWsum⟩ :=
    exists_pairwiseDisjoint_convex_hole_cover_countable U hUopen
      (ne_top_of_lt (hsum.trans_le le_top))
  letI : Countable W := hWcountable.to_subtype
  have hWpairwise : Pairwise fun V Z : W ↦
      Disjoint (V : Set E) (Z : Set E) := by
    intro V Z hVZ
    simpa only [Function.onFun, id_eq] using
      hWdisjoint V.property Z.property (fun h ↦ hVZ (Subtype.ext h))
  obtain ⟨error, herror, hbudget⟩ :=
    ENNReal.lt_iff_exists_add_pos_lt.mp hsum
  obtain ⟨D, hDcompact, hDconnected, hxD, hyD, hDediam, hDhull,
      hDoutside, hDinside, -⟩ :=
    exists_continuum_surgery_countable hCcompact hCconnected hxC hyC hxy
      (fun V : W ↦ (V : Set E)) (fun V ↦ (hWproperties V).1)
      (fun V ↦ (hWproperties V).2.1) (fun V ↦ (hWproperties V).2.2)
      hWpairwise (hWsum.trans_lt hsum) (NNReal.coe_pos.mpr herror)
  have hinsideStrict :
      μH[1] (D ∩ ⋃ V : W, (V : Set E)) < Metric.ediam C := by
    calc
      μH[1] (D ∩ ⋃ V : W, (V : Set E)) ≤
          (∑' V : W, Metric.ediam (V : Set E)) +
            ENNReal.ofReal (error : ℝ) :=
        hDinside
      _ ≤ (∑' i, Metric.ediam (U i)) + (error : ℝ≥0∞) := by
        simpa only [ENNReal.ofReal_coe_nnreal, add_comm] using
          add_le_add_right hWsum (error : ℝ≥0∞)
      _ < Metric.ediam C := hbudget
  have hchargedSubset :
      D \ (C \ ⋃ i, U i) ⊆ D ∩ ⋃ V : W, (V : Set E) := by
    rintro z ⟨hzD, hzcore⟩
    refine ⟨hzD, ?_⟩
    by_contra hzW
    have hzoutside := hDoutside ⟨hzD, hzW⟩
    apply hzcore
    exact ⟨hzoutside.1, fun hzU ↦ hzW (hcover hzU)⟩
  have hcharged : μH[1] (D \ (C \ ⋃ i, U i)) < Metric.ediam C :=
    (measure_mono hchargedSubset).trans_lt hinsideStrict
  have hinsideOriginal : μH[1] (D ∩ ⋃ i, U i) < Metric.ediam C := by
    apply (measure_mono ?_).trans_lt hcharged
    rintro z ⟨hzD, hzU⟩
    exact ⟨hzD, fun hzcore ↦ hzcore.2 hzU⟩
  have hdecomp : D ⊆ (C \ ⋃ i, U i) ∪ (D \ (C \ ⋃ i, U i)) := by
    intro z hzD
    by_cases hzcore : z ∈ C \ ⋃ i, U i
    · exact Or.inl hzcore
    · exact Or.inr ⟨hzD, hzcore⟩
  have htotal : μH[1] D ≤ μH[1] (C \ ⋃ i, U i) + Metric.ediam C := by
    calc
      μH[1] D ≤ μH[1] ((C \ ⋃ i, U i) ∪ (D \ (C \ ⋃ i, U i))) :=
        measure_mono hdecomp
      _ ≤ μH[1] (C \ ⋃ i, U i) + μH[1] (D \ (C \ ⋃ i, U i)) :=
        measure_union_le _ _
      _ ≤ μH[1] (C \ ⋃ i, U i) + Metric.ediam C := by
        gcongr
  exact ⟨D, hDcompact, hDconnected, hxD, hyD, hDediam, hDhull,
    hcharged, hinsideOriginal, htotal⟩
end Besicovitch
