-- Prove2me | solution 1 for Besicovitch.exists_pairwiseDisjoint_convex_hole_cover_countable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:04.735388+00:00
-- url     : https://prove2.me/submissions/8c1a82fd-2736-4170-bd15-b78ffea93c44

module
public import Definitions.hex_c0.hex_ee.Def_Besicovitch_Geometry_CompactConvexHull
public import Definitions.hex_2c.hex_c5.Def_Besicovitch_Rectifiability_Continuum
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Analysis.Convex.Hull
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent
public import Definitions.hex_e0.hex_a0.Def_Besicovitch_Rectifiability_HoleMerging
public import Mathlib.Topology.MetricSpace.Closeds
public import Definitions.hex_c3.hex_1c.Def_Besicovitch_Rectifiability_ContinuumSurgery
public import Theorems.hex_38.hex_56.Thm_Besicovitch_exists_pairwiseDisjoint_convex_hole_cover


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [MeasurableSpace E] [BorelSpace E]
namespace Besicovitch
theorem _root_.solution
    {iota : Type*} [Countable iota] (U : iota → Set E)
    (hUopen : ∀ i, IsOpen (U i))
    (hsum : (∑' i, Metric.ediam (U i)) ≠ ∞) :
    ∃ W : Set (Set E),
      W.Countable ∧ W.PairwiseDisjoint id ∧
        (∀ V : W, IsOpen (V : Set E) ∧
          Convex ℝ (V : Set E) ∧
          IsBounded (V : Set E)) ∧
        (⋃ i, U i) ⊆ ⋃ V : W, (V : Set E) ∧
        (∑' V : W, Metric.ediam (V : Set E)) ≤
          ∑' i, Metric.ediam (U i) := by
  letI : Encodable iota := Encodable.ofCountable iota
  let e : iota → ℕ := Encodable.encode
  let V : ℕ → Set E := Function.extend e U ⊥
  have he : Function.Injective e := Encodable.encode_injective
  have hVencode (i : iota) : V (e i) = U i := he.extend_apply U ⊥ i
  have hVoutside {n : ℕ} (hn : ¬ ∃ i, e i = n) : V n = ∅ := by
    dsimp only [V]
    rw [Function.extend_apply' U ⊥ n hn]
    rfl
  have hVopen : ∀ n, IsOpen (V n) := by
    intro n
    by_cases hn : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := hn
      rw [hVencode]
      exact hUopen i
    · rw [hVoutside hn]
      exact isOpen_empty
  have hUnion : (⋃ n, V n) = ⋃ i, U i := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hzn⟩ := mem_iUnion.mp hz
      by_cases hn : ∃ i, e i = n
      · obtain ⟨i, rfl⟩ := hn
        exact mem_iUnion.2 ⟨i, by simpa only [hVencode] using hzn⟩
      · rw [hVoutside hn] at hzn
        exact hzn.elim
    · intro hz
      obtain ⟨i, hzi⟩ := mem_iUnion.mp hz
      exact mem_iUnion.2 ⟨e i, by simpa only [hVencode] using hzi⟩
  have hsupport :
      Function.support (fun n ↦ Metric.ediam (V n)) ⊆ Set.range e := by
    intro n hn
    by_contra hnrange
    apply hn
    change Metric.ediam (V n) = 0
    rw [hVoutside, Metric.ediam_empty]
    simpa only [Set.mem_range] using hnrange
  have hsumV : (∑' n, Metric.ediam (V n)) = ∑' i, Metric.ediam (U i) := by
    symm
    simpa only [hVencode] using he.tsum_eq hsupport
  simpa only [hUnion, hsumV] using
    exists_pairwiseDisjoint_convex_hole_cover V hVopen (by simpa only [hsumV] using hsum)
end Besicovitch
