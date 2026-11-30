-- Prove2me | solution 1 for GlobalTheory.Points.PtsOver.continuous_iff_of_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:00:55.845719+00:00
-- url     : https://prove2.me/submissions/f4c94c89-32df-4699-8cb3-bc371e9ebcca

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Theorems.hex_4b.hex_22.Thm_GlobalTheory_Points_exists_le_preimage_of_iSup_eq_top
import Theorems.hex_71.hex_b0.Thm_GlobalTheory_Points_tendsto_iff_of_generators
import Theorems.hex_be.hex_05.Thm_GlobalTheory_Points_PtsOver_tendsto_iff_of_generators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CommRingCat.HomTopology
variable {C : Type} [CommRing C] [TopologicalSpace C] {X Y : Scheme.{0}}
variable [IsTopologicalRing C]
variable [IsLocalRing C] [IsOpenUnits C]
namespace GlobalTheory.Points
namespace PtsOver
theorem _root_.solution {R : Type} [CommRing R] {p : X ⟶ Sp R} {t : Sp C ⟶ Sp R}
    {B : Type*} [TopologicalSpace B] {e : B → PtsOver p t} {ι : Sort*}
    {U : ι → X.Opens} (hU : ∀ i, IsAffineOpen (U i)) (hcov : iSup U = ⊤) {s : ∀ i, Set Γ(X, U i)}
    (hs : ∀ i, Subring.closure (Set.range (constFn p (U i)) ∪ s i) = ⊤) :
    Continuous e ↔ ∀ i, IsOpen {b | ⊤ ≤ (e b).1 ⁻¹ᵁ U i} ∧
      ∀ f ∈ s i, ContinuousOn (fun b => valR (e b).1 (U i) f) {b | ⊤ ≤ (e b).1 ⁻¹ᵁ U i} := by
  refine ⟨fun H i => ?_, fun H => ?_⟩
  · have H' := continuous_iff.1 (continuous_subtype_val.comp H) (U i)
    exact ⟨H'.1, fun f _ => H'.2 f⟩
  refine continuous_iff_continuousAt.2 fun b => ?_
  obtain ⟨i, hi⟩ := exists_le_preimage_of_iSup_eq_top (e b).1 hcov
  have h := (H i).1.mem_nhds hi
  exact (PtsOver.tendsto_iff_of_generators (hU i) hi (hs i)).2
    ⟨h, fun f hf => ((H i).2 f hf).continuousAt h⟩
end PtsOver
end GlobalTheory.Points
