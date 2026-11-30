-- Prove2me | solution 1 for GlobalTheory.ZH.DualLattice.mem_span_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:01:41.708248+00:00
-- url     : https://prove2.me/submissions/ed0044a4-8673-4d41-a98f-eb0145cc0da8

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.DualLattice
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type} [Fintype J]
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open Classical
open Matrix
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type}
  [Fintype J]
namespace GlobalTheory.ZH.DualLattice
namespace _root_.GlobalTheory.ZH.DualLattice
theorem _root_.solution (B : Matrix J J Ω) (v : J → Ω) :
    v ∈ Submodule.span S (Set.range B) ↔ ∃ c : J → Ω, (∀ i, c i ∈ S) ∧ c ᵥ* B = v := by
  change v ∈ Submodule.span S (Set.range fun i => B i) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun i => c i, fun i => (c i).2, ?_⟩
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Subalgebra.smul_def]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i => ⟨c i, hc i⟩, ?_⟩
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Subalgebra.smul_def]
end _root_.GlobalTheory.ZH.DualLattice
end GlobalTheory.ZH.DualLattice
