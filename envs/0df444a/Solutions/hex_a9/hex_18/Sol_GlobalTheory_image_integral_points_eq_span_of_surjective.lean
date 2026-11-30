-- Prove2me | solution 1 for GlobalTheory.image_integral_points_eq_span_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:13:16.925807+00:00
-- url     : https://prove2.me/submissions/04af15bd-209c-4c28-89ae-1f209c3e73f1

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_a2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpanningImageLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (V : Type) [AddCommGroup V]
      [Module C V] [Module O V] [IsScalarTower O C V] (h : ℕ) (π : (Fin h → C) →ₗ[C] V),
      Function.Surjective π → ∃ g : Fin h → V, Submodule.span C (Set.range g) = ⊤ ∧
        Set.range (fun t : Fin h → O => π (fun i => algebraMap O C (t i))) =
          (Submodule.span O (Set.range g) : Set V) := by
  intro C _ O _ _ V _ _ _ _ h π hπ
  have key : ∀ x : Fin h → C, π x = ∑ i, x i • π (Pi.single i 1) := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul]
  refine ⟨fun i => π (Pi.single i 1), ?_, ?_⟩
  · rw [eq_top_iff]
    rintro v -
    obtain ⟨x, rfl⟩ := hπ v
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨x, (key x).symm⟩
  · ext v
    simp only [Set.mem_range, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      rw [key]
      simp only [algebraMap_smul]
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      rw [key]
      simp only [algebraMap_smul]
end GlobalTheory
