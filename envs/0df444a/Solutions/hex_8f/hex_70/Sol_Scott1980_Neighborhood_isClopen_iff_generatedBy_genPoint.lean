-- Prove2me | solution 1 for Scott1980.Neighborhood.isClopen_iff_generatedBy_genPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:33:57.924641+00:00
-- url     : https://prove2.me/submissions/b542633c-4a54-446c-854f-a8d2c37888f1

import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Definitions.hex_c2.hex_c6.Def_Scott1980_Neighborhood_Exercise813c
import Theorems.hex_f9.hex_50.Thm_Scott1980_Neighborhood_generatedBy_genPoint_isClopen
import Theorems.hex_31.hex_d7.Thm_Scott1980_Neighborhood_self_mem_box
import Theorems.hex_0f.hex_7b.Thm_Scott1980_Neighborhood_isOpen_box
import Theorems.hex_ba.hex_04.Thm_Scott1980_Neighborhood_generatedBy_genPoint_biUnion
import Theorems.hex_ce.hex_24.Thm_Scott1980_Neighborhood_Subsystem_antisymm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
namespace Scott1980.Neighborhood
theorem _root_.solution {Y : Set (ℕ → Bool)} :
    IsClopen Y ↔ GeneratedBy genPoint Y := by
  refine ⟨fun hY => ?_, generatedBy_genPoint_isClopen⟩
  classical
  have hbox : ∀ f ∈ Y, ∃ I : Finset ℕ, box I f ⊆ Y := by
    intro f hf
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hY.isOpen f hf
    refine ⟨I, fun x hx => hIu fun i hi => ?_⟩
    rw [hx i hi]
    exact (hu i hi).2
  choose Ifn hIfn using hbox
  set Ig : Y → Finset ℕ := fun f => Ifn (f : ℕ → Bool) f.2
  set fg : Y → ℕ → Bool := fun f => (f : ℕ → Bool)
  have hcover : Y ⊆ ⋃ f : Y, box (Ig f) (fg f) :=
    fun f hf => Set.mem_iUnion.mpr ⟨⟨f, hf⟩, self_mem_box _ _⟩
  have hcompact : IsCompact Y := hY.isClosed.isCompact
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover (fun f : Y => box (Ig f) (fg f))
    (fun f => isOpen_box _ _) hcover
  have heq : Y = ⋃ f ∈ t, box (Ig f) (fg f) := by
    refine Set.Subset.antisymm ht (Set.iUnion₂_subset fun f _ => hIfn (f : ℕ → Bool) f.2)
  rw [heq]
  exact generatedBy_genPoint_biUnion t Ig fg
end Scott1980.Neighborhood
