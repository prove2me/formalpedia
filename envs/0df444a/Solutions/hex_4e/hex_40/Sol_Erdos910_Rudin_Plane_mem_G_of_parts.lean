-- Prove2me | solution 1 for Erdos910.Rudin.Plane.mem_G_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:31:29.066511+00:00
-- url     : https://prove2.me/submissions/c84ebbe4-a0ae-466d-a3a7-7dfa69f912f2

import Mathlib
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}
theorem solution {W : Section Q} {S P₀ P₁ : Set E} (hP0 : ∃ O, IsOpen O ∧ P₀ = Q.I ∩ O)
    (hP1 : ∃ O, IsOpen O ∧ P₁ = Q.I ∩ O) (hd : Disjoint P₀ P₁) (hSP : Disjoint S (P₀ ∪ P₁))
    (hcov : W.carrier \ S ⊆ P₀ ∪ P₁) (hS : Disjoint S W.ends)
    (h0 : W.end0 ⊆ closure (W.carrier ∩ P₀)) (h1 : W.end1 ⊆ closure (W.carrier ∩ P₁)) :
    W ∈ Q.G S := by
  obtain ⟨O₀, hO₀, rfl⟩ := hP0
  obtain ⟨O₁, hO₁, rfl⟩ := hP1
  refine ⟨hS, W.carrier ∩ (Q.I ∩ O₀), W.carrier ∩ (Q.I ∩ O₁), ?_,
    hd.mono inter_subset_right inter_subset_right,
    ⟨interior W.links ∩ O₀, isOpen_interior.inter hO₀, ?_⟩,
    ⟨interior W.links ∩ O₁, isOpen_interior.inter hO₁, ?_⟩, h0, h1⟩
  · ext w
    constructor
    · rintro ⟨hw, hwS⟩
      rcases hcov ⟨hw, hwS⟩ with h | h
      exacts [Or.inl ⟨hw, h⟩, Or.inr ⟨hw, h⟩]
    · rintro (⟨hw, h⟩ | ⟨hw, h⟩)
      · exact ⟨hw, fun hS' => Set.disjoint_left.1 hSP hS' (Or.inl h)⟩
      · exact ⟨hw, fun hS' => Set.disjoint_left.1 hSP hS' (Or.inr h)⟩
  · ext w; simp only [Section.carrier, mem_inter_iff]; tauto
  · ext w; simp only [Section.carrier, mem_inter_iff]; tauto
