-- Prove2me | solution 1 for ThreeFlow.six_le_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:00:51.060242+00:00
-- url     : https://prove2.me/submissions/873ec0fd-25cb-4fda-9205-1fb3afeac4b5

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte
public import Definitions.hex_5b.hex_3b.Def_ThreeFlowLib_ThreeFlowBridge
public import Theorems.hex_43.hex_07.Thm_ThreeFlow_fwd_symm_iff
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace ThreeFlow
theorem _root_.solution (hG : G.IsEdgeConnected 6) (A : Finset (Option V)) (hA : none ∉ A)
    (hne : A.Nonempty) (hfull : insert none A ≠ univ) : 6 ≤ ((toMG G).cut A).card := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨u, rfl⟩ : ∃ u, a = some u := by
    cases a with
    | none => exact absurd ha hA
    | some u => exact ⟨u, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b ∉ insert none A := by
    by_contra h
    push Not at h
    exact hfull (eq_univ_iff_forall.mpr h)
  obtain ⟨v, rfl⟩ : ∃ v, b = some v := by
    cases b with
    | none => simp at hb
    | some v => exact ⟨v, rfl⟩
  have hvA : some v ∉ A := fun h => hb (mem_insert_of_mem h)
  by_contra hlt
  push Not at hlt
  set s : Set (Sym2 V) := ((((toMG G).cut A).image Dart.edge : Finset (Sym2 V)) : Set (Sym2 V))
  have hs : s.encard < 6 := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    have := card_image_le (s := (toMG G).cut A) (f := Dart.edge)
    exact_mod_cast lt_of_le_of_lt this hlt
  obtain ⟨p⟩ := hG u v hs
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {w | some w ∈ A} ha hvA
  have hadj := d.adj
  rw [deleteEdges_adj] at hadj
  apply hadj.2
  let d' : G.Dart := ⟨(d.fst, d.snd), hadj.1⟩
  have hd'e : d'.edge = s(d.fst, d.snd) := rfl
  by_cases hf : fwd G d'
  · refine Finset.mem_coe.mpr (mem_image.mpr ⟨d', ?_, hd'e⟩)
    rw [MG.mem_cut]
    refine ⟨mem_filter.mpr ⟨mem_univ _, hf⟩, Or.inl ⟨hd1, hd2⟩⟩
  · refine Finset.mem_coe.mpr (mem_image.mpr ⟨d'.symm, ?_, ?_⟩)
    · rw [MG.mem_cut]
      refine ⟨mem_filter.mpr ⟨mem_univ _, (fwd_symm_iff G d').mpr hf⟩, Or.inr ⟨hd2, hd1⟩⟩
    · rw [Dart.edge_symm, hd'e]
end ThreeFlow
