-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_component_local_edge_bounds__p2m_a70877ba_ee67_4eb5_a950_6d5f423393ca_a2
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:20:44.386348+00:00
-- url     : https://prove2.me/submissions/87c5eb35-896f-4f03-97b1-3a1f65f4113a

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
import Mathlib.Tactic


open WilliamsonShmoys
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V) [DecidableRel N.Adj]
    (C : Finset (Finset V))
    (hconnected : ∀ {W : Type} [Fintype W] [LinearOrder W]
      (G : SimpleGraph W) (hW : 3 ≤ Fintype.card W)
      (hconn : G.Connected) (hG : HasPlanarDrawingOn G),
      (letI : DecidableRel G.Adj := Classical.decRel G.Adj
       G.edgeFinset.card + 6 ≤ 3 * Fintype.card W))
    (hbig : ∀ B ∈ C, 3 ≤ B.card →
      letI : DecidableRel N.Adj := Classical.decRel N.Adj
      letI : Fintype {v // v ∈ (↑B : Set V)} := Fintype.ofFinite _
      (N.induce (↑B : Set V)).Connected ∧
      HasPlanarDrawingOn (N.induce (↑B : Set V)))
    (hsingle : ∀ B ∈ C, B.card = 1 →
      letI : DecidableRel N.Adj := Classical.decRel N.Adj
      letI : Fintype {v // v ∈ (↑B : Set V)} := Fintype.ofFinite _
      (N.induce (↑B : Set V)).edgeFinset.card = 0)
    (hpair : ∀ B ∈ C, B.card = 2 →
      letI : DecidableRel N.Adj := Classical.decRel N.Adj
      letI : Fintype {v // v ∈ (↑B : Set V)} := Fintype.ofFinite _
      (N.induce (↑B : Set V)).edgeFinset.card ≤ 1) :
    ∀ B ∈ C,
      letI : DecidableRel N.Adj := Classical.decRel N.Adj
      letI : Fintype {v // v ∈ (↑B : Set V)} := Fintype.ofFinite _
      (N.induce (↑B : Set V)).edgeFinset.card ≤ 3 * B.card ∧
      (3 ≤ B.card →
        (N.induce (↑B : Set V)).edgeFinset.card + 6 ≤ 3 * B.card)  := by
  classical
  intro B hB
  have hcardB : Fintype.card {v // v ∈ (↑B : Set V)} = B.card := by
    rw [← Fintype.card_coe B]; exact Fintype.card_congr (Equiv.refl _)
  have hn : ∀ {α : Type} (G : SimpleGraph α) [Fintype G.edgeSet], G.edgeFinset.card = G.edgeSet.ncard := by
    intro α G _
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  simp only [hn]
  have main : 3 ≤ B.card → (N.induce (↑B : Set V)).edgeSet.ncard + 6 ≤ 3 * B.card := by
    intro h3
    have h := hbig B hB h3
    letI : LinearOrder {v // v ∈ (↑B : Set V)} := Subtype.instLinearOrder _
    have h' := hconnected (N.induce (↑B : Set V)) (hcardB ▸ h3) (by exact h.1) (by convert h.2)
    simp only [hn] at h'
    rw [hcardB] at h'
    exact h'
  refine ⟨?_, main⟩
  by_cases h3 : 3 ≤ B.card
  · have := main h3; omega
  have hle : (N.induce (↑B : Set V)).edgeSet.ncard ≤ (B.card).choose 2 := by
    rw [← hcardB, ← hn]
    exact (N.induce (↑B : Set V)).card_edgeFinset_le_card_choose_two
  have : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 := by omega
  have c0 : Nat.choose 0 2 = 0 := rfl
  have c1 : Nat.choose 1 2 = 0 := rfl
  have c2 : Nat.choose 2 2 = 1 := rfl
  rcases this with h | h | h <;> rw [h] at hle ⊢ <;> omega

