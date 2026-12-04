-- Prove2me | solution 1 for NodeStableProj.Main.claim_3_8
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:13:30.345959+00:00
-- url     : https://prove2.me/submissions/182b6602-d66f-4683-8b22-33d625122e4f

import Mathlib
import Definitions.hex_3d.hex_db.Def_NodeStableProj_Main_Projection
import Definitions.hex_d4.hex_54.Def_NodeStableProj_Main_Concurrent

open MeasureTheory

/-!
Counterexample to `NodeStableProj.Main.claim_3_8` as published: on the one-vertex graph
(`V = {vstar}`) the mechanism index type `↥(G.V.erase vstar)` is empty, so no `Adversary`
exists (its `query` field would map a nonempty domain into an empty type).
-/

namespace NodeStableProj.Dev.C38
open NodeStableProj.Main

def G1 : Graph where
  V := {0}
  E := ∅
  loopless := by simp
  edge_subset := by simp

lemma no_adversary :
    IsEmpty (Adversary ↥(G1.V.erase 0) unitInterval Bool Graph) := by
  constructor
  intro A
  have h := (A.query (fun _ => 0) []).2.2.2
  simp [G1] at h

end NodeStableProj.Dev.C38

open NodeStableProj.Main NodeStableProj.Dev.C38

theorem solution : ¬ (∀ (D Dhat : ℕ) (εt : ℝ) (_hD : 0 < D) (_hDD : D < Dhat) (_hεt : 0 < εt)
    (G G' : Graph) (vstar : ℕ) (_hGG' : FixedVertexNeighbors G G' vstar)
    (_hiso : G.deg vstar = 0) (ω : ℕ → ℝ)
    (_hω : Good (((Dhat : ℝ) - D) / 2) G.V.card ω),
    ∃ A : Adversary ↥(G.V.erase vstar) unitInterval Bool Graph,
      IsSparseComposition (fun _ => svtMechanism (((D : ℝ) + Dhat) / 2) εt) A Dhat ∧
      compositionLaw (fun _ => svtMechanism (((D : ℝ) + Dhat) / 2) εt) A false =
        projTildeLawFixing D Dhat εt G vstar ω ∧
      compositionLaw (fun _ => svtMechanism (((D : ℝ) + Dhat) / 2) εt) A true =
        projTildeLawFixing D Dhat εt G' vstar ω) := by
  intro h
  have hG : FixedVertexNeighbors G1 G1 0 :=
    ⟨rfl, by simp [G1], rfl, Or.inl (by simp [Graph.deg, G1])⟩
  have hgood : Good ((((2 : ℕ) : ℝ) - (1 : ℕ)) / 2) G1.V.card (fun _ => 0) := by
    refine ⟨by norm_num, fun ℓ h1 h2 => ?_⟩
    simp [G1] at h2
    omega
  obtain ⟨A, _⟩ := h 1 2 1 one_pos one_lt_two one_pos G1 G1 0 hG
    (by simp [Graph.deg, G1]) (fun _ => 0) hgood
  exact no_adversary.false A
