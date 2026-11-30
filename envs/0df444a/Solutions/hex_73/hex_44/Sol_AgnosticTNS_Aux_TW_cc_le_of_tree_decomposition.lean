-- Prove2me | solution 1 for AgnosticTNS.Aux.TW.cc_le_of_tree_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:37:59.906391+00:00
-- url     : https://prove2.me/submissions/033614be-4e36-4edd-88e1-ed132ef33ae9

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
import Theorems.hex_87.hex_5c.Thm_AgnosticTNS_Aux_MS_contraction_seq_of_line_graph_td
import Theorems.hex_e7.hex_15.Thm_AgnosticTNS_Aux_LTD_line_graph_tree_decomposition
open Classical
open AgnosticTNS.Supplement

theorem solution {n : ℕ} {ι : Type} [Fintype ι] (G : SimpleGraph (Fin n))
    (T : SimpleGraph ι) (hT : T.IsTree) (B : ι → Finset (Fin n)) (t : ℕ)
    (hcov : ∀ v, ∃ i, v ∈ B i)
    (hedge : ∀ u v, G.Adj u v → ∃ i, u ∈ B i ∧ v ∈ B i)
    (hconn : ∀ v, (T.induce {i | v ∈ B i}).Connected)
    (hwidth : ∀ i, (B i).card ≤ t + 1) :
    (∃ steps, IsContractionSeq G steps ∧
      contrComplexity G steps ≤ G.maxDegree * (t + 1) - 1) ∧
    cc G ≤ G.maxDegree * (t + 1) - 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := AgnosticTNS.Aux.LTD.line_graph_tree_decomposition G T hT B t
    G.maxDegree hcov hedge hconn hwidth (fun v => G.degree_le_maxDegree v)
  have hex : ∃ steps, IsContractionSeq G steps ∧
      contrComplexity G steps ≤ G.maxDegree * (t + 1) - 1 :=
    AgnosticTNS.Aux.MS.contraction_seq_of_line_graph_td G T hT
      (fun i => G.edgeFinset.filter fun e => ∃ v ∈ B i, v ∈ e) (G.maxDegree * (t + 1) - 1)
      (fun i => Finset.filter_subset _ _) (by convert h1) (by convert h2) (by convert h3)
      (fun i => by
        have h4' : (G.edgeFinset.filter fun e => ∃ v ∈ B i, v ∈ e).card ≤ G.maxDegree * (t + 1) := by
          convert h4 i
        omega)
  refine ⟨hex, ?_⟩
  obtain ⟨steps, hs, hc⟩ := hex
  exact le_trans (Nat.sInf_le ⟨steps, hs, rfl⟩) hc
