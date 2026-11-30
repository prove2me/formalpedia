-- Prove2me | solution 1 for ContiguousCake597.Approximate.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:39:47.77456+00:00
-- url     : https://prove2.me/submissions/281b7699-5a88-4595-ab50-777046612963

import Theorems.hex_df.hex_c8.Thm_ContiguousCake597_Approximate_restricted_reduces_general
import Theorems.hex_71.hex_e8.Thm_ContiguousCake597_Approximate_unary_reduces_binary
import Theorems.hex_be.hex_4d.Thm_ContiguousCake597_Approximate_threshold_reduces_cake
import Theorems.hex_db.hex_e8.Thm_ContiguousCake597_Approximate_eol_total
import Theorems.hex_4f.hex_4b.Thm_ContiguousCake597_Approximate_cake_binary_reduces_eol
import Theorems.hex_70.hex_87.Thm_ContiguousCake597_Approximate_eol_reduces_threshold
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans
import Definitions.hex_c3.hex_90.Def_ContiguousCake597_Approximate_Analysis

open ContiguousCake597.Approximate CardinalMatching

theorem solution :
    QuasiStrictNE.PPADComplete (CakeProblem .binary false) ∧
    QuasiStrictNE.PPADComplete (CakeProblem .unary false) ∧
    QuasiStrictNE.PPADComplete (CakeProblem .binary true) ∧
    QuasiStrictNE.PPADComplete (CakeProblem .unary true) := by
  have memb : ∀ Q : TetrisHard.Rows.SearchProblem,
      SearchReduces Q QuasiStrictNE.EndOfLine → Q ∈ QuasiStrictNE.PPAD := by
    intro Q h
    refine ⟨?_, h⟩
    intro s hs
    obtain ⟨f, g, _, _, hc⟩ := h
    obtain ⟨hv, ha⟩ := hc s hs
    obtain ⟨t, ht⟩ := eol_total _ hv
    exact ⟨_, ha t ht⟩
  have toEol : ∀ Q : TetrisHard.Rows.SearchProblem,
      SearchReduces Q (CakeProblem .binary false) → SearchReduces Q QuasiStrictNE.EndOfLine :=
    fun Q h => ConstrSOSP.searchReduces_trans _ _ _ h cake_binary_reduces_eol
  have hard : ∀ Q : TetrisHard.Rows.SearchProblem,
      SearchReduces (CakeProblem .unary true) Q →
        ∀ R ∈ QuasiStrictNE.PPAD, SearchReduces R Q := by
    intro Q h R hR
    exact ConstrSOSP.searchReduces_trans _ _ _ hR.2
      (ConstrSOSP.searchReduces_trans _ _ _ eol_reduces_threshold
        (ConstrSOSP.searchReduces_trans _ _ _ threshold_reduces_cake h))
  have ub := unary_reduces_binary
  have rg := restricted_reduces_general
  refine ⟨⟨memb _ cake_binary_reduces_eol, hard _ ?_⟩, ⟨memb _ (toEol _ (ub false)), hard _ (rg _)⟩,
    ⟨memb _ (toEol _ (rg _)), hard _ (ub true)⟩,
    ⟨memb _ (toEol _ (ConstrSOSP.searchReduces_trans _ _ _ (ub true) (rg _))), ?_⟩⟩
  · exact ConstrSOSP.searchReduces_trans _ _ _ (ub true) (rg _)
  · intro R hR
    exact ConstrSOSP.searchReduces_trans _ _ _ hR.2
      (ConstrSOSP.searchReduces_trans _ _ _ eol_reduces_threshold threshold_reduces_cake)
