-- Prove2me | solution 1 for QECDecodingHardness.AllThree.np_hard_all_three_decoding_problems
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:17:16.692277+00:00
-- url     : https://prove2.me/submissions/08cc2262-b641-44ea-a6b8-1d463066d2b1

import Theorems.hex_bc.hex_e6.Thm_QECDecodingHardness_AllThree_npOracleHard_of_threeDM_answer_decoder
import Theorems.hex_58.hex_db.Thm_QECDecodingHardness_AllThree_colorCodeZ_threeDM_answer_decoder
import Theorems.hex_a6.hex_0e.Thm_QECDecodingHardness_AllThree_surfaceCodeXYZ_threeDM_answer_decoder
import Theorems.hex_55.hex_85.Thm_QECDecodingHardness_AllThree_transversalCNOTZ_threeDM_answer_decoder

open QECDecodingHardness.AllThree

theorem minimumAnswer_total (S : CheckSystem) (s : Syndrome S) :
    ∃ a, MinimumAnswer S s a := by
  classical
  by_cases h : ∃ e : Error S, Allowed S e ∧ syndrome S e = s
  · have hex : ∃ w : ℕ, ∃ e : Error S, Allowed S e ∧ syndrome S e = s ∧ errorWeight e = w := by
      obtain ⟨e, he1, he2⟩ := h
      exact ⟨_, e, he1, he2, rfl⟩
    obtain ⟨e, he1, he2, hw⟩ := Nat.find_spec hex
    refine ⟨true :: encodeError e, Or.inr ⟨e, ⟨he1, he2, fun f hf1 hf2 => ?_⟩, rfl⟩⟩
    rw [hw]
    exact Nat.find_min' hex ⟨f, hf1, hf2, rfl⟩
  · exact ⟨[false], Or.inl ⟨rfl, h⟩⟩

theorem task_total (f : DecodingFamily) :
    ∀ q : (decodingSearchTask f).Query, ∃ a, (decodingSearchTask f).accepts q a :=
  fun q => minimumAnswer_total _ _

theorem solution :
    NPOracleHard (decodingSearchTask .colorCodeZ) ∧
    NPOracleHard (decodingSearchTask .surfaceCodeXYZ) ∧
    NPOracleHard (decodingSearchTask .transversalCNOTZ) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g, D, hg, hD, hc⟩ := colorCodeZ_threeDM_answer_decoder
    exact npOracleHard_of_threeDM_answer_decoder _ (task_total _) g hg D hD hc
  · obtain ⟨g, D, hg, hD, hc⟩ := surfaceCodeXYZ_threeDM_answer_decoder
    exact npOracleHard_of_threeDM_answer_decoder _ (task_total _) g hg D hD hc
  · obtain ⟨g, D, hg, hD, hc⟩ := transversalCNOTZ_threeDM_answer_decoder
    exact npOracleHard_of_threeDM_answer_decoder _ (task_total _) g hg D hD hc
