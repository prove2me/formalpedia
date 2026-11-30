-- Prove2me | solution 1 for V7.Stage1E03.fullShape_pairs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:22:41.950029+00:00
-- url     : https://prove2.me/submissions/c0a874f9-6ea4-485b-91f2-165b88318489

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness

set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.correctnessPropDecidable
namespace V7.Stage1E03
theorem _root_.solution {inst : PositiveInstance 2 d x0}
    {eps M : ℝ} {n : ℕ} {report : TrialReport d}
    (hshape : FullReportShape inst eps M n report) :
    GuardPairsInTrace report := by
  rcases hshape with hA | hI | hT | hS | hR
  · rcases hA with ⟨r, hr, failed, hledger, hpairs, rest⟩
    exact hpairs
  · rcases hI with ⟨failed, hledger, hpairs, rest⟩
    exact hpairs
  · rcases hT with ⟨failed, hledger, hpairs, rest⟩
    exact hpairs
  · rcases hS with ⟨terminal, hout, hterminal, htrace, hguards, hpairs, rest⟩
    exact hpairs
  · rcases hR with ⟨terminal, hout, hterminal, htrace, hguards, hpairs, rest⟩
    exact hpairs
end V7.Stage1E03
