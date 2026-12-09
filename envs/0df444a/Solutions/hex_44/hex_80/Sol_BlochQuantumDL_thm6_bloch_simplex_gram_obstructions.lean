-- Prove2me | solution 1 for BlochQuantumDL.thm6_bloch_simplex_gram_obstructions
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:05:00.878281+00:00
-- url     : https://prove2.me/submissions/2195ac1a-c3e5-4b3f-bfee-6545de040769

import Definitions.hex_08.hex_31.Def_BlochQuantumDistanceLaplacianCore_8BTSYM

open BlochQuantumDL BlochQuantumDL.ZS6 BlochQuantumDL.ZQ6 BlochQuantumDL.ZG

theorem solution :
    checkBlochGramRank 4 = true ∧
    checkBlochGramRank 5 = true ∧
    checkBlochGramRank 7 = true ∧
    (4 - 1 > 2 ∧ 5 - 1 > 3 ∧ 7 - 1 > 5) :=
  ⟨rfl, rfl, rfl, by decide⟩
