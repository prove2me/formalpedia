-- Prove2me | solution 1 for QAdvOpNorm.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:42:28.605487+00:00
-- url     : https://prove2.me/submissions/74497d0d-f228-48d2-b8f9-3bdf1ae6d2a7

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game
import Theorems.hex_70.hex_b7.Thm_QAdvOpNorm_corollary_3_6
import Theorems.hex_69.hex_a5.Thm_QAdvOpNorm_theorem_3_5

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

open QAdvOpNorm
/-- Theorem 3.4 (arXiv:2609.37467v1, p. 16). Let `G = (C)` be a game with
`C = (Sample, Query, Verify)` in the QROM or the QRPM, and let `T_Sample`, `T`, `T_Verify` be the
numbers of queries that the sampler, adversary and verifier make. Then, for all integers
`S, T ≥ 0`, `Adv^QAI_G(S, T) ≤ √2 · Adv^BF_G(2S(T_Sample + T + T_Verify), T)`
(`Adv` is `δ` for a search game and `ε` for a decision game). -/
theorem solution (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (S T : ℕ) :
    advQAI G S T ≤ Real.sqrt 2 * advBF G (2 * S * (G.TS + T + G.TV)) T := by
  rw [(QAdvOpNorm.theorem_3_5 Ω G hG (2 * S * (G.TS + T + G.TV)) T).1]
  exact QAdvOpNorm.corollary_3_6 Ω G hG S T
