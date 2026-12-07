-- Prove2me | solution 2 for GlobalTheory.GenericCharBlock.rankOneUnit_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:58.142456+00:00
-- url     : https://prove2.me/submissions/90cb1fb0-8748-4b25-9602-0c2d42aa09b7

import Mathlib
import Definitions.hex_b4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperOfGenericCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.GenericCharBlock
open Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (Q : Matrix ι ι K) (q μ : K) (hQ : Q * Q = q • Q)
    (hμ : 1 + μ * q ≠ 0) : (rankOneUnit Q q μ hQ hμ).val = 1 + μ • Q := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
