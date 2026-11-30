-- Prove2me | solution 1 for term_denotable_finite_support
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T09:12:25.17044+00:00
-- url     : https://prove2.me/submissions/927682f8-5080-489d-94da-daebaa7d5d15

-- Generated from ChapterPaFreeCompletion.lean — solution of term_denotable_finite_support
import Mathlib
import Definitions.hex_42.hex_b3.Def_ChapterPaFreeCompletion
import Definitions.hex_3d.hex_7a.Def_ChapterRieszFischer
import Definitions.hex_4f.hex_6d.Def_ChapterA4



open Set
open Filter
open BookProof.ChapterRieszFischer

set_option maxHeartbeats 1000000 in
theorem solution (v : DenseCore) :
    (Function.support (v : ℕ → ℝ)).Finite := Finsupp.finite_support (v : ℕ →₀ ℝ)
