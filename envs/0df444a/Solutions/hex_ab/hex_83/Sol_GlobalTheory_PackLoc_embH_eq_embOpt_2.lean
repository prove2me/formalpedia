-- Prove2me | solution 2 for GlobalTheory.PackLoc.embH_eq_embOpt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:30:53.643014+00:00
-- url     : https://prove2.me/submissions/e37c7ab1-95d2-41d2-862f-0af5354f0092

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_c2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbLEqEmbOptL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PackLoc
theorem solution {n : ℕ} (e : Option (Fin n) ≃ Fin (n + 1)) (h : Matrix (Fin n) (Fin n) ℂ) :
    GlobalTheory.SepReal.embH e h = embOpt e h := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
