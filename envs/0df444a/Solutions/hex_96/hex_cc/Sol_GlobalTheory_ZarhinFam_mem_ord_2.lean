-- Prove2me | solution 2 for GlobalTheory.ZarhinFam.mem_ord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:54:04.033355+00:00
-- url     : https://prove2.me/submissions/0fbca741-f912-4da5-a4d6-5d9821e03b78

import Mathlib
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntMatrixTransposeMulEqSmulOne
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam
theorem solution {d : ℕ} {N : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ} :
    N ∈ ord d ↔ ∀ i j, (d : ℤ) ∣ N (Sum.inr i) (Sum.inl j) := by 
  exact Iff.rfl
