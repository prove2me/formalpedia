-- Prove2me | solution 3 for GlobalTheory.ZarhinFam.mem_ord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T07:10:28.910368+00:00
-- url     : https://prove2.me/submissions/353f61c0-8b2d-4f1c-9f4b-fee4f6f2e432

import Mathlib
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntMatrixTransposeMulEqSmulOne
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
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
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
