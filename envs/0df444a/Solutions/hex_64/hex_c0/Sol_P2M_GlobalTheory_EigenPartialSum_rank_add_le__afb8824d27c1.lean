-- Prove2me | solution 1 for P2M_GlobalTheory_EigenPartialSum_rank_add_le__afb8824d27c1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T22:56:14.571219+00:00
-- url     : https://prove2.me/submissions/9209e2c3-ec2d-4275-8ac5-e89e4b4b178a

import Definitions.hex_8d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsSumEigenvaluesNoncompactPartLe
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.EigenPartialSum
theorem _root_.solution {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (A + B).rank ≤ A.rank + B.rank  := by
  unfold Matrix.rank
  have h : LinearMap.range (A + B).mulVecLin ≤ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_sup.2 ⟨A.mulVecLin x, ⟨x, rfl⟩, B.mulVecLin x, ⟨x, rfl⟩, by simp [Matrix.add_mulVec]⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)



