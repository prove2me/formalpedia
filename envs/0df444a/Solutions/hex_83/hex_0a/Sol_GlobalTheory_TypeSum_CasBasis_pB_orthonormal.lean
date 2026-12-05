-- Prove2me | solution 1 for GlobalTheory.TypeSum.CasBasis.pB_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:23:09.608972+00:00
-- url     : https://prove2.me/submissions/e0d1591f-5a8b-4889-8964-86af4774246b

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_45.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceHermitianOrthonormalBasisMulEqIte
import Theorems.hex_15.hex_4e.Thm_GlobalTheory_TypeSum_CasBasis_PB_B_comm
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_TypeSum_CasBasis_PB_norm_pList
import Theorems.hex_e2.hex_41.Thm_GlobalTheory_TypeSum_CasBasis_PB_pairwise_pList
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis
theorem solution : ∀ (n : ℕ) (ε : Fin n → Bool) (a b : Fin (pList ε).length),
    (trace (pB ε a * pB ε b)).re = if a = b then 1 else 0 := by
  intro n ε a b
  have hpw := List.pairwise_iff_get.1 (PB.pairwise_pList ε)
  show PB.B (pB ε a) (pB ε b) = _
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_neg h.ne]; exact hpw a b h
  · rw [if_pos rfl]; exact PB.norm_pList ε _ (List.get_mem _ _)
  · rw [if_neg h.ne', PB.B_comm]; exact hpw b a h
