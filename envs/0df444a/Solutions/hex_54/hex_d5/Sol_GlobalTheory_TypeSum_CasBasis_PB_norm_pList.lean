-- Prove2me | solution 1 for GlobalTheory.TypeSum.CasBasis.PB.norm_pList
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:19:38.418219+00:00
-- url     : https://prove2.me/submissions/ec677144-929f-4b05-8a12-f5044deedaef

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_45.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceHermitianOrthonormalBasisMulEqIte
import Theorems.hex_18.hex_6b.Thm_GlobalTheory_TypeSum_CasBasis_PB_norm_one
import Theorems.hex_07.hex_14.Thm_GlobalTheory_TypeSum_CasBasis_PB_pList_eq
import Theorems.hex_a9.hex_aa.Thm_P2M_GlobalTheory_TypeSum_CasBasis_PB_mem_pairs__713bc9ace79d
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
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.TypeSum.CasBasis.PB
variable {n : ℕ}
theorem solution (ε : Fin n → Bool) : ∀ X ∈ pList ε, B X X = 1 := by
  intro X hX
  rw [pList_eq, List.mem_flatMap] at hX
  obtain ⟨⟨a, b⟩, hp, hX⟩ := hX
  exact norm_one (mem_pairs' hp) X hX
