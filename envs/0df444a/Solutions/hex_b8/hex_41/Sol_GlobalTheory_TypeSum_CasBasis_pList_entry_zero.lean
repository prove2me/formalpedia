-- Prove2me | solution 1 for GlobalTheory.TypeSum.CasBasis.pList_entry_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:06:53.101287+00:00
-- url     : https://prove2.me/submissions/98d4ea19-1365-4f64-b0bd-f05f36c452f3

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceSkewHermitianMulHermitianOrthonormalBasis
import Theorems.hex_11.hex_96.Thm_GlobalTheory_TypeSum_CasBasis_unitE_apply_eq_zero_of_sign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis
theorem solution {n : ℕ} {ε : Fin n → Bool} {Y : Mx n} (hY : Y ∈ pList ε) {a b : Fin n}
    (hab : ε a = ε b) : Y a b = 0 := by
  unfold pList at hY
  obtain ⟨p, hp, hY⟩ := List.mem_flatMap.1 hY
  have hpe : ε p.1 ≠ ε p.2 := by
    have := (List.mem_filter.1 hp).2
    simp at this
    exact this.2
  have h1 : unitE p.1 p.2 a b = 0 :=
    unitE_apply_eq_zero_of_sign (ε := ε) (by simp [hab, hpe])
  have h2 : unitE p.2 p.1 a b = 0 :=
    unitE_apply_eq_zero_of_sign (ε := ε) (by simp [hab, Ne.symm hpe])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
  rcases hY with rfl | rfl <;>
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, h1, h2, sub_zero, add_zero, smul_zero]
