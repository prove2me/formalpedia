-- Prove2me | solution 1 for GlobalTheory.CompactHarm.rows_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:27:11.07433+00:00
-- url     : https://prove2.me/submissions/cf3f5785-27f3-4155-acf0-9bd50d9d2abc

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Theorems.hex_1b.hex_4c.Thm_GlobalTheory_Capelli_rowOp_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}
namespace GlobalTheory.CompactHarm
theorem _root_.solution (hp : p ≤ k) (z : Fin k × Fin m → σ) (α : Fin k → ℂ)
    (hα : ∀ c : Fin k, p ≤ c → α c = 0) (P : MvPolynomial σ ℂ)
    (hz : ∀ (c : Fin k) i, p ≤ c → z (c, i) ∉ P.vars) :
    ((∀ c c', c < c' → rowOp ℂ z c c' P = 0) ↔
      ∀ c c', c < c' → rowOp ℂ (fun w => z (Fin.castLE hp w.1, w.2)) c c' P = 0) ∧
    ((∀ c, rowOp ℂ z c c P = α c • P) ↔
      ∀ c, rowOp ℂ (fun w => z (Fin.castLE hp w.1, w.2)) c c P = α (Fin.castLE hp c) • P) := by
  have h0 : ∀ c c' : Fin k, p ≤ c' → rowOp ℂ z c c' P = 0 := fun c c' h => by
    rw [rowOp_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [pderiv_eq_zero_of_notMem_vars (hz _ _ h), mul_zero]
  refine ⟨⟨fun h c c' hc => h (Fin.castLE hp c) (Fin.castLE hp c') hc, fun h c c' hc => ?_⟩,
    ⟨fun h c => h (Fin.castLE hp c), fun h c => ?_⟩⟩
  · by_cases h' : p ≤ c'
    · exact h0 _ _ h'
    · have hc' : (c : ℕ) < c' := hc
      exact h ⟨c, by omega⟩ ⟨c', by omega⟩ hc
  · by_cases h' : p ≤ c
    · rw [h0 _ _ h', hα _ h', zero_smul]
    · exact h ⟨c, by omega⟩
end GlobalTheory.CompactHarm
