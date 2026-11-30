-- Prove2me | solution 1 for GlobalTheory.CompactHarm.jointTop_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:07:16.719784+00:00
-- url     : https://prove2.me/submissions/2bf50c54-ef61-4a06-8aff-90449d05ce83

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Theorems.hex_95.hex_8f.Thm_GlobalTheory_CompactHarm_polar_rename
import Theorems.hex_5d.hex_2f.Thm_GlobalTheory_Capelli_mixedOp_apply
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_1b.hex_4c.Thm_GlobalTheory_Capelli_rowOp_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}
namespace GlobalTheory.CompactHarm
theorem _root_.solution (f : τ → σ) (hf : Function.Injective f) (z : Fin k × Fin m → τ)
    (y : Fin l × Fin m → τ) (κ : Fin m → ℂ) (α : Fin k → ℂ) (β : Fin l → ℂ)
    (Q : MvPolynomial τ ℂ) :
    JointTop (f ∘ z) (f ∘ y) κ α β (rename f Q) ↔ JointTop z y κ α β Q := by
  have hi : Function.Injective (rename f : MvPolynomial τ ℂ → MvPolynomial σ ℂ) :=
    rename_injective f hf
  have h0 : ∀ R : MvPolynomial τ ℂ, rename f R = 0 ↔ R = 0 := fun R => map_eq_zero_iff _ hi
  simp only [JointTop, mixedOp_apply, rowOp_apply, Function.comp_apply, polar_rename f hf]
  simp only [pderiv_rename hf, ← map_sum, ← map_sub, ← map_smul, h0, hi.eq_iff]
end GlobalTheory.CompactHarm
