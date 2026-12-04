-- Prove2me | solution 1 for GlobalTheory.LeviCut.flat_quot_dualWeyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:20:36.89405+00:00
-- url     : https://prove2.me/submissions/a0ba18e2-aa1e-45a4-97e5-069c2d0a7c91

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionLatticeTensorOfSubstitutionSt
import Theorems.hex_70.hex_e8.Thm_Formalism_GradedWeylDivisibility_dualWeylSat
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
namespace GlobalTheory.LeviCut
theorem _root_.solution (q : ℕ) (ν : Fin q → ℕ) :
    Module.Flat ℤ (MvPolynomial (Fin q × Fin q) ℤ ⧸ dualWeyl ℤ q q ν) := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨⟨c, hc⟩, hcx⟩ := (Submodule.mem_torsion_iff x).1 hx
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have : c • f ∈ dualWeyl ℤ q q ν := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]; simpa using hcx
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact dualWeylSat ℤ q q ν c f hc0 this
end GlobalTheory.LeviCut
