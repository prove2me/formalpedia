-- Prove2me | solution 1 for GlobalTheory.SteepMult.CasDom.formT_herm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:21:19.36939+00:00
-- url     : https://prove2.me/submissions/8b8f7b7c-d920-404a-818f-bbd2eb886036

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_c1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitaryTAct
import Definitions.hex_4e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonalityStatement
import Definitions.hex_27.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirSectionSumIdentity
import Theorems.hex_e2.hex_02.Thm_GlobalTheory_SteepMult_formT_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.CasDom
variable {R S : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
theorem solution (k : ℕ) {actW : Mat R S →ₗ[ℂ] Module.End ℂ W} {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
    (hU : IsUnitary actW B) (Ψ Φ : (Fin k → NC R S) → W) : (formT k B Φ Ψ).re = (formT k B Ψ Φ).re := by
  rw [formT_apply, formT_apply, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← hU.1 (Ψ g) (Φ g)]
  simp
