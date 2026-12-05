-- Prove2me | solution 1 for GlobalTheory.SteepMult.CasDom.position_section
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:06:14.348736+00:00
-- url     : https://prove2.me/submissions/543271a6-84e9-47ad-bad7-774f96c881ea

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_c1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitaryTAct
import Definitions.hex_4e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonalityStatement
import Definitions.hex_27.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirSectionSumIdentity
import Theorems.hex_e2.hex_02.Thm_GlobalTheory_SteepMult_formT_apply
import Theorems.hex_29.hex_91.Thm_GlobalTheory_SteepMult_sum_update_swap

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
theorem solution (k : ℕ) (i : Fin k) (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (Z : Mat R S) (L : Module.End ℂ W)
    (Ψ : (Fin k → NC R S) → W) :
    ∑ g, formT 1 B (factorOp 1 0 Z (section1 Ψ i g)) (fun h => L (section1 Ψ i g h)) =
      (Fintype.card (NC R S) : ℂ) * formT k B (factorOp k i Z Ψ) (fun g => L (Ψ g)) := by
  classical
  set s : (Fin k → NC R S) → ℂ := fun g' => B (factorOp k i Z Ψ g') (L (Ψ g')) with hs
  have h1 : ∀ g (h : Fin 1 → NC R S), B (factorOp 1 0 Z (section1 Ψ i g) h) (L (section1 Ψ i g h)) =
      s (Function.update g i (h 0)) := by
    intro g h
    simp [hs, factorOp, section1]
  have h2 : ∀ g, ∑ h : Fin 1 → NC R S, s (Function.update g i (h 0)) = ∑ y, s (Function.update g i y) := by
    intro g
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (NC R S)) _ _ (fun h => rfl)
  simp only [formT_apply, h1, h2]
  have := sum_update_swap i (fun (_ g' : Fin k → NC R S) => s g')
  rw [this]
  simp [Finset.sum_const, Finset.mul_sum, hs]
