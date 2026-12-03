-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.AlgWtDualEx.match_inv
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:26:09.693743+00:00
-- url     : https://prove2.me/submissions/94a1f958-18d1-4539-8cfb-4f4688eb86b9

import Definitions.hex_84.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_Development

set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP
open PI.UnitaryGroupMassFormula.AlgWtDualEx

variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem solution (γ : GQ L n) (γ₀ : GL (Fin n) L)
    (h : Match L n γ γ₀) : Match L n γ⁻¹ γ₀⁻¹ := by
  have he : ((γ : GAf L n) : GL (Fin n) (AL L)) =
      Matrix.GeneralLinearGroup.map
        (Algebra.TensorProduct.includeLeftRingHom : L →+* AL L) γ₀ := by
    apply Units.ext
    exact h
  have hi : (((γ⁻¹ : GQ L n) : GAf L n) : GL (Fin n) (AL L)) =
      Matrix.GeneralLinearGroup.map
        (Algebra.TensorProduct.includeLeftRingHom : L →+* AL L) γ₀⁻¹ := by
    simpa only [map_inv, InvMemClass.coe_inv] using
      congrArg (fun g : GL (Fin n) (AL L) => g⁻¹) he
  exact congrArg (fun g : GL (Fin n) (AL L) =>
    (g : Matrix (Fin n) (Fin n) (AL L))) hi
