-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.AlgWtDualEx.match_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:30:16.980453+00:00
-- url     : https://prove2.me/submissions/703c4ac7-3824-4098-a74f-671a4d047768

import Definitions.hex_84.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_Development
import Definitions.hex_33.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_AlgDualCore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AlgWtDualEx
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
variable {L n}
namespace PI.UnitaryGroupMassFormula.AlgWtDualEx
theorem _root_.solution (γ : GQ L n) (γ₀ : GL (Fin n) L) (h : Match L n γ γ₀) : Match L n γ⁻¹ γ₀⁻¹ := by
  have hm : ((γ : GAf L n) : GL (Fin n) (AL L)) =
      Matrix.GeneralLinearGroup.map (Algebra.TensorProduct.includeLeftRingHom : L →+* AL L) γ₀ :=
    Units.ext h
  unfold Match
  have : (((γ⁻¹ : GQ L n) : GAf L n) : GL (Fin n) (AL L)) =
      Matrix.GeneralLinearGroup.map (Algebra.TensorProduct.includeLeftRingHom : L →+* AL L) γ₀⁻¹ := by
    rw [map_inv, ← hm]
    rfl
  rw [this]
  rfl
end PI.UnitaryGroupMassFormula.AlgWtDualEx
