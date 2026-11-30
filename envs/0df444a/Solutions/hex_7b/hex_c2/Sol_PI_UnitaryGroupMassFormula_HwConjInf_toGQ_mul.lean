-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.toGQ_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:11:13.805895+00:00
-- url     : https://prove2.me/submissions/aedad203-9550-4f8e-ac13-9ff34a5784b1

import Definitions.hex_f9.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_VmulCommEvPt
import Definitions.hex_79.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_ChangeOfDens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution (γ₀ δ₀ : GL (Fin n) L) (hγ : γ₀ ∈ GQ0 L n) (hδ : δ₀ ∈ GQ0 L n) :
    toGQ (γ₀ * δ₀) (Subgroup.mul_mem _ hγ hδ) = toGQ γ₀ hγ * toGQ δ₀ hδ := by
  apply Subtype.ext
  apply Subtype.ext
  simp [toGQ, map_mul]
end PI.UnitaryGroupMassFormula.HwConjInf
