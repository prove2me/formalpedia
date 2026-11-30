-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.longest_element_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:23:09.559866+00:00
-- url     : https://prove2.me/submissions/fb66e48e-03cf-4053-84db-705ebba5fdc1

import Definitions.hex_a2.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStep
import Definitions.hex_29.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_LongestElementTranspose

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
theorem _root_.solution {R : Type} [CommRing R] : (W0 R n)ᵀ = W0 R n := by
  ext i j; simp only [W0, Matrix.transpose_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq, Fin.revPerm_apply]
  congr 1; apply propext; constructor <;> (rintro rfl; simp)
end PI.UnitaryGroupMassFormula.HwConjInf
