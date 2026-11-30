-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.esI_hi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:30:53.309706+00:00
-- url     : https://prove2.me/submissions/62a557a1-55f6-4f29-8880-e4899bdc09dd

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {ξ : Fin (2 * r + k + 1) → ℂ} (hX : ∀ a : Fin r, ξ (esI k r a) = 0) :
    ∀ i : Fin (2 * r + k + 1), r + k < i.val → ξ i = 0 := by
  intro i hi
  have := i.isLt
  have e : esI k r ⟨2 * r + k - i.val, by omega⟩ = i := Fin.ext (by simp only [esI, Fin.val_mk]; omega)
  rw [← e]
  exact hX _
end PI.UnitaryGroupMassFormula.GsFr
