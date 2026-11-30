-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.sub_wbPart_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:38:33.960292+00:00
-- url     : https://prove2.me/submissions/e352dea7-6e34-45da-a266-8bb2d426d0df

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Theorems.hex_04.hex_1f.Thm_PI_UnitaryGroupMassFormula_GsFr_wbPart_mid
import Theorems.hex_84.hex_4c.Thm_PI_UnitaryGroupMassFormula_GsFr_esI_hi
import Theorems.hex_60.hex_09.Thm_PI_UnitaryGroupMassFormula_GsFr_mem_Xsp_iff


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
    ξ - wbPart k r ξ ∈ Xsp k r := by
  rw [mem_Xsp_iff]
  intro i hi
  by_cases h2 : i.val ≤ r + k
  · exact wbPart_mid ξ i hi h2
  · simp only [Pi.sub_apply, wbPart]
    rw [if_neg (by omega), sub_zero]
    exact esI_hi hX i (by omega)
end PI.UnitaryGroupMassFormula.GsFr
