-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.nb_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:51:55.767429+00:00
-- url     : https://prove2.me/submissions/d986ad81-9af0-43a8-bfb8-24b6650684d4

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_25.hex_8f.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_uMap
import Theorems.hex_9c.hex_3c.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_Nset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
open PI.UnitaryGroupMassFormula.DLm.NBk
variable {k r : ℕ}
variable (Bm : Matrix (Fin r) (Fin (k + 1)) ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
namespace PI.UnitaryGroupMassFormula.DLm.NBk
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hB : Bm *ᵥ zW k r z = 0) (hS : Sᴴ = -S) :
    unipotentBlockMatrix k r Bm S ∈ C2.N0set k r z := by
  show _ ∧ _
  exact ⟨nb_Nset Bm S hS, nb_uMap Bm S hz hB⟩
end PI.UnitaryGroupMassFormula.DLm.NBk
