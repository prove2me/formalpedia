-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.uh_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:32:56.917916+00:00
-- url     : https://prove2.me/submissions/77bf47ca-39cf-43ce-bd14-49356f682e00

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
variable {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {g h : Matrix (Fin m) (Fin m) ℂ} (hg : g ∈ UH H) (hh : h ∈ UH H) : g * h ∈ UH H := by
  have hg' : gᴴ * H * g = H := hg
  have hh' : hᴴ * H * h = H := hh
  show (g * h)ᴴ * H * (g * h) = H
  calc (g * h)ᴴ * H * (g * h) = hᴴ * (gᴴ * H * g) * h := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = H := by rw [hg', hh']
end PI.UnitaryGroupMassFormula.GsFr
