-- Prove2me | solution 1 for PI.AmpRootHaarW.uh_ct_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:58:46.899446+00:00
-- url     : https://prove2.me/submissions/7cac9fcf-363d-4290-9da4-5a8a52e8d6a8

import Definitions.hex_a4.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_NegOnePowMulSelf
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan
import Theorems.hex_bc.hex_98.Thm_PI_AmpRootCommon_uh_mul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}
namespace PI.AmpRootHaarW
theorem _root_.solution {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hg : g ∈ UH (Hpk k r)) :
    gᴴ * Hpk k r = Hpk k r * g⁻¹ := by
  have h : gᴴ * Hpk k r * g = Hpk k r := hg
  calc gᴴ * Hpk k r = gᴴ * Hpk k r * (g * g⁻¹) := by rw [uh_mul_inv hg, Matrix.mul_one]
    _ = Hpk k r * g⁻¹ := by rw [← Matrix.mul_assoc, h]
end PI.AmpRootHaarW
