-- Prove2me | solution 2 for GlobalTheory.ThA.TorusJac.aT_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:22:52.287924+00:00
-- url     : https://prove2.me/submissions/0d949a5a-a96b-4581-8e5a-6229baa29afd

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_53.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueRootCoordinatesMapBesselTorusConj
import Theorems.hex_f6.hex_66.Thm_GlobalTheory_ThA_TorusJac_aT_mul
import Theorems.hex_d3.hex_ea.Thm_GlobalTheory_ThA_TorusJac_aT_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusJac
variable {k r : ℕ}
namespace GlobalTheory.ThA.TorusJac
theorem _root_.solution {α : ℂ} (h : α ≠ 0) : IsUnit (aT k r α).det :=
  Matrix.isUnit_det_of_right_inverse (B := aT k r α⁻¹) (by rw [aT_mul, mul_inv_cancel₀ h, aT_one])
end GlobalTheory.ThA.TorusJac
