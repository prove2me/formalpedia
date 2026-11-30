-- Prove2me | solution 1 for GlobalTheory.UnitaryTheta.map_hYY_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:00:38.665458+00:00
-- url     : https://prove2.me/submissions/bcf8f5f2-dae8-4270-a7a6-80c07a64b4ce

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDual
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_7d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAddHaarMeasurePi
import Theorems.hex_b2.hex_fd.Thm_GlobalTheory_UnitaryTheta_map_hYY_symm
import Theorems.hex_c7.hex_96.Thm_GlobalTheory_UnitaryTheta_map_hYY_smul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 MeasureTheory
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.UnitaryTheta
namespace GlobalTheory.UnitaryTheta
theorem _root_.solution (D : D7) {N N' : ℕ} (z : D.host.K) (x y : Matrix (Fin N') (Fin N) D.host.E) :
    D.host.φ₀ ((hYY D x (z • y) : D.host.K) : D.host.E) =
      (starRingEnd ℂ) (D.host.φ₀ (z : D.host.E)) * D.host.φ₀ ((hYY D x y : D.host.K) : D.host.E) := by
  rw [map_hYY_symm, map_hYY_smul_left, map_mul, ← map_hYY_symm]
end GlobalTheory.UnitaryTheta
