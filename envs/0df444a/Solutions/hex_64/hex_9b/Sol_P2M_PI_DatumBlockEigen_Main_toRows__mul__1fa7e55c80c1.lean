-- Prove2me | solution 1 for P2M_PI_DatumBlockEigen_Main_toRows__mul__1fa7e55c80c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T08:47:39.932072+00:00
-- url     : https://prove2.me/submissions/3fa96156-2c88-48ae-9888-a33770e50a9d

import Mathlib
import Definitions.hex_e0.hex_5b.Def_Formalism_PeriodIntegrals_DatumBlockEigen
import Definitions.hex_48.hex_3a.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_LemmaU
import Definitions.hex_f1.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BlockEigenvalues_IsIntInvOfUnit
import Definitions.hex_4f.hex_8d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BlockEigenvalues_PhiUZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.DatumBlockEigen PI.DatumBlockEigen.Main
open PI.DatumBlockEigen.Unit Formalism.DoubleCosetMeasures
variable {F : Type} [Field F] {a t : ℕ}
namespace PI.DatumBlockEigen.Main
theorem _root_.solution (N : Matrix (Fin a ⊕ Fin t) (Fin a ⊕ Fin t) F)
    (x : Matrix (Fin a ⊕ Fin t) (Fin a) F) :
    toRows₁ (N * x) = N.toBlocks₁₁ * toRows₁ x + N.toBlocks₁₂ * toRows₂ x := by
  ext i j
  simp [Matrix.toRows₁, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toRows₂, Matrix.mul_apply,
    Fintype.sum_sum_type]
end PI.DatumBlockEigen.Main
