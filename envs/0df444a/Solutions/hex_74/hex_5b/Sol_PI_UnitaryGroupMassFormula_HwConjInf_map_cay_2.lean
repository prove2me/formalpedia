-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.HwConjInf.map_cay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:39:27.828582+00:00
-- url     : https://prove2.me/submissions/bdb92451-2c9e-4a3c-af1b-335196d7becf

import Definitions.hex_5f.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_CayMulConjTranspose
import Definitions.hex_6b.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensitySecondBound
import Definitions.hex_c6.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensityFirstBound
import Theorems.hex_f5.hex_39.Thm_PI_UnitaryGroupMassFormula_HwConjInf_mapMatrix_inv
import Theorems.hex_90.hex_6c.Thm_PI_UnitaryGroupMassFormula_HwConjInf_map_skewL
import Theorems.hex_02.hex_bc.Thm_PI_UnitaryGroupMassFormula_HwConjInf_det_one_add_skewL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Matrix
open scoped ComplexOrder
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
variable [IsCMField L]
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution (b : Matrix (Fin n) (Fin n) L) (w : InfinitePlace L) :
    w.embedding.mapMatrix (cay (skewL b)) = cay (skewOf (zOf b) w) := by
  unfold cay
  rw [map_mul, mapMatrix_inv _ _ (det_one_add_skewL b), map_sub, map_add, map_one, map_skewL]
end PI.UnitaryGroupMassFormula.HwConjInf
