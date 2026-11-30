-- Prove2me | solution 1 for GlobalTheory.Count.Cartan.dOp_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:47:21.26006+00:00
-- url     : https://prove2.me/submissions/6a511bed-93b8-46b1-8649-ce549c27561a

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Theorems.hex_b5.hex_e1.Thm_GlobalTheory_Count_Cartan_dOp_eq
import Theorems.hex_7e.hex_d5.Thm_GlobalTheory_Count_Cartan_norm_pos_of_isUnit
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Cartan
variable {n : ℕ}
namespace GlobalTheory.Count.Cartan
theorem _root_.solution (hn : 1 ≤ n) {g g' : Matrix (Fin n) (Fin n) ℂ} (hg : IsUnit g) (hg' : IsUnit g') :
    dOp (g * g') ≤ dOp g + dOp g' := by
  rw [dOp_eq, dOp_eq, dOp_eq, ← Real.log_mul (norm_pos_of_isUnit hn hg).ne'
    (norm_pos_of_isUnit hn hg').ne']
  exact Real.log_le_log (norm_pos_of_isUnit hn (hg.mul hg')) (norm_mul_le _ _)
end GlobalTheory.Count.Cartan
