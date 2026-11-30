-- Prove2me | solution 1 for GlobalTheory.Count.Cartan.dOp_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:39:42.649896+00:00
-- url     : https://prove2.me/submissions/044148f2-cc01-4b00-8587-b226ac655370

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Theorems.hex_b5.hex_e1.Thm_GlobalTheory_Count_Cartan_dOp_eq
import Theorems.hex_fa.hex_c4.Thm_GlobalTheory_Count_Cartan_norm_unitary_mul
import Theorems.hex_a0.hex_35.Thm_GlobalTheory_Count_Cartan_norm_mul_unitary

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
theorem _root_.solution {k k' : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hk' : k' ∈ Matrix.unitaryGroup (Fin n) ℂ) (g : Matrix (Fin n) (Fin n) ℂ) :
    dOp (k * g * k') = dOp g := by
  rw [dOp_eq, dOp_eq, norm_mul_unitary hk', norm_unitary_mul hk]
end GlobalTheory.Count.Cartan
