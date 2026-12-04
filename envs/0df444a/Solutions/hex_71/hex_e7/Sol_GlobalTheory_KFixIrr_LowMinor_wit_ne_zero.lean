-- Prove2me | solution 1 for GlobalTheory.KFixIrr.LowMinor.wit_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:14:25.764755+00:00
-- url     : https://prove2.me/submissions/78768718-a857-400b-8672-aab2f34184bf

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_18.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormExists
import Definitions.hex_0c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasForm
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedLower
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
import Theorems.hex_0e.hex_37.Thm_GlobalTheory_CharPair_detR_ne_zero
import Theorems.hex_40.hex_a6.Thm_GlobalTheory_CharPair_detS_ne_zero
import Theorems.hex_55.hex_c6.Thm_GlobalTheory_FockSplit_jR_injective
import Theorems.hex_f9.hex_64.Thm_GlobalTheory_FockSplit_jS_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair GlobalTheory.FockSplit
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.LowMinor
variable {P Q R S : ℕ}
namespace GlobalTheory.KFixIrr.LowMinor
theorem _root_.solution (h : P ≤ R) (h' : Q ≤ S) (k k' : ℕ) : wit P Q R S h h' k k' ≠ 0 := by
  unfold wit
  refine mul_ne_zero ?_ ?_
  · rw [Ne, map_eq_zero_iff _ (rename_injective _ jR_injective)]
    exact pow_ne_zero _ (detR_ne_zero P Q R h)
  · rw [Ne, map_eq_zero_iff _ (rename_injective _ jS_injective)]
    exact pow_ne_zero _ (detS_ne_zero P Q S h')
end GlobalTheory.KFixIrr.LowMinor
