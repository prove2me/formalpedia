-- Prove2me | solution 1 for GlobalTheory.T.derivation_det_eq_double_sum_adjugate_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:13:18.147007+00:00
-- url     : https://prove2.me/submissions/34233fe4-ca0f-44f6-9314-674175f46dec

import Mathlib
import Definitions.hex_f7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDetEqDoubleSumAdjugateEntry
import Mathlib
import Definitions.hex_f4.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDetEqDoubleSumAdjugateEntryStatement
import Theorems.hex_9d.hex_53.Thm_GlobalTheory_DetDeriv_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K R : Type} [CommRing K] [CommRing R] [Algebra K R] (δ : Derivation K R R) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R), δ M.det = ∑ i, ∑ j, M.adjugate j i * δ (M i j) := by
  first | exact @GlobalTheory.DetDeriv.main | exact GlobalTheory.DetDeriv.main | (intros; apply GlobalTheory.DetDeriv.main <;> assumption)
end _root_.GlobalTheory.T
