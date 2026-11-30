-- Prove2me | solution 1 for GlobalTheory.T.hopf_order_induction_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:57:19.596134+00:00
-- url     : https://prove2.me/submissions/56f2fd85-ad0d-49d8-9eb6-21785483a7cf

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderInductionId
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_af.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderInductionIdStatement
import Theorems.hex_6e.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_BT_indOrder_id_eq_of_isHopfOrder


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (T : Type) [CommGroup T] (A : Subalgebra R (T → R)), IsHopfOrder A → indOrder (MonoidHom.id T) A = A := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.indOrder_id_eq_of_isHopfOrder | exact GlobalTheory.CompanionTheory.Ar.BT.indOrder_id_eq_of_isHopfOrder | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.indOrder_id_eq_of_isHopfOrder <;> assumption)
end _root_.GlobalTheory.T
