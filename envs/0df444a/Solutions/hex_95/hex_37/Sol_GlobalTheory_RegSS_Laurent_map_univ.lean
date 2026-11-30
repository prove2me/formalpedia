-- Prove2me | solution 1 for GlobalTheory.RegSS.Laurent.map_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:07:43.560376+00:00
-- url     : https://prove2.me/submissions/57030ac3-e1c9-4ae5-8e9e-e6c5a0aca7b0

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_23.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitSubtorusLaurentPolynomialPoints
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_RegSS_Laurent_ev_single
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.Laurent
variable {F : Type} [Field F] {s : ℕ}
namespace GlobalTheory.RegSS.Laurent
theorem _root_.solution (t : Fin s → Fˣ) (j : Fin s) :
    Units.map (ev t : AddMonoidAlgebra F (Fin s → ℤ) →* F) (univ F s j) = t j := by
  refine Units.ext ?_
  change ev t (AddMonoidAlgebra.single (Pi.single j 1) 1) = _
  rw [ev_single, one_mul, Finset.prod_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp
end GlobalTheory.RegSS.Laurent
