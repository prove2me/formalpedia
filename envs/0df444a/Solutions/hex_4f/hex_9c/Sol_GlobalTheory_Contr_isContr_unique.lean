-- Prove2me | solution 1 for GlobalTheory.Contr.isContr_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:09:02.908004+00:00
-- url     : https://prove2.me/submissions/58a68983-6b57-401d-afe2-59b4233bb639

import Mathlib
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ContractionTensorModels
import Definitions.hex_ec.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TprodNeZeroOfNe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace TensorProduct
open GlobalTheory GlobalTheory.Contr
open GlobalTheory.IndefiniteRowSideFullHecke.ContractionTensorModels
variable {H₁ H₂ FF : Type}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup FF] [InnerProductSpace ℂ FF] [CompleteSpace FF]
omit [CompleteSpace H₁] [CompleteSpace FF]
namespace GlobalTheory.Contr
theorem _root_.solution {Tm : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] FF} {It It' : FF →ₗ[ℂ] H₂ →ₛₗ[starRingEnd ℂ] H₁}
    (h : IsContr Tm It) (h' : IsContr Tm It') : It = It' := by
  ext φ y
  exact ext_inner_left ℂ fun x => by rw [h, h']
end GlobalTheory.Contr
