-- Prove2me | solution 1 for GlobalTheory.RegSS.IdemTorus.idemLin_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:04:13.1998+00:00
-- url     : https://prove2.me/submissions/a8c8ee16-087e-4fa6-bc0d-5a677bc5a891

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitSubtorusOfIdempotentFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.IdemTorus
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {ι : Type} [Fintype ι]
  [DecidableEq ι]
namespace GlobalTheory.RegSS.IdemTorus
theorem _root_.solution (p : ι → Matrix n n A) (x : Matrix n n A) (h : ∀ k, Commute x (p k))
    (c : ι → A) : Commute x (idemLin p c) :=
  (Commute.one_right x).add_right (Commute.sum_right _ _ _ fun k _ => (h k).smul_right _)
end GlobalTheory.RegSS.IdemTorus
