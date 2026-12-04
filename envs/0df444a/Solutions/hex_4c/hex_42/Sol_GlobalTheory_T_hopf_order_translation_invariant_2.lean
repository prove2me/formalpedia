-- Prove2me | solution 2 for GlobalTheory.T.hopf_order_translation_invariant
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:33:30.786157+00:00
-- url     : https://prove2.me/submissions/7c5f9c43-000f-486f-84f2-6e4ffea7aa15

import Mathlib
import Definitions.hex_cc.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderTranslationInvariant
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_98.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderTranslationInvariantStatement
import Theorems.hex_6d.hex_e4.Thm_PositivityTheory_HtPt_Twhopf_translate_mem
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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (T : Type) [CommGroup T] (A : Subalgebra R (T → R)), IsHopfOrder A → ∀ f ∈ A, ∀ t, (fun h => f (t * h)) ∈ A := by
  first
  | exact (fun R CommRing R T CommGroup T A => (fun hh1 => ((PositivityTheory.HtPt.Twhopf.translate_mem _ _ _ _ _ _ A) hh1)))
  | (intros; exact (fun R CommRing R T CommGroup T A => (fun hh1 => ((PositivityTheory.HtPt.Twhopf.translate_mem _ _ _ _ _ _ A) hh1))))
  | (apply PositivityTheory.HtPt.Twhopf.translate_mem <;> first | assumption | infer_instance)
