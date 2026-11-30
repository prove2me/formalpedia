-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.sg_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:04:13.822585+00:00
-- url     : https://prove2.me/submissions/6f9cd71f-0090-4959-90e8-88317290d562

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.FourierDecayAlt.Q
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution {X : Type*} [AddCommMonoid X] {m : ℕ} (F : Fin m → Fin m → X) :
    (∑ w, ∑ w', if w ≠ w' then F w w' else 0) = ∑ i, ∑ i', if i < i' then F i i' + F i' i else 0 := by
  have h1 : ∀ w w' : Fin m, (if w ≠ w' then F w w' else 0) =
      (if w < w' then F w w' else 0) + (if w' < w then F w w' else 0) := by
    intro w w'
    rcases lt_trichotomy w w' with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have h2 : (∑ w, ∑ w', if w' < w then F w w' else 0) = ∑ i, ∑ i', if i < i' then F i' i else 0 :=
    Finset.sum_comm
  simp_rw [h1, Finset.sum_add_distrib]
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ => ?_
  split_ifs <;> simp
end Formalism.FourierDecayAlt.P.Qx6
