-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FrameEntries.ring_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:04:05.654136+00:00
-- url     : https://prove2.me/submissions/4d9aef3b-ca2c-4b57-8294-7588ba047780

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Theorems.hex_a8.hex_3c.Thm_Formalism_FourierDecayAlt_P_FrameEntries_uC_succ
import Theorems.hex_3f.hex_d0.Thm_Formalism_FourierDecayAlt_P_relation_representation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.FrameEntries
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.FrameEntries
theorem _root_.solution (hA : AlgDet) (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ) :
    tV k r z z' i D E (Y + 1) 0 0 * tV k r z z' i D E Y 1 1 - tV k r z z' i D E (Y + 1) 1 0 * tV k r z z' i D E Y 0 1 =
      -(chYY (EV k r i D E) (uC k r i Y) (yV k r z i D E) (etaV k r z i D E) *
        chatA (EV k r i D E) (uC k r i Y) (xv k r z' i) (xbv k r z' i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := relation_representation E k r z i D hD
  rw [← hA _ _ _ _ _ h1 h2 h3 h4 (uC k r i Y) (xv k r z' i) (xbv k r z' i)]
  show qdet (EV k r i D E) (uC k r i (Y + 1)) *
      -ch2 (EV k r i D E) (uC k r i Y - 1) (yV k r z i D E) (xv k r z' i) (etaV k r z i D E) (xbv k r z' i) -
      -chY (EV k r i D E) (uC k r i (Y + 1)) (yV k r z i D E) (xbv k r z' i) *
        -chX (EV k r i D E) (uC k r i Y - 1) (xv k r z' i) (etaV k r z i D E) = _
  rw [uC_succ, mul_neg, neg_mul_neg, neg_add, sub_eq_add_neg]
end Formalism.FourierDecayAlt.P.FrameEntries
