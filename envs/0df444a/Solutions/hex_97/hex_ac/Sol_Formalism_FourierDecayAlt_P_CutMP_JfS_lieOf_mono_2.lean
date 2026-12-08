-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.JfS.lieOf_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:15:00.00348+00:00
-- url     : https://prove2.me/submissions/b5e2c851-bb31-4a54-b76c-6ac3927e3099

import Definitions.hex_32.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutRegFFName
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_81.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSmoothCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem solution {k r : ℕ} {A B' : Set (B.Mat k r)} (h : A ⊆ B') : lieOf A ⊆ lieOf B' := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold lieOf; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
