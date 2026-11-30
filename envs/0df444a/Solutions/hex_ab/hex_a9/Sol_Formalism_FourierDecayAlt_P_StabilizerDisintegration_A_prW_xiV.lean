-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.prW_xiV
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:27:27.468047+00:00
-- url     : https://prove2.me/submissions/e70c23fe-7f28-4b1d-8c23-4b0a63f85ff8

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (ξ : Fin r → ℂ) : D.prW k r z (C2.xiV k r ξ) = 0  := by
  have h : (fun i : Fin (2 * r + k + 1) => if r ≤ i.val ∧ i.val ≤ r + k then Formalism.FourierDecayAlt.C2.xiV k r ξ i else 0) = 0 := by
    funext i
    unfold Formalism.FourierDecayAlt.C2.xiV
    simp only [Pi.zero_apply]
    split_ifs <;> first | rfl | omega
  unfold Formalism.FourierDecayAlt.D.prW
  simp only [h]
  simp [herm]

