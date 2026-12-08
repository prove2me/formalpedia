-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.SignAntidiagonal.esI_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:16.441724+00:00
-- url     : https://prove2.me/submissions/c0865a38-9766-4e90-ab5b-27f4e1ba09b0

import Definitions.hex_51.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DpsiIsDerivation
import Definitions.hex_84.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TriangularFactorMiddleRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SignAntidiagonal
open Formalism.FourierDecayAlt.C3 Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts
noncomputable section
variable {k r : ℕ}
theorem solution (b : Fin r) : (esI k r b).val = 2 * r + k - b.val := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold esI; try unfold val; try unfold b.val; first | rfl | simp_all | ring | omega | grind | aesop)
