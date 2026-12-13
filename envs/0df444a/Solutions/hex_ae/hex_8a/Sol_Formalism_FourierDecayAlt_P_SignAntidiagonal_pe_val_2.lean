-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:32.86635+00:00
-- url     : https://prove2.me/submissions/88d6f033-4f53-44d7-9542-99f6e2210845

import Mathlib
import Definitions.hex_97.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThirdPolynomialExpansion
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_de.hex_56.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstPeelingMinorMemIdeal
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
open Formalism.FourierDecayAlt.C3 Formalism.REAL Formalism.QuantumDeterminants
theorem solution (k r p : ℕ) : (pe k r p).val = min p (2 * r + k) := by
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
  | (try unfold val; try unfold min; first | rfl | simp_all | ring | omega | grind | aesop)
