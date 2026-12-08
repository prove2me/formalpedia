-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.supS_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:26:57.129166+00:00
-- url     : https://prove2.me/submissions/f2621846-3fd6-4556-9d92-029a3db50a04

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Theorems.hex_ae.hex_ab.Thm_Formalism_FourierDecayAlt_P_Ux2_supS_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {m : ℕ} (σ : Equiv.Perm (Fin m))
theorem solution (M : Matrix (Fin m) (Fin m) ℂ) : U.supS M = C2.simpleUp M := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold U.supS; try unfold C2.simpleUp; first | rfl | omega | ring | norm_num | simp_all | grind)
