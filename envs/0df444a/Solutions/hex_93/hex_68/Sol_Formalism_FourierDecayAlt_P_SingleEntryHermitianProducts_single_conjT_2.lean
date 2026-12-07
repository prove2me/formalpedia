-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.single_conjT
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:04:53.932182+00:00
-- url     : https://prove2.me/submissions/fd7eb522-b237-455d-8937-8a4c89e0f0d7

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_60.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HpkMulSingleEsI
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}
theorem solution {n : ℕ} (p q : Fin n) (c : ℂ) : (Matrix.single p q c)ᴴ = Matrix.single q p (star c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
