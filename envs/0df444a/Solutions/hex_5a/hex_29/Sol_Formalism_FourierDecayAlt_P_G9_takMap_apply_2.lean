-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.G9.takMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:48:34.454235+00:00
-- url     : https://prove2.me/submissions/34ae6d72-7670-4606-8d7d-563bd1aa86cd

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_25.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaussianHessianIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate
open Module
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.G9
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
theorem solution {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (x : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    takMap H x i = ∑ j, H i j * conj (x j) := by 
  rfl
