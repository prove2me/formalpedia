-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.HenselRootsBounded.mem_Pk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:54.674483+00:00
-- url     : https://prove2.me/submissions/dad6be7e-2acf-418e-8fc0-e59ceaea56f3

import Definitions.hex_ae.hex_a9.Def_Formalism_HermitianCurvature_ThetaExistenceInductiveFromPieces
import Definitions.hex_53.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HenselRootsBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6 Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HenselRootsBounded
variable {K : Type} [CommRing K] {R : Subring K} {ϖ : Kˣ}
theorem solution {k : ℤ} {x : K} : x ∈ Pk R ϖ k ↔ ((ϖ ^ (-k) : Kˣ) : K) * x ∈ R := by 
  exact Iff.rfl
