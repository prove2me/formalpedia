-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.ms_ofC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:21:47.741269+00:00
-- url     : https://prove2.me/submissions/0f4e0929-e240-4f5d-b900-84ddeeeb4997

import Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ae.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCoefficientHasCompactSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux3
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Formalism.FourierDecayAlt.P.PBI.Sm
open scoped ComplexConjugate
variable {k j ρ : ℕ}
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {m n : ℕ}
    {f : E → (Fin m → Fin n → ℂ)} (hf : ContDiffAt ℝ ∞' f x) : MS (fun y => Matrix.of (f y)) x := by
  intro i j
  exact contDiffAt_pi.1 (contDiffAt_pi.1 hf i) j
end Formalism.FourierDecayAlt.P.PBI
