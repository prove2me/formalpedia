-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.inWb_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:41:37.128718+00:00
-- url     : https://prove2.me/submissions/bfd53bba-d4fd-4370-aa8e-d864a97cbb7a

import Definitions.hex_d4.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GenCapRepIntertwine
import Definitions.hex_35.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadCorrespondenceOfParts
import Definitions.hex_04.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DframeCommute

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution (hr : r = 0) (v : Fin (2 * r + k + 1) → ℂ) : inWb k r v := by
  subst hr; intro i hi; exfalso; have := i.isLt; omega
end Formalism.FourierDecayAlt.P.PBI
