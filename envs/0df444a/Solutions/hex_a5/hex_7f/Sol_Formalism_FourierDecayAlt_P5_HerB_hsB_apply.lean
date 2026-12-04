-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.hsB_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:16:51.417832+00:00
-- url     : https://prove2.me/submissions/12ba719d-6685-45bf-8486-3f32250d2be8

import Definitions.hex_3e.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormCDZPsiCLe
import Definitions.hex_79.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HsRealSmulRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.FourierDecayAlt.P5.HerA
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (A C : Wq →L[ℂ] Wp) : hsB A C = B.hsInner A C := rfl
end Formalism.FourierDecayAlt.P5.HerB
