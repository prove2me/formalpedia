-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.tsupport_sub_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:43:33.914252+00:00
-- url     : https://prove2.me/submissions/059235a6-3ce8-4fb0-b894-5d4b4ae5fc4d

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_a2.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEWaveJc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
set_option linter.style.haveILetI false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution {f φ : Matrix (Fin n) (Fin n) ℂ → E} (h : ∀ g, g ∉ tsupport f → φ g = 0) :
    tsupport φ ⊆ tsupport f := by
  refine closure_minimal (fun g hg => ?_) (isClosed_tsupport f)
  by_contra hc
  exact hg (h g hc)
end Formalism.FourierDecayAlt.P.CutSE
