-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.suppLoc_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:02:09.804891+00:00
-- url     : https://prove2.me/submissions/cea7d6c5-e717-43eb-a866-d858076b5a9e

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_a2.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEWaveJc
import Theorems.hex_7f.hex_66.Thm_Formalism_FourierDecayAlt_P_CutSE_tsupport_sub_of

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
theorem _root_.solution {Θ Θ' : (Matrix (Fin n) (Fin n) ℂ → E) → Matrix (Fin n) (Fin n) ℂ → E} (h : SuppLoc Θ)
    (h' : SuppLoc Θ') : SuppLoc (fun f => Θ (Θ' f)) := fun f g hg =>
  h _ g fun hg' => hg (tsupport_sub_of (h' f) hg')
end Formalism.FourierDecayAlt.P.CutSE
