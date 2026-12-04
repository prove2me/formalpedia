-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.Jmu.fdegHC_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:40:32.795584+00:00
-- url     : https://prove2.me/submissions/708e2250-58aa-46ef-ba69-b8922f8bd973

import Definitions.hex_d5.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDeg
import Definitions.hex_1c.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuHC
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_3c.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegreeBoundOfHolomorphicContinuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData MeasureTheory Finset
open scoped ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu
theorem _root_.solution {n : ℕ} (x : Fin n → ℝ) : 0 ≤ PI.UpqRep.fdegHC x := by
  unfold PI.UpqRep.fdegHC
  refine div_nonneg (prod_nonneg fun a _ => prod_nonneg fun b _ => abs_nonneg _)
    (prod_nonneg fun a _ => prod_nonneg fun b hb => ?_)
  have := (mem_filter.1 hb).2
  have : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := by exact_mod_cast this
  linarith
end Formalism.FourierDecayAlt.P.CutBP.Jmu
