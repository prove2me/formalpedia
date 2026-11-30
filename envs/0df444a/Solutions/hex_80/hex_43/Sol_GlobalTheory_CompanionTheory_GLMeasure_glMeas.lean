-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GLMeasure.glMeas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:09:34.138521+00:00
-- url     : https://prove2.me/submissions/11406ccc-0f0e-43db-b9f2-021de6eda845

import Mathlib
import Definitions.hex_df.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_TwistClassAssociation_TwClassUnique
import Definitions.hex_d1.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableT2LocalField
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_CompanionTheory_GLMeasure_secondCountable_GL
import Theorems.hex_e3.hex_68.Thm_GlobalTheory_CompanionTheory_GLMeasure_sigmaCompact_GL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GLMeasure
open ValuativeRel
namespace GlobalTheory.CompanionTheory.GLMeasure
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], PositivityTheory.Lbc.GLMeas k := by
  intro k _ _ _ _ n _ _
  haveI := secondCountable_GL k n
  haveI := sigmaCompact_GL k n
  refine ⟨inferInstance, inferInstance, fun μ hμ => ?_⟩
  haveI : SigmaFinite μ := Measure.IsHaarMeasure.sigmaFinite μ
  infer_instance
end GlobalTheory.CompanionTheory.GLMeasure
