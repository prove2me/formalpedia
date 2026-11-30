-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.meas_lamF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:04:33.818056+00:00
-- url     : https://prove2.me/submissions/148de919-71f0-458a-bc56-dfc5d7b14baa

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
import Theorems.hex_8c.hex_71.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_meas_htY

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution (hA : D.Ax) (T : ℝ) (γ : PG F) : MeasurableSet (D.LamF T γ) := by
  have := hA.cF
  have e : D.LamF T γ = ⋂ s : Fin 2 → F, ⋂ (_ : s ≠ 0), ⋂ (_ : Fix s γ), {y | D.HtY s y ≤ T} := by
    ext y
    simp only [Dat.LamF, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (meas_htY D hA s) measurable_const
end UpperTheory.Esk.HeightsOnQuotientLemmas
