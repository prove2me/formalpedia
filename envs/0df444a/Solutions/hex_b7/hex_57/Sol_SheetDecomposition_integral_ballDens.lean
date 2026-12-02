-- Prove2me | solution 1 for SheetDecomposition.integral_ballDens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:27:56.999847+00:00
-- url     : https://prove2.me/submissions/a0fb24c4-2578-4696-a32a-2697a496fb9e

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_a8.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugateUniversalFamily
import Definitions.hex_37.hex_80.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolRed
import Theorems.hex_3e.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_DictMeas_ballMeas_apply
import Theorems.hex_2a.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_DictMeas_measurable_ballDens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
  GlobalTheory.CompanionTheory.Ar.Cusp.ConjFam
open scoped ComplexOrder
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ} (q : Ψ × Fin j × Fin j' ≃ Fin n)
namespace SheetDecomposition
theorem _root_.solution {S : Set (Fin n → ℂ)} (hS : MeasurableSet S) (hD : S ⊆ ballDom q) :
    ∫ t in S, ballDens q t = (ballMeas q S).toReal := by
  rw [ballMeas_apply q hS hD]
  exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)
    (DictMeas.measurable_ballDens q).aestronglyMeasurable
end SheetDecomposition
