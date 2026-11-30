-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_of_charts_c460d97d9504
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:21:19.919003+00:00
-- url     : https://prove2.me/submissions/1620b4de-e300-42ba-972f-fe2a0ff1da2d

import Mathlib
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_c4.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PDomination
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_d8.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
import Definitions.hex_f7.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraRest
import Definitions.hex_00.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailMore
import Definitions.hex_0e.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherSide
import Definitions.hex_57.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestMore
import Definitions.hex_6b.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisRest
import Definitions.hex_b5.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreRest
import Definitions.hex_52.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreBis
import Definitions.hex_f0.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OnePt
import Definitions.hex_86.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DominationDegreeFormOfReading

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (R : Type) [CommRing R] [Algebra R Ω] {K K' : Type} {ι : K → Type}
    {ι' : K' → Type} (y : (Σ k, ι k) → Ω) (y' : (Σ k, ι' k) → Ω)
    (h₁ : ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) →
      ∃ c' : ∀ k, ι' k, (∀ k, y' ⟨k, c' k⟩ ≠ 0) ∧ chartRingOver R y c = chartRingOver R y' c')
    (h₂ : ∀ c' : ∀ k, ι' k, (∀ k, y' ⟨k, c' k⟩ ≠ 0) →
      ∃ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) ∧ chartRingOver R y c = chartRingOver R y' c') :
    IndefiniteRowSideFullHecke.Kleiman2.SameModel R y y' := by
  unfold IndefiniteRowSideFullHecke.Kleiman2.SameModel
  ext z
  constructor
  · rintro ⟨c, hc, p, hp, rfl⟩
    obtain ⟨c', hc', heq⟩ := h₁ c hc
    refine ⟨c', hc', ?_⟩
    rw [← heq]
    exact ⟨p, hp, rfl⟩
  · rintro ⟨c', hc', p, hp, rfl⟩
    obtain ⟨c, hc, heq⟩ := h₂ c' hc'
    refine ⟨c, hc, ?_⟩
    rw [heq]
    exact ⟨p, hp, rfl⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
