-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_birational_of_sameModel_ca8adc3951e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:05:53.108205+00:00
-- url     : https://prove2.me/submissions/3fddf4a7-a174-4bb8-9c64-616a17aa2e69

import Mathlib
import Definitions.hex_0e.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherSide
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_f9.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPointOfSameModel
import Theorems.hex_3a.hex_95.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_closure_locIn_442f717dee07
import Theorems.hex_d6.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_point_of_sameModel_9dcdfc462adc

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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}
    {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι' k) → Ω} (h : IndefiniteRowSideFullHecke.Kleiman2.SameModel S y y')
    (hb : IndefiniteRowSideFullHecke.Kleiman2.IsBirational S y') : IndefiniteRowSideFullHecke.Kleiman2.IsBirational S y := by
  intro c hc
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (chartRingOver S y c)
  have := hP.isPrime
  obtain ⟨c', hc', P', hP', hzz⟩ := exists_point_of_sameModel h hc P
  have := hP'
  rw [← closure_locIn _ P, hzz, closure_locIn]
  exact hb c' hc'
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
