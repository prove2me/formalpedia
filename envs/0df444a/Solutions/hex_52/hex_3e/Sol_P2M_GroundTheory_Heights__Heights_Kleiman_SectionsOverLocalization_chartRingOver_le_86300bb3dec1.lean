-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_le_86300bb3dec1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:59:11.735077+00:00
-- url     : https://prove2.me/submissions/21ebc03e-0422-49d6-9940-279f5d2a901d

import Mathlib
import Definitions.hex_f7.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraRest
import Definitions.hex_76.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMulMemAdjoinOfIsLocalization
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
import Definitions.hex_72.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelWithBaseLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts)
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
  {S' : Type} [CommRing S'] [Algebra S S'] [Algebra S' Ω] [IsScalarTower S S' Ω]
  (M : Submonoid S) [IsLocalization M S']
variable {K : Type} {ι : K → Type}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) :
    ∀ a ∈ chartRingOver S y c, a ∈ chartRingOver S' y c := by
  have hle : chartRingOver S y c ≤ (chartRingOver S' y c).restrictScalars S :=
    Algebra.adjoin_le fun x hx => (Algebra.subset_adjoin hx : x ∈ Algebra.adjoin S' _)
  exact fun a ha => hle ha
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
