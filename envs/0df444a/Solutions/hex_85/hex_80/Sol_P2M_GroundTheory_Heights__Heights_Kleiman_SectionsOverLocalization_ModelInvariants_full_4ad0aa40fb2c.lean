-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelInvariants_full_4ad0aa40fb2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:45:13.462327+00:00
-- url     : https://prove2.me/submissions/2125be7d-1260-4e86-a6ca-63d220aa4801

import Mathlib
import Definitions.hex_0e.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherSide
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_f9.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPointOfSameModel
import Theorems.hex_58.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_birational_of_sameModel_ca8adc3951e5
import Theorems.hex_43.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_normal_of_sameModel_2c7d05cbb6a6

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
namespace ModelInvariants
theorem _root_.solution : ModelInvariants.Statement := by
  intro S _ Ω _ _ K _ ι _ K' _ ι' _ y y' _ _ h
  have hs : IndefiniteRowSideFullHecke.Kleiman2.SameModel S y' y := Eq.symm h
  exact ⟨⟨birational_of_sameModel hs, birational_of_sameModel h⟩,
    ⟨normal_of_sameModel hs, normal_of_sameModel h⟩⟩
end ModelInvariants
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
