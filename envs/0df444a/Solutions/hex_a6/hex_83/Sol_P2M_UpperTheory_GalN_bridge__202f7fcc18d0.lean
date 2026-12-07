-- Prove2me | solution 1 for P2M_UpperTheory_GalN_bridge__202f7fcc18d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:07:28.121097+00:00
-- url     : https://prove2.me/submissions/33295812-c404-42f6-8d51-edad1d151cb6

import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_96.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspContragredientIsCMConjTwistOfPairedInvTranspStatement
import Definitions.hex_3f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGlobalOfGelfandKazhdan
import Definitions.hex_c3.hex_64.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PolarizedGaloisRepresentations_GaloisRepOfPolarizedPairLit
import Definitions.hex_6f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisRepOfPolarizedPairOfHyps
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_0b.hex_71.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopStd
import Definitions.hex_03.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_CuspOfPair
import Theorems.hex_77.hex_2c.Thm_UpperTheory_GalN_cusp_of_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.ContraPair
open UpperTheory UpperTheory.GalN
namespace UpperTheory.GalN
theorem _root_.solution : GlobalTheory.Published.GelfandKazhdanDual → (CarU → CarU) ∧ (PairU → CuspU) :=
  fun hGK => ⟨id, cusp_of_pair hGK⟩
end UpperTheory.GalN
