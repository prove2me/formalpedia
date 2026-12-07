-- Prove2me | solution 1 for UpperTheory.GalN.cusp_of_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:36:21.861612+00:00
-- url     : https://prove2.me/submissions/dd65d58a-2aaa-486e-8d6e-cea7ec104487

import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_96.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspContragredientIsCMConjTwistOfPairedInvTranspStatement
import Definitions.hex_3f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGlobalOfGelfandKazhdan
import Definitions.hex_c3.hex_64.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PolarizedGaloisRepresentations_GaloisRepOfPolarizedPairLit
import Definitions.hex_6f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisRepOfPolarizedPairOfHyps
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_0b.hex_71.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopStd
import Definitions.hex_03.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_CuspOfPair
import Theorems.hex_5c.hex_9b.Thm_Formalism_DivisionValues_compNorm
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_fe.hex_3d.Thm_GlobalTheory_T_cuspContragredientIsCMConjTwist_of_paired_invTranspose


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
theorem _root_.solution (hGK : GlobalTheory.Published.GelfandKazhdanDual) (hP : PairU) : CuspU := by
  intro E Ω _ _ _ _ _ _ l _ ι a ha π χ hr hpol
  exact hP E Ω l ι a ha π χ hr
    ⟨hpol.sign, GlobalTheory.T.cuspContragredientIsCMConjTwist_of_paired_invTranspose E a π (GlobalTheory.GalOfCusp.compNorm E χ) (hGK E a _) hpol.dual⟩
end UpperTheory.GalN
