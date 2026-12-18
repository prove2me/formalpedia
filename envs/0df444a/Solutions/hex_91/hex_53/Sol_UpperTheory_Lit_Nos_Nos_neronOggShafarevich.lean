-- Prove2me | solution 1 for UpperTheory.Lit.Nos.Nos.neronOggShafarevich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T01:03:02.195752+00:00
-- url     : https://prove2.me/submissions/844e6a17-426e-4425-883e-182e7f364cfd

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_65.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionUnramifiedOfHasGoodReductionStatement
import Definitions.hex_ca.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionUnramifiedImpTateModuleAndInfiniteStatement
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteTorsionUnramifiedOfTateModuleUnramifiedStatement
import Definitions.hex_1f.hex_d8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_HasGoodReductionOfInfiniteTorsionUnramified
import Definitions.hex_84.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_NeronOggShafarevich
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_9d.hex_95.Thm_GlobalTheory_T_infinite_torsionUnramified_of_tateModuleUnramified
import Theorems.hex_9e.hex_76.Thm_GlobalTheory_T_torsionUnramified_imp_tateModule_and_infinite
import Theorems.hex_fa.hex_d2.Thm_GlobalTheory_T_torsionUnramified_of_hasGoodReduction_alt
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_b9.hex_47.Thm_UpperTheory_Lit_Nos_C6_hasGoodReduction_of_infinite_torsionUnramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Nos UpperTheory.Lit.Nos.Nos
open GlobalTheory
namespace UpperTheory.Lit.Nos.Nos
theorem _root_.solution : NeronOggShafarevichSt := by
  intro R K Ω _ _ _ _ _ _ _ _ _ _ V hV A _ _ hA
  tfae_have 1 → 2 := GlobalTheory.T.torsionUnramified_of_hasGoodReduction_alt R K Ω V hV A
  tfae_have 2 → 4 := fun hb => (GlobalTheory.T.torsionUnramified_imp_tateModule_and_infinite R K Ω V A hb).1
  tfae_have 2 → 3 := fun hb => (GlobalTheory.T.torsionUnramified_imp_tateModule_and_infinite R K Ω V A hb).2
  tfae_have 4 → 3 := by
    rintro ⟨l, hf, hl, ht⟩
    exact GlobalTheory.T.infinite_torsionUnramified_of_tateModuleUnramified R K Ω V hV A hA l hl ht
  tfae_have 3 → 1 := UpperTheory.Lit.Nos.C6.hasGoodReduction_of_infinite_torsionUnramified R K Ω V hV A hA
  tfae_finish
end UpperTheory.Lit.Nos.Nos
