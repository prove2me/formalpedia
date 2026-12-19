-- Prove2me | solution 1 for UpperTheory.V.Z.Win.plainOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T03:32:29.765252+00:00
-- url     : https://prove2.me/submissions/1865f1f5-fb4c-4963-9056-2cc5f42b8419

import Definitions.hex_a2.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PlainAtR
import Definitions.hex_f0.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_PlainIff
import Definitions.hex_65.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_SphUnl
import Definitions.hex_9d.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_WinUnl
import Definitions.hex_8b.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PAdicTorsionHoms_PlainOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fa.hex_2c.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_plainIff
import Theorems.hex_42.hex_5f.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_sphUnl
import Theorems.hex_0b.hex_3d.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_winUnl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GalOfCusp UpperTheory.Zero.LLC UpperTheory.V UpperTheory.V.Af UpperTheory.V.Z.Gam UpperTheory.V.Z.Win
open GroundTheory.Global.SemiLocal UpperTheory.V.Published
namespace UpperTheory.V.Z.Win
theorem _root_.solution :
    PlainOf := by
  intro K _ _ _ n hn π v
  refine ⟨fun t hw => ?_, ?_⟩
  · exact (UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.plainIff K n hn π v).2 ⟨hw.1, UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.winUnl K n π t v hw⟩
  · rintro ⟨B, hB⟩
    exact (UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.plainIff K n hn π v).2 (UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.sphUnl K n hn π v B hB)
end UpperTheory.V.Z.Win
