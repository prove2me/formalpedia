-- Prove2me | solution 1 for UpperTheory.satake_galois_compatibility_of_hecke_eigensystem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T14:08:21.32981+00:00
-- url     : https://prove2.me/submissions/0744aa35-ff69-44c1-abbe-8222dc0b3859

import Definitions.hex_36.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GuDefs
import Definitions.hex_0f.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsGalRepOfOfIso
import Definitions.hex_b7.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_LocCompC
import Definitions.hex_0c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_SatLoc
import Definitions.hex_39.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SatakeGaloisCompatibilityOfHeckeEigensystem
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_41.hex_4f.Thm_GlobalTheory_CuspRep_CuspSub_isSmooth_finPart
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ef.hex_23.Thm_UpperTheory_V_Af_ExLib_eventually_sat
import Theorems.hex_76.hex_c3.Thm_UpperTheory_V_Af_locCompC
import Theorems.hex_8e.hex_89.Thm_UpperTheory_V_Af_satLoc
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Af UpperTheory.V.Af.Gu
namespace UpperTheory
theorem _root_.solution :
    HypothesesH → SatLink := by
  intro PH E _ _ _ a π
  have P := PH.toClassicalTheorems
  refine ⟨fun w σ hσ B => (satLoc P E a w σ).2 _ π.finPart ((locCompC P E a π w).2 σ hσ) B, ?_⟩
  exact ExLib.eventually_sat (satLoc P) π.finPart π.isSmooth_finPart fun w =>
    let ⟨⟨σ, hσ⟩, hi⟩ := locCompC P E a π w
    ⟨σ, hi σ hσ⟩
end UpperTheory
