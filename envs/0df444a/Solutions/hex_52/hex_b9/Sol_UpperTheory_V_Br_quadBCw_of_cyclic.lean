-- Prove2me | solution 1 for UpperTheory.V.Br.quadBCw_of_cyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T15:55:49.415986+00:00
-- url     : https://prove2.me/submissions/f7096f14-ca0a-432d-8b74-579ce09a2ff1

import Definitions.hex_02.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_NormQuad
import Definitions.hex_63.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_SelfIso
import Definitions.hex_e6.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_WeakEx
import Definitions.hex_34.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_SplitOf
import Definitions.hex_5b.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_QuadBC
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_5f.hex_88.Thm_GlobalTheory_ZM_CycBase_cyc
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut
import Theorems.hex_69.hex_6a.Thm_UpperTheory_V_Br_normQuad
import Theorems.hex_9b.hex_da.Thm_UpperTheory_V_Br_selfIso
import Theorems.hex_b8.hex_0d.Thm_UpperTheory_V_Br_splitOf
import Theorems.hex_e0.hex_3b.Thm_UpperTheory_V_Br_weakEx
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published
namespace UpperTheory.V.Br
theorem _root_.solution (hN : GlobalTheory.Mem.LiteralAutomorphy.LitN) (smo : StrongMultOneReal) (cyc : CyclicBaseChange) (hC : ExC) (hR : ExR) :
    UpperTheory.V.Br.QuadBCw := by
  intro F E _ _ _ _ _ _ _ h2 a _ ha π _
  rcases Br.weakEx cyc F E h2 a ha π with ⟨η, hη, ht⟩ | ⟨P, hP⟩
  · exact Or.inl ⟨η, Br.normQuad hN.aut.art F E h2 η hη, Br.selfIso smo F a ha π η (h2 ▸ hη.2.1) ht⟩
  · refine Or.inr ⟨P, hP, fun hreg ⟨χ, hχ⟩ => ?_⟩
    haveI : Algebra.IsQuadraticExtension F E := { finrank_eq_two' := h2 }
    haveI : IsCMField E := IsCMField.ofCMExtension F E
    exact Br.splitOf hN hC hR F E h2 a ha π χ P hreg hχ hP
end UpperTheory.V.Br
