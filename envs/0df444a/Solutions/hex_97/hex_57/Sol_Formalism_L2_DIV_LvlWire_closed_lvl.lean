-- Prove2me | solution 1 for Formalism.L2.DIV.LvlWire.closed_lvl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T21:58:19.181832+00:00
-- url     : https://prove2.me/submissions/fb7d4a8e-a3a6-4db1-8f90-f9fa8f54ffe6

import Definitions.hex_5a.hex_bc.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HhOfInputs
import Definitions.hex_0b.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalLinkOfBranchIdentitiesAndMultiplicity
import Definitions.hex_5b.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_LogXLowerFamilyOfTheorems
import Definitions.hex_f7.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_HeckeRamifiedZeroAll
import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_87.hex_0d.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_NoColumnCase_LvlWire
import Theorems.hex_c5.hex_45.Thm_Formalism_L2_DIV_LvlWire_lvlF_of_ties
import Theorems.hex_06.hex_20.Thm_Formalism_L2_DIV_LvlWire_nuFullF_of_lvl
import Theorems.hex_3c.hex_1b.Thm_Formalism_L2_DIV_LvlWire_muRank_of_lvl
import Theorems.hex_b5.hex_9f.Thm_Formalism_L2_DIV_LvlWire_proviso_of_working_class
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_5d.hex_8b.Thm_Formalism_L2_Top3_closed_of_mem
import Theorems.hex_57.hex_91.Thm_Formalism_L2_Top3_real_place_second_layer_conditions_of_choice
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_2b.hex_2d.Thm_Formalism_MainNotions_DIV_Ev_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.LvlWire
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT
variable {eps : ℝ}
namespace Formalism.L2.DIV.LvlWire
theorem _root_.solution {𝒜 : FamClass} (sel : Formalism.L2.TSel 𝒜)
    (hχ : Closed (Formalism.L2.Top3.D3 3 𝒜) fun Fm _ => ∀ hc : Formalism.L2.Top3.D3 3 𝒜 Fm, ∃ x0 : ℝ,
      ∀ x (hx : Fm.x1 < x) (h : (sel Fm (Formalism.L2.Top3.d3_a hc)).1 ≤ x), x0 ≤ x →
        ∀ (i : Fm.Ix x) u, ChiFin0 (((sel Fm (Formalism.L2.Top3.d3_a hc)).2 x hx h i).T.cols.forms u)) :
    Closed (Formalism.L2.Top3.D3 3 𝒜) fun Fm _ => J.LvlF Fm ∧ NuFullF Fm ∧ J.MuRank Fm :=
  Formalism.L2.Top3.closed_of_mem <| hχ.imp fun Fm _ _ h hc =>
    have hE : J.LvlF Fm := lvlF_of_ties Fm (Formalism.L2.Top3.real_place_second_layer_conditions_of_choice (sel Fm (Formalism.L2.Top3.d3_a hc)) (h hc)) hc.2.2.1
    ⟨hE, nuFullF_of_lvl Fm hE, muRank_of_lvl Fm (by norm_num) (proviso_of_working_class Fm hc) hE hc.2.2.1⟩
end Formalism.L2.DIV.LvlWire
