-- Prove2me | solution 1 for GlobalTheory.Fc.Ind.small_along
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T14:18:35.612007+00:00
-- url     : https://prove2.me/submissions/be2fd4df-907e-4aa6-acc0-2cd1a98ffefa

import Mathlib
import Definitions.hex_55.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseRankDimension
import Definitions.hex_3d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaDegreeStatement
import Definitions.hex_44.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaLimitStatement
import Definitions.hex_33.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourFRLeMinGOfSizeG
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualSmallOfParts
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_10.hex_c7.Thm_Formalism_MainNotions_Pk_Closed_of_class
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_cf.hex_5d.Thm_GlobalTheory_Fc_w3_a
import Theorems.hex_96.hex_4c.Thm_GlobalTheory_T_indefinite_scale_theta_degree
import Theorems.hex_5e.hex_0d.Thm_GlobalTheory_T_indefinite_scale_theta_limit
import Theorems.hex_19.hex_38.Thm_GlobalTheory_four_f_r_le_min_g_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Fc GlobalTheory.Fc.Ind
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.Ind
namespace GlobalTheory.Fc.Ind
theorem _root_.solution : ∀ (𝒜 : FamClass) (σ : RawSel Part 𝒜), AtAll PSeeEx 𝒜 σ → AtAll PPA 𝒜 σ → EvWC (fun _ => True) Small 𝒜 σ := by
  intro 𝒜 σ hS hP
  refine Formalism.MainNotions.Pk.Closed.of_class fun Fm CH hw _ _ => ⟨0, le_refl _, fun C _ => ?_⟩
  obtain ⟨x0, hx0⟩ := GlobalTheory.four_f_r_le_min_g_family _ Fm
  refine ⟨x0, fun x hx hx0' i => ?_⟩
  have hA := hx0 x hx0' hx i
  have hs := hS Fm (w3_a hw) x hx i
  have hp := hP Fm (w3_a hw) x hx i
  refine ⟨fun w hw1 => ((σ Fm (w3_a hw) x hx i).muDef C CH).2.2.2 w |>.2 hw1, ?_, ?_⟩
  · exact GlobalTheory.T.indefinite_scale_theta_limit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs
  · exact GlobalTheory.T.indefinite_scale_theta_degree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Fm.D x i).tcLL hA (σ Fm (w3_a hw) x hx i).ok1 hp.1 C CH
end GlobalTheory.Fc.Ind
