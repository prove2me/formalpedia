-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_exists_std_14058e27faad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:24.569625+00:00
-- url     : https://prove2.me/submissions/127bcdaf-3b41-4771-b327-926e9e7a3ea7

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_04.hex_07.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_DpOfPre
import Definitions.hex_b5.hex_5a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ChooseFac
import Definitions.hex_2f.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsDividedPowersAug
import Theorems.hex_95.hex_90.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_dividedPowers_aug_5170161fe2d1
import Theorems.hex_92.hex_14.Thm_GlobalTheory_PDA_PDPoly_e_succ_mem_aug
import Theorems.hex_96.hex_57.Thm_P2M_FubiniStudyChowHeightFormula__Adr_dp_split_a3c0e305d11f
import Theorems.hex_b9.hex_37.Thm_P2M_FubiniStudyChowHeightFormula__Adr_e_succ_mem_aug_b6ba72038a9e
import Theorems.hex_0d.hex_a9.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_lift_and_aug_5b1e35f06538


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
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
open PowerSeries
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (B : Type) [CommRing B] (J : Ideal B) (δ : DividedPowers J) (Q : PDPoly B) :
    ∃ η : DividedPowers (Q.ext J), Q.IsStd δ η := by
  obtain ⟨η, hη⟩ := exists_dividedPowers_aug B Q
  obtain ⟨-, ε, hε⟩ := exists_lift_and_aug B Q
  obtain ⟨θ, hθ, hθη⟩ := dp_split B J δ Q.P ε Q.aug η hε
  refine ⟨θ, ⟨hθ, fun n => ?_⟩⟩
  rw [hθη n _ (Q.e_succ_mem_aug 0)]
  exact hη n
end FubiniStudyChowHeightFormula₂.Adr
