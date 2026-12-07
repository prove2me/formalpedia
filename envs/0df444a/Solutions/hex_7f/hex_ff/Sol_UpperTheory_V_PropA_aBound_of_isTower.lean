-- Prove2me | solution 1 for UpperTheory.V.PropA.aBound_of_isTower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:32:07.77004+00:00
-- url     : https://prove2.me/submissions/0da23ce3-6304-4cb4-bcc4-d39faa3302a5

import Definitions.hex_b3.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ABoundOfDescends
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_GenLevel
import Definitions.hex_0c.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_Descends
import Definitions.hex_b0.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ABoundOfIsTower
import Theorems.hex_55.hex_15.Thm_UpperTheory_V_PropA_aBound_of_descends
import Theorems.hex_cd.hex_c3.Thm_UpperTheory_V_PropA_descends
import Theorems.hex_d7.hex_d9.Thm_UpperTheory_V_PropA_genLevel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.GaloisCohomology
namespace UpperTheory.V.PropA
theorem _root_.solution (hP : GlobalTheory.Published.PoitouTateDuality) (hF : LocalFinitenessK) (hT : LocalTateDualityK)
    (l : ℕ) [Fact l.Prime] (L₀ : Type) [Field L₀] [NumberField L₀] (R : ℕ) (ht : UpperTheory.V.Tower.IsTower l L₀ R) :
    UpperTheory.V.Win.ABound l R L₀ := by
  obtain ⟨γ, h₁, h₂, h₃⟩ := UpperTheory.V.PropA.genLevel l L₀ ht.mu
  exact UpperTheory.V.PropA.aBound_of_descends hP hF hT ht h₂ h₃ (UpperTheory.V.PropA.descends l L₀ ht.mu γ h₁)
end UpperTheory.V.PropA
