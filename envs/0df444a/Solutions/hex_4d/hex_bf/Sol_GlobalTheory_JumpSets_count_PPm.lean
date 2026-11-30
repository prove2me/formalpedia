-- Prove2me | solution 1 for GlobalTheory.JumpSets.count_PPm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:48:26.959323+00:00
-- url     : https://prove2.me/submissions/391c15bd-9eff-47d8-9f4a-9b2127784c3b

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
import Theorems.hex_db.hex_e0.Thm_GlobalTheory_JumpSets_jp_nodup
import Theorems.hex_d1.hex_a9.Thm_GlobalTheory_JumpSets_jp_mem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
open Classical
namespace GlobalTheory.JumpSets
theorem _root_.solution {L : SizeData₂ D} {j : ℕ} {ρ : D.what₂.Tau} (hF : JFacts L j ρ) (q : ℚ) :
    (PPm D j ρ).count (q - sz D j ρ - c0 D) = if q ∈ Jp D j ρ then 1 else 0 := by
  rw [Multiset.count_eq_of_nodup (jp_nodup hF)]
  by_cases h : q ∈ Jp D j ρ
  · rw [if_pos ((jp_mem_iff hF q).2 h), if_pos h]
  · rw [if_neg (mt (jp_mem_iff hF q).1 h), if_neg h]
end GlobalTheory.JumpSets
