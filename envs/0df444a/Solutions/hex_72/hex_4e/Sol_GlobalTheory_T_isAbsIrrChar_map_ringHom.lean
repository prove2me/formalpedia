-- Prove2me | solution 1 for GlobalTheory.T.isAbsIrrChar_map_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:08:43.144867+00:00
-- url     : https://prove2.me/submissions/c22ef1a5-aeaf-4333-8b91-83f683625718

import Mathlib
import Definitions.hex_d5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAbsIrrCharMapRingHom
import Mathlib
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_a6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAbsIrrCharMapRingHomStatement
import Theorems.hex_70.hex_d3.Thm_GlobalTheory_AbsIrrMap_isAbsIrrChar_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K K' G : Type} [Field K] [Field K'] [CharZero K] [CharZero K'] [Group G] [Fintype G] (φ : K →+* K') (χ : G → K), IsAbsIrrChar χ → IsAbsIrrChar (fun g => φ (χ g)) := by
  first | exact @GlobalTheory.AbsIrrMap.isAbsIrrChar_map | exact GlobalTheory.AbsIrrMap.isAbsIrrChar_map | (intros; apply GlobalTheory.AbsIrrMap.isAbsIrrChar_map <;> assumption)
end _root_.GlobalTheory.T
