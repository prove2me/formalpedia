-- Prove2me | solution 1 for GlobalTheory.LowestTypes.le_below_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:34:33.961747+00:00
-- url     : https://prove2.me/submissions/0b64c00c-6f20-4f49-b0fc-19ef1c98bf1b

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
import Theorems.hex_e4.hex_36.Thm_GlobalTheory_LowestTypes_below_all
import Theorems.hex_7c.hex_73.Thm_GlobalTheory_LowestTypes_below_le_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypes
namespace GlobalTheory.LowestTypes
theorem _root_.solution {l : List ℚ} {t : ℕ} {v : ℚ} (hs : l.Pairwise (· > ·))
    (h : ∀ e ∈ l, e ≤ -(((t : ℚ) + 1) / 2) ∧ ∃ k : ℤ, e = ((t : ℚ) + 1) / 2 + k) (hv : v ∈ l) :
    (l.length : ℚ) - below l v ≤ 1 - ((t : ℚ) + 1) / 2 - v := by
  have := below_le_add (hs.imp fun h => h.ne') (fun e he => (h e he).2)
    (v := 1 - ((t : ℚ) + 1) / 2) (h v hv).2 ⟨-t, by push_cast; ring⟩ (by linarith [(h v hv).1])
  rw [below_all fun e he => by linarith [(h e he).1]] at this
  linarith
end GlobalTheory.LowestTypes
