-- Prove2me | solution 1 for GlobalTheory.LowestTypes.pairwise_map_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:34:35.004381+00:00
-- url     : https://prove2.me/submissions/07e354f2-8cd3-4126-974a-38153b877d09

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
import Theorems.hex_f9.hex_69.Thm_GlobalTheory_LowestTypes_below_mono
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
theorem _root_.solution {l m : List ℚ} {θ : ℚ} (hs : l.Pairwise (· > ·))
    (h : ∀ e ∈ l, ∃ k : ℤ, e = θ + k) (c : ℚ) :
    (l.map fun v => v + below m v - below l v + c).Pairwise (· ≥ ·) := by
  rw [List.pairwise_map]
  refine hs.imp_of_mem fun {u v} hu hv huv => ?_
  have h1 := below_le_add (hs.imp fun h => h.ne') h (h v hv) (h u hu) huv.le
  have h2 := below_mono m huv.le
  show v + below m v - below l v + c ≤ u + below m u - below l u + c
  linarith
end GlobalTheory.LowestTypes
