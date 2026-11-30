-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.hbd_chMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:33:30.202322+00:00
-- url     : https://prove2.me/submissions/c8b84512-e5f5-44ae-86dc-5440988d88c2

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_d4.hex_8b.Thm_PositivityTheory_KB_SimplicialChains_eq_of_single
import Theorems.hex_2b.hex_2d.Thm_PositivityTheory_KB_SimplicialChains_hbd_single
import Theorems.hex_aa.hex_1e.Thm_PositivityTheory_KB_SimplicialChains_chMap_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {X Y Z : Type}
namespace PositivityTheory.KB.SimplicialChains
theorem _root_.solution (f : X → Y) (n : ℕ) (c : HC X (n + 1)) :
    hbd Y n (chMap f (n + 1) c) = chMap f n (hbd X n c) := by
  refine eq_of_single (hbd Y n ∘ₗ chMap f (n + 1)) (chMap f n ∘ₗ hbd X n) (fun t => ?_) c
  simp only [LinearMap.comp_apply, chMap_single, hbd_single, map_sum, map_smul]
  rfl
end PositivityTheory.KB.SimplicialChains
