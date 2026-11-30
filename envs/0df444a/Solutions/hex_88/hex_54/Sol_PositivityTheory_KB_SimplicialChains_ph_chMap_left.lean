-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.ph_chMap_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:38:48.485525+00:00
-- url     : https://prove2.me/submissions/b6148474-31f9-417a-9c86-d6c1ca2f158c

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_d4.hex_8b.Thm_PositivityTheory_KB_SimplicialChains_eq_of_single
import Theorems.hex_aa.hex_1e.Thm_PositivityTheory_KB_SimplicialChains_chMap_single
import Theorems.hex_27.hex_02.Thm_PositivityTheory_KB_SimplicialChains_ph_single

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
variable {G : Type} [Group G]
namespace PositivityTheory.KB.SimplicialChains
theorem _root_.solution (g : G) (n : ℕ) (c : HC G (n + 1)) :
    ph n (chMap (g * ·) (n + 1) c) = ph n c := by
  refine eq_of_single (ph n ∘ₗ chMap (g * ·) (n + 1)) (ph n) (fun t => ?_) c
  simp only [LinearMap.comp_apply, chMap_single, ph_single]
  congr 1
  funext i
  simp [rat, mul_assoc]
end PositivityTheory.KB.SimplicialChains
