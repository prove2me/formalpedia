-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.hbd_cone_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:38:07.427943+00:00
-- url     : https://prove2.me/submissions/b73237a0-5f9c-4523-abf6-3ed4de28f94e

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_d4.hex_8b.Thm_PositivityTheory_KB_SimplicialChains_eq_of_single
import Theorems.hex_2b.hex_2d.Thm_PositivityTheory_KB_SimplicialChains_hbd_single
import Theorems.hex_e8.hex_e0.Thm_PositivityTheory_KB_SimplicialChains_cone_single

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
theorem _root_.solution (a : X) (c : HC X 0) : hbd X 0 (cone a 0 c) = c := by
  refine eq_of_single (hbd X 0 ∘ₗ cone a 0) LinearMap.id (fun t => ?_) c
  simp only [LinearMap.comp_apply, cone_single, hbd_single, LinearMap.id_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, pow_zero, one_smul]
  congr 1
end PositivityTheory.KB.SimplicialChains
