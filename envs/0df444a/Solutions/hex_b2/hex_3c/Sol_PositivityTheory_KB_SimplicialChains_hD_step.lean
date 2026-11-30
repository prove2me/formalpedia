-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.hD_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:53:36.784127+00:00
-- url     : https://prove2.me/submissions/20e1aa6c-7b69-4718-9054-f219796f0aba

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_d4.hex_8b.Thm_PositivityTheory_KB_SimplicialChains_eq_of_single
import Theorems.hex_6a.hex_71.Thm_PositivityTheory_KB_SimplicialChains_hbd_cone_succ
import Theorems.hex_f3.hex_f3.Thm_PositivityTheory_KB_SimplicialChains_hD_single
import Theorems.hex_69.hex_dd.Thm_PositivityTheory_KB_SimplicialChains_hbd_rho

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
theorem _root_.solution (a : G) (n : ℕ)
    (h : ∀ c : HC G (n + 1), hbd G n (hD a n (hbd G n c)) = hbd G n c - rho a n (hbd G n c))
    (c : HC G (n + 1)) :
    hbd G (n + 1) (hD a (n + 1) c) + hD a n (hbd G n c) = c - rho a (n + 1) c := by
  refine eq_of_single (hbd G (n + 1) ∘ₗ hD a (n + 1) + hD a n ∘ₗ hbd G n)
    (LinearMap.id - rho a (n + 1)) (fun t => ?_) c
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [hD_single, hbd_cone_succ, map_sub (hbd G n), map_sub (hbd G n), h, hbd_rho, sub_self, map_zero]
  abel
end PositivityTheory.KB.SimplicialChains
