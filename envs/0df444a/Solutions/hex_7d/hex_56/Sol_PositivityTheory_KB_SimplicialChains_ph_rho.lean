-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.ph_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:41:11.162951+00:00
-- url     : https://prove2.me/submissions/1fa7674c-bb2a-4ac1-81c7-56914368f537

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_d4.hex_8b.Thm_PositivityTheory_KB_SimplicialChains_eq_of_single
import Theorems.hex_aa.hex_1e.Thm_PositivityTheory_KB_SimplicialChains_chMap_single
import Theorems.hex_27.hex_02.Thm_PositivityTheory_KB_SimplicialChains_ph_single
import Theorems.hex_ae.hex_8d.Thm_PositivityTheory_KB_SimplicialChains_icmap_single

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
theorem _root_.solution (a : G) (n : ℕ) (c : HC G (n + 1)) :
    ph n (rho a (n + 1) c) = icmap (MulAut.conj a⁻¹).toMonoidHom n (ph n c) := by
  refine eq_of_single (ph n ∘ₗ rho a (n + 1)) (icmap (MulAut.conj a⁻¹).toMonoidHom n ∘ₗ ph n)
    (fun t => ?_) c
  simp only [LinearMap.comp_apply, rho, chMap_single, ph_single, icmap_single]
  congr 1
  funext i
  simp [rat, mul_assoc]
end PositivityTheory.KB.SimplicialChains
