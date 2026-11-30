-- Prove2me | solution 1 for GlobalTheory.schur_orth_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:38:58.97245+00:00
-- url     : https://prove2.me/submissions/f1b351f4-4ffb-4d3f-99ab-dcc4709d1dad

import Mathlib
import Definitions.hex_48.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurIsotypicSplittingInnerProduct
import Theorems.hex_92.hex_36.Thm_GlobalTheory_schur_act_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Submodule
variable {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory
theorem _root_.solution (act : G →* Module.End ℂ H)
    (hact : ∀ g (x y : H), inner ℂ x y = 0 → inner ℂ (act g x) (act g y) = 0)
    (P : Submodule ℂ H) (hP : ∀ g, ∀ p ∈ P, act g p ∈ P) :
    ∀ g, ∀ e ∈ Pᗮ, act g e ∈ Pᗮ := by
  intro g e he
  rw [Submodule.mem_orthogonal] at he ⊢
  intro u hu
  have := hact g _ _ (he _ (hP g⁻¹ u hu))
  rwa [schur_act_inv] at this
end GlobalTheory
