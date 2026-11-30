-- Prove2me | solution 1 for GlobalTheory.Cont.continues_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:02:10.350069+00:00
-- url     : https://prove2.me/submissions/aa268593-24bb-4610-91e2-5296f9a1623e

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Theorems.hex_17.hex_58.Thm_GlobalTheory_Cont_IsMerExt_subset_contDom
import Theorems.hex_c8.hex_e3.Thm_GlobalTheory_Cont_isMerExt_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cont
open Filter Topology Set GlobalTheory.ThetaInner
variable {σ τ : ℝ} {U U' : Set ℂ} {h h' H H' : ℂ → ℂ} {s s₀ c c' : ℂ} {n : ℤ} {k : ℕ}
namespace GlobalTheory.Cont
theorem _root_.solution (a : AnalyticOnNhd ℂ h (rightOf σ)) : Continues h ↔ contDom h = univ := by
  constructor
  · rintro ⟨H, hH⟩
    exact eq_univ_of_univ_subset hH.subset_contDom
  · intro e
    refine ⟨cont h, ?_⟩
    rw [← e]
    exact isMerExt_cont a
end GlobalTheory.Cont
