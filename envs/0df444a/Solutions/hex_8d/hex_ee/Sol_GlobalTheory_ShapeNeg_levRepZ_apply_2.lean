-- Prove2me | solution 2 for GlobalTheory.ShapeNeg.levRepZ_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:39:59.175683+00:00
-- url     : https://prove2.me/submissions/9f8a6581-05b6-43e4-bc5a-e54947331759

import Mathlib
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShapeNeg
variable {O : Type} [CommRing O] (M : Type) [AddCommGroup M] [Module O M]
variable {M}
variable {G : Type} [Group G]
theorem solution (p r : ℕ) [NeZero (p ^ r)] {c : O} (h : ((p : O) ^ r) ∈ Ideal.span {c})
    (ρ : Representation O G M) (g : G) (x : Lev M c) :
    levRepZ p r h ρ g x = levRep ρ c g x := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
