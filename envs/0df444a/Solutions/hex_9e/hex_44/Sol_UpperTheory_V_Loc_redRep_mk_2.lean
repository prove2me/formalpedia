-- Prove2me | solution 2 for UpperTheory.V.Loc.redRep_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:42:31.311112+00:00
-- url     : https://prove2.me/submissions/bcdfab2d-a077-45be-a697-5c37911c03a2

import Mathlib
import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_7d.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open ReciprocityTheory.Gal
theorem solution {l : ℕ} [Fact l.Prime] {G X : Type} [Group G] [AddCommGroup X] [Module ℤ_[l] X]
    (ρ : Representation ℤ_[l] G X) (m : ℕ) (g : G) (x : X) :
    redRep ρ m g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
