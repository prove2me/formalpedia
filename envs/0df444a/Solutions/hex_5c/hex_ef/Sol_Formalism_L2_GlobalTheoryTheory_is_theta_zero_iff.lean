-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.is_theta_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:21:48.969566+00:00
-- url     : https://prove2.me/submissions/f8889e5c-bfd4-4e50-bd1d-ec2481fa1ecd

import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions NumberField
theorem _root_.solution (d : ℕ) (Λ : AddSubgroup ℂ) (G : ℂ → ℂ) : GL3Theta.IsTheta0 d Λ G ↔ IsTheta0 d Λ G  := by
  unfold GL3Theta.IsTheta0 IsTheta0
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  refine forall₂_congr (fun x hx => forall_congr' (fun z => ?_))
  have e1 : GL3Theta.al1 d Λ x = al1 d Λ x := rfl
  have e2 : TaylorLogMetric.U1 Λ x G z = U1 Λ x G z := by
    simp only [TaylorLogMetric.U1, U1, H1]
    congr 2
    ring
  rw [e1, e2]

