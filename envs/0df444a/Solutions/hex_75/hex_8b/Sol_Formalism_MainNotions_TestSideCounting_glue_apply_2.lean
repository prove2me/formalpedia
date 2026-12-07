-- Prove2me | solution 2 for Formalism.MainNotions.TestSideCounting.glue_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:41:00.979033+00:00
-- url     : https://prove2.me/submissions/3ba86160-db81-45d5-9229-eeb67a770805

import Definitions.hex_42.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DgFalseDiag
import Definitions.hex_56.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ThAllMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model (Nv)
theorem solution {n' k : ℕ} {d : Fin n' → ℕ} (a : ∀ s, Aset k (d s)) (s : Fin n') (c : Fin k) :
    glue a (s, c) = (a s).1 c := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
