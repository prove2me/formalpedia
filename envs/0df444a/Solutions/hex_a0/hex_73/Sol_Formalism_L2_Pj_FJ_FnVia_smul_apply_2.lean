-- Prove2me | solution 2 for Formalism.L2.Pj.FJ.FnVia.smul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:36:17.96938+00:00
-- url     : https://prove2.me/submissions/7dd9cdf4-a516-4d0f-8b48-0a5c6a46a3ba

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_19.hex_8a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntegrableOnIntegrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.L2.Pj.FJ
variable {K : Type} [Field K]
variable (σ : K →+* ℂ) (Ω : Type)
variable {σ Ω}
theorem solution (a : K) (f : FnVia σ Ω) (x : Ω) :
    (show Ω → ℂ from a • f) x = σ a * (show Ω → ℂ from f) x := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
