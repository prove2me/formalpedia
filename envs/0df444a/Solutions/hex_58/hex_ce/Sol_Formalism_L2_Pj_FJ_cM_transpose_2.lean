-- Prove2me | solution 2 for Formalism.L2.Pj.FJ.cM_transpose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:28.371229+00:00
-- url     : https://prove2.me/submissions/d1f1fe6b-fa21-4640-8b29-807d56fcb41c

import Definitions.hex_19.hex_8a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntegrableOnIntegrand
import Definitions.hex_14.hex_fb.Def_Formalism_LocalToGlobal_ProjectiveLattices_RdOrbIntOfLatZ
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
open ReciprocityTheory.ChartRestriction.G.FD NumberField Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.FJ
variable {r ρ : ℕ}
theorem solution {m n : Type} (A : Matrix m n ℂ) : cM Aᵀ = (cM A)ᵀ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
