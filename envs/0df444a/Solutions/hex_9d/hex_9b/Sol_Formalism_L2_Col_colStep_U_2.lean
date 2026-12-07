-- Prove2me | solution 2 for Formalism.L2.Col.colStep_U
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:34:06.124156+00:00
-- url     : https://prove2.me/submissions/e00774d0-f115-4aef-8ea2-f8864499d134

import Definitions.hex_3c.hex_63.Def_Formalism_LocalToGlobal_Columns_RecLevelAsm
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP)
open Formalism.BasicNotions (Ranks)
variable {X : Fields} {Pr : Primes X} {R : Ranks}
theorem solution (hc : Formalism.BasicNotions.CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (Ch : Chars X Pr R.m) (σ₀ : X.K →+* ℂ) (u : Pr.Word) (j : ℕ) :
    (colStep hc hX hPr Ch σ₀ u j).U = colU hc Ch u j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
