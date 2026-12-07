-- Prove2me | solution 2 for ReciprocityTheory.PGsh.Up.prod_fder
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:28:03.854405+00:00
-- url     : https://prove2.me/submissions/e67cc541-6ace-4307-91b5-3c3cdc924e77

import Definitions.hex_bd.hex_13.Def_ReciprocityTheory_DualLattices_ColengthSqBlockVandermonde
import Definitions.hex_da.hex_6f.Def_ReciprocityTheory_DualLattices_ExistsUnitMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
open ReciprocityTheory.PGsh.L2
variable {C : Type} [Field C] {v : Valuation C NNReal}
theorem solution {n : ℕ} (a : Fin n → C) : ∏ τ, fder a τ = discr a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
