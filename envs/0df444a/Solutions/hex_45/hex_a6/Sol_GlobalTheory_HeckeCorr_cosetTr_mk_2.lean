-- Prove2me | solution 2 for GlobalTheory.HeckeCorr.cosetTr_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:21:05.22686+00:00
-- url     : https://prove2.me/submissions/6a19b896-4b45-4a71-b143-4646e5913e84

import Mathlib
import Definitions.hex_97.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjMemOfMemHeckeLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HeckeCorr
variable {Gf : Type*} [Group Gf]
theorem solution (U' U : Subgroup Gf) (g : Gf) (h : ∀ u ∈ U', g⁻¹ * u * g ∈ U) (x : Gf) :
    cosetTr U' U g h (x : Gf ⧸ U') = ((x * g : Gf) : Gf ⧸ U) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
