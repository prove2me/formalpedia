-- Prove2me | solution 2 for GlobalTheory.EZ.TotSq.bop_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:34.257642+00:00
-- url     : https://prove2.me/submissions/71e18122-4d1e-4b57-8109-7f64b1982e0f

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_60.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DTCompDT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.TotSq
theorem solution (n m : ℕ) : bop (𝟙 (SimplexCategory.mk n)) (𝟙 (SimplexCategory.mk m)) = 𝟙 (bo n m) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
