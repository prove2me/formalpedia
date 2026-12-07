-- Prove2me | solution 2 for GlobalTheory.MaxCusp.mem_latZ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:31.368508+00:00
-- url     : https://prove2.me/submissions/943907f1-72d0-429f-a8ab-4757dcef38b1

import Mathlib
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ} (X : Data E r)
theorem solution {g : ℕ} {b : hermSub X.Ψ d} : b ∈ latZ X d g ↔ b.1 ∈ LZ X d g := by 
  exact Iff.rfl
