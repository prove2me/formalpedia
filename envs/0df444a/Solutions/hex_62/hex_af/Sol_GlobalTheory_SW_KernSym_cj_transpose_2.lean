-- Prove2me | solution 2 for GlobalTheory.SW.KernSym.cj_transpose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:54.842289+00:00
-- url     : https://prove2.me/submissions/e28948fb-7b7f-4310-b143-3f4013a8fd35

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSym
noncomputable section
variable {r : ℕ}
local notation "Mat" => Matrix (Fin r) (Fin r) ℂ
theorem solution (M : Mat) : cj Mᵀ = (cj M)ᵀ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
