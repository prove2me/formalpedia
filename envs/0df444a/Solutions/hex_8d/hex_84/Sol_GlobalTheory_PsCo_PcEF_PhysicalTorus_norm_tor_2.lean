-- Prove2me | solution 2 for GlobalTheory.PsCo.PcEF.PhysicalTorus.norm_tor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:41:28.268385+00:00
-- url     : https://prove2.me/submissions/c3c2b97d-4dea-43a9-9ffe-1f6fe1ef1466

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_e5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointDetOnCompactTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Finset ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.PhysicalTorus
variable {n : ℕ}
theorem solution (θ : Fin n → ℝ) (a : Fin n) : ‖tor θ a‖ = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
