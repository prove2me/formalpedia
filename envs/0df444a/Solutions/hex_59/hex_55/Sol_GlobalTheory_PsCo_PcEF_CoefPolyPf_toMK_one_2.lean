-- Prove2me | solution 2 for GlobalTheory.PsCo.PcEF.CoefPolyPf.toMK_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:33:33.522504+00:00
-- url     : https://prove2.me/submissions/7e775510-afb0-41e9-8db9-fd7167c47608

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_a0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTransposeMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise Matrix
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1 (Mat Poly ev)
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.CoefPolyPf
variable {n : ℕ} {ε : Fin n → Bool}
theorem solution : toMK (1 : KG ε) = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
