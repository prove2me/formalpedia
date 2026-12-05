-- Prove2me | solution 1 for GlobalTheory.CjInv.lt_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:34:32.699925+00:00
-- url     : https://prove2.me/submissions/ba25bff5-fa4b-49db-b8fd-80354523bffd

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_c2.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugationInvolutiveValuationPreserving
import Theorems.hex_bb.hex_f9.Thm_GlobalTheory_CjInv_valuation_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open Topology ValuativeRel
open GlobalTheory GlobalTheory.CjInv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {w : Pl E}
theorem solution (x : w.adicCompletion E) : valuation (w.adicCompletion E) x < 1 ↔ Valued.v x < 1 := by
  simp only [← not_le]
  exact not_congr valuation_equiv.one_le_iff_one_le
