-- Prove2me | solution 2 for Formalism.NG.IdempotentNormalFormsLenFacts.mk_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:01:08.238568+00:00
-- url     : https://prove2.me/submissions/578e5466-f090-442a-928d-d429780424d4

import Definitions.hex_0f.hex_d8.Def_Formalism_CharacterColumnKernels_Statement
import Definitions.hex_d6.hex_92.Def_Lemmata_SecondBlockLemmaA_Imports
import Definitions.hex_1e.hex_36.Def_Lemmata_AddValuationProducts_AddValProd
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module IsDiscreteValuationRing Matrix
noncomputable section
open Formalism Formalism.NG
open Formalism.NG.IdempotentNormalFormsLenFacts
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
theorem solution (y : FractionRing O) :
    (Submodule.Quotient.mk y : KO O) = 0 ↔ ∃ x : O, algebraMap O (FractionRing O) x = y := by 
  first | exact Iff.rfl | rfl | simp
