-- Prove2me | solution 1 for GlobalTheory.CoefProjector.pi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:47:03.279091+00:00
-- url     : https://prove2.me/submissions/9049c657-e928-4b9c-985e-d144edeea6af

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_66.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolariseIntegral
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfSmulHaarEq
import Definitions.hex_7c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorEmbedding
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorOfIntegrableDiscreteSeriesCoefficient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial MeasureTheory GlobalTheory.FockTensor
noncomputable section
open GlobalTheory GlobalTheory.CoefProjector
variable {p q : ℕ} {T : GrpData p q}
namespace GlobalTheory.CoefProjector
theorem _root_.solution (πU : URep T) (g h : T.G) (x : πU.H) : πU.π (g * h) x = πU.π g (πU.π h x) := by
  rw [map_mul]; rfl
end GlobalTheory.CoefProjector
