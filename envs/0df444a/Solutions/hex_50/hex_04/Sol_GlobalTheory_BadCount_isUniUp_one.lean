-- Prove2me | solution 1 for GlobalTheory.BadCount.isUniUp_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:53:23.827238+00:00
-- url     : https://prove2.me/submissions/119b1f33-e068-4f50-90ca-904b12475c2e

import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMulLeftIdempotentGroupAlgebra
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriSubOnePow
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffOneRealOfIdem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
open GlobalTheory GlobalTheory.BadCount
namespace GlobalTheory.BadCount
theorem _root_.solution {A : Type} [Zero A] [One A] {N : ℕ} : IsUniUp (1 : Matrix (Fin N) (Fin N) A) := by
  intro a b
  refine ⟨fun h => Matrix.one_apply_ne (ne_of_gt h), fun h => h ▸ Matrix.one_apply_eq a⟩
end GlobalTheory.BadCount
