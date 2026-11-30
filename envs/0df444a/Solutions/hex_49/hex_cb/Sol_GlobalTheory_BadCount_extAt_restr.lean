-- Prove2me | solution 1 for GlobalTheory.BadCount.extAt_restr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:49:09.297741+00:00
-- url     : https://prove2.me/submissions/88ef04ef-8021-4edc-9436-26b14ad21e40

import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMulLeftIdempotentGroupAlgebra
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriSubOnePow
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffOneRealOfIdem
import Theorems.hex_94.hex_02.Thm_GlobalTheory_BadCount_extAt_apply
import Theorems.hex_36.hex_05.Thm_GlobalTheory_BadCount_extAt_apply_ne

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
variable (D : D7)
namespace GlobalTheory.BadCount
theorem _root_.solution (k : Fin 2) (y : G0g D.nd) (hy : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), kv.1 ≠ k → y kv = 1) :
    extAt D k (fun v => y ⟨k, v⟩) = y := by
  funext ⟨k', v⟩
  by_cases h : k' = k
  · subst h
    exact extAt_apply D _ _ v
  · rw [extAt_apply_ne D k _ _ h, hy ⟨k', v⟩ h]
end GlobalTheory.BadCount
