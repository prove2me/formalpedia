-- Prove2me | solution 1 for GlobalTheory.RankOneMatrix.R1cond_iff_colCond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:05:23.601488+00:00
-- url     : https://prove2.me/submissions/454330da-01b2-4c4d-98d4-774ae738ece8

import Mathlib
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_3b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemR1IffLocalHom
import Theorems.hex_70.hex_a0.Thm_GlobalTheory_RankOneMatrix_colCond_of_R1cond
import Theorems.hex_68.hex_a7.Thm_GlobalTheory_RankOneMatrix_R1cond_of_colCond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
noncomputable section
open GlobalTheory GlobalTheory.RankOneMatrix
variable {E : Type} [Field E] {M c : ℕ}
namespace GlobalTheory.RankOneMatrix
theorem _root_.solution (x : Sp E (M + c) ≃ₗ[E] Sp E (M + c)) : Loc.R1cond E M c x ↔ ColCond x :=
  ⟨colCond_of_R1cond, R1cond_of_colCond⟩
end GlobalTheory.RankOneMatrix
