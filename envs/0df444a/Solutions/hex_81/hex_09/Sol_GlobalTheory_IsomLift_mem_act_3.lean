-- Prove2me | solution 3 for GlobalTheory.IsomLift.mem_act
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:17:11.217295+00:00
-- url     : https://prove2.me/submissions/dd9ef71c-4d25-4156-bff2-7f4ac1af23bf

import Mathlib
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_a7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdelicUnitaryTranslateStandardLattice
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTautologicalMarking
import Definitions.hex_78.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftHermitianIsometryModLevelSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsomLift
open NumberField Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
omit [NumberField E] [IsCMField E]
theorem solution (g : Matrix (Fin n) (Fin n) E) (Λ : GenLat E n) (v' : Fin n → E) :
    v' ∈ (actLat g Λ).La ↔ ∃ v ∈ Λ.La, g.mulVec v = v' := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold actLat; try unfold g.mulVec; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
