-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.EtReduction.lcRes_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:01:03.420081+00:00
-- url     : https://prove2.me/submissions/b235cb98-d0a8-4267-bfc7-3658a15aa38b

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowDivPowSucc
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtReduction
variable {l : ℕ} [Fact l.Prime]
theorem solution {U : Scheme.{0}} (q : ℕ) (f : LocallyConstant U (ZMod q)) : lcRes q (𝟙 U) f = f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
