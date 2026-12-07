-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.FResProof.primRes_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:51:23.878205+00:00
-- url     : https://prove2.me/submissions/767b67a8-74cd-4409-b2f1-f2f7d743bdd4

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_c8.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullSquare
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FResProof
theorem solution {q : ℕ} {U : Scheme.{0}} (ζ : Prim q Γ(U, ⊤)) : primRes (𝟙 U) ζ = ζ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
