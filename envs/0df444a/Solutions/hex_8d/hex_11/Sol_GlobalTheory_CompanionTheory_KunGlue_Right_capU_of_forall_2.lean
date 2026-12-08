-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.KunGlue.Right.capU_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:48:22.802984+00:00
-- url     : https://prove2.me/submissions/f0c980d6-9338-412c-b38c-63a6b615edfa

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeXD
import Definitions.hex_19.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethProductLocalCoordsStatement
import Definitions.hex_c1.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethMayerVietorisLeftStatement
import Definitions.hex_34.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethOfRestrictBijectiveStatement
import Definitions.hex_40.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethProductLocalGlobal
import Theorems.hex_68.hex_15.Thm_P2M_UpperTheory_Reformulated_B_Qn17_tensor_sub_right__20d7dad48d50

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct DirectSum GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.KunGlue
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunGlue GlobalTheory.CompanionTheory.KunGlue.Right
variable {K : Type} [Field K]
theorem solution {C : Type 1} [Category.{0} C] {ι : Type} [DecidableEq ι] (U : ι → ObjectProperty C)
    (Q : ObjectProperty C) (S : Finset ι) (hS : S.Nonempty) (h : ∀ T, Q T ↔ ∀ α ∈ S, U α T) : capU U S = Q := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold capU; first | tauto | simp_all | grind | aesop)
