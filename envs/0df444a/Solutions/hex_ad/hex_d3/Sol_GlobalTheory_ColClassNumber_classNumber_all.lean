-- Prove2me | solution 1 for GlobalTheory.ColClassNumber.classNumber_all
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:30:10.585921+00:00
-- url     : https://prove2.me/submissions/80600502-5975-4fcf-8e73-0ed07ba42e68

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_dd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MassSelfDualLatticeFirstSpaceEq
import Definitions.hex_4a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticeOverColumnBaseLatticeStatement
import Definitions.hex_3a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabiliserSelfDualLatticeLevelIndexFormulaStatement
import Definitions.hex_26.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassNumberAll
import Theorems.hex_32.hex_8a.Thm_GlobalTheory_ColClassNumber_classNumber_of_index
import Theorems.hex_d2.hex_ce.Thm_GlobalTheory_LevelIndex_selfDualLatticeIndex_stabiliserLevelIndexFormula
import Theorems.hex_b7.hex_ca.Thm_GlobalTheory_T_selfDualLattice_over_columnBaseLattice
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.stabiliser_self_dual_lattice_level_index_formula : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeIndex.StabiliserLevelIndexFormula := by
  first | exact @GlobalTheory.LevelIndex.selfDualLatticeIndex_stabiliserLevelIndexFormula | exact GlobalTheory.LevelIndex.selfDualLatticeIndex_stabiliserLevelIndexFormula | (intros; apply GlobalTheory.LevelIndex.selfDualLatticeIndex_stabiliserLevelIndexFormula <;> assumption)
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ColClassNumber
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice
theorem solution (D : D7) (Lv : LevelData D) : ClassNumberFormula₂ D Lv := by
  exact classNumber_of_index GlobalTheory.T.selfDualLattice_over_columnBaseLattice GlobalTheory.T.stabiliser_self_dual_lattice_level_index_formula D Lv
