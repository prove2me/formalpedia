-- Prove2me | solution 2 for GlobalTheory.ColClassNumber.classNumber_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:11:42.586347+00:00
-- url     : https://prove2.me/submissions/890abd6c-5bf1-46a6-bc2a-936b431ea679

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_dd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MassSelfDualLatticeFirstSpaceEq
import Definitions.hex_4a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticeOverColumnBaseLatticeStatement
import Definitions.hex_3a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabiliserSelfDualLatticeLevelIndexFormulaStatement
import Definitions.hex_26.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassNumberAll
import Theorems.hex_32.hex_8a.Thm_GlobalTheory_ColClassNumber_classNumber_of_index
import Theorems.hex_b7.hex_ca.Thm_GlobalTheory_T_selfDualLattice_over_columnBaseLattice
import Theorems.hex_b6.hex_16.Thm_GlobalTheory_T_stabiliser_self_dual_lattice_level_index_formula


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
namespace GlobalTheory.ColClassNumber
theorem _root_.solution (D : D7) (Lv : LevelData D) : ClassNumberFormula₂ D Lv :=
  classNumber_of_index GlobalTheory.T.selfDualLattice_over_columnBaseLattice GlobalTheory.T.stabiliser_self_dual_lattice_level_index_formula D Lv
end GlobalTheory.ColClassNumber
