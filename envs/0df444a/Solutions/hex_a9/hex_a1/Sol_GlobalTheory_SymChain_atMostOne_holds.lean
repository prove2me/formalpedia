-- Prove2me | solution 1 for GlobalTheory.SymChain.atMostOne_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:18:06.693726+00:00
-- url     : https://prove2.me/submissions/15ec1741-e80f-4ac0-af0b-34d4c2139ba2

import Mathlib
import Definitions.hex_e9.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnesRepresent
import Definitions.hex_23.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainPatternIteratedStatement
import Definitions.hex_45.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainProjectedLevelOfPatternStatement
import Definitions.hex_2f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainOneCouplingCosetOfPatternStatement
import Definitions.hex_d4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainOneLatticeClassStatement
import Definitions.hex_c1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainSupportOneOfPatternStatement
import Definitions.hex_05.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneIndexOfOneClassOfSupportOneStatement
import Definitions.hex_ce.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AtMostOneHolds
import Theorems.hex_f5.hex_65.Thm_GlobalTheory_T_symData_oneIndex_of_oneClass_of_supportOne
import Theorems.hex_f1.hex_49.Thm_GlobalTheory_T_symmetricChain_oneCoupling_coset_of_pattern
import Theorems.hex_21.hex_27.Thm_GlobalTheory_T_symmetricChain_oneLatticeClass
import Theorems.hex_e7.hex_33.Thm_GlobalTheory_T_symmetricChain_projected_level_of_pattern
import Theorems.hex_d4.hex_bc.Thm_GlobalTheory_T_symmetricChain_supportOne_of_pattern
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_T_symmetricLevelChain_pattern_iterated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
open GlobalTheory GlobalTheory.SymChain
namespace GlobalTheory.SymChain
theorem _root_.solution : AtMostOne := by
  intro k _ _ _ _ _ _ ν hν s κ S t _ _
  have hpat : S.Pattern t := GlobalTheory.T.symmetricLevelChain_pattern_iterated k s κ S t
  have hclass : S.OneClass t ν := GlobalTheory.T.symmetricChain_oneLatticeClass k ν hν s κ S t
  have hsupp : S.SupportOne t := GlobalTheory.T.symmetricChain_supportOne_of_pattern k s κ S t hpat
  exact ⟨GlobalTheory.T.symData_oneIndex_of_oneClass_of_supportOne k ν hν s κ S t hclass hsupp, GlobalTheory.T.symmetricChain_projected_level_of_pattern k s κ S t hpat, GlobalTheory.T.symmetricChain_oneCoupling_coset_of_pattern k s κ S t hpat⟩
end GlobalTheory.SymChain
