-- Prove2me | solution 1 for GlobalTheory.SymChain.allPositions_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:36:07.928543+00:00
-- url     : https://prove2.me/submissions/d55623f3-a979-4882-abc3-6f13f02c49c6

import Mathlib
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_23.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainPatternIteratedStatement
import Definitions.hex_c4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainSupportAtOfPatternStatement
import Definitions.hex_8b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainClassAtEveryPositionStatement
import Definitions.hex_d0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainOneIndexAtOfClassSupportStatement
import Definitions.hex_50.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainUnfoldedPositionExchangeStatement
import Definitions.hex_13.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AllPositionsHolds
import Theorems.hex_ed.hex_63.Thm_GlobalTheory_T_symmetricLevelChain_classAt_every_position
import Theorems.hex_44.hex_6e.Thm_GlobalTheory_T_symmetricLevelChain_oneIndexAt_of_class_support
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_T_symmetricLevelChain_pattern_iterated
import Theorems.hex_7b.hex_6c.Thm_GlobalTheory_T_symmetricLevelChain_supportAt_of_pattern
import Theorems.hex_31.hex_3b.Thm_GlobalTheory_T_symmetricLevelChain_unfolded_position_exchange
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
theorem solution : AllPositions := by
  intro k _ _ _ _ _ _ ν hν s κ S t _ _
  have hpat : S.Pattern t := GlobalTheory.T.symmetricLevelChain_pattern_iterated k s κ S t
  have hsupp : S.SupportAt t := GlobalTheory.T.symmetricLevelChain_supportAt_of_pattern k s κ S t hpat
  have hclass : S.ClassAt t ν := GlobalTheory.T.symmetricLevelChain_classAt_every_position k ν hν s κ S t
  exact ⟨GlobalTheory.T.symmetricLevelChain_oneIndexAt_of_class_support k ν hν s κ S t hclass hsupp, GlobalTheory.T.symmetricLevelChain_unfolded_position_exchange k ν hν s κ S t hpat⟩
