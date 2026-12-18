-- Prove2me | solution 1 for P2M_GlobalTheory_T_range_rigOfOmega_le_range_rigExtMap_verschiebung__7a512f75e268
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:30:37.517817+00:00
-- url     : https://prove2.me/submissions/c8262a53-d34a-47c0-85f0-9c8245085b78

import Mathlib
import Definitions.hex_c3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeRigOfOmegaLeRangeRigExtMapVerschiebung
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_71.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeRigOfOmegaLeRangeRigExtMapVerschiebungStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_94.hex_75.Thm_GlobalTheory_PDivGroup_range_rigOfOmega_le_range_rigExtMap_verschiebung


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (h : (p : K) = 0) (G : PDivGroup p K), LinearMap.range (frobTwist h G).rigOfOmega ≤ LinearMap.range (rigExtMap (verschiebung h G)) := by
  first | exact @GlobalTheory.PDivGroup.range_rigOfOmega_le_range_rigExtMap_verschiebung | exact GlobalTheory.PDivGroup.range_rigOfOmega_le_range_rigExtMap_verschiebung | (intros; apply GlobalTheory.PDivGroup.range_rigOfOmega_le_range_rigExtMap_verschiebung <;> assumption)
end _root_.GlobalTheory.T
