-- Prove2me | solution 1 for GlobalTheory.T.imaginary_lattice_scaling_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:20:35.967363+00:00
-- url     : https://prove2.me/submissions/6fd3bf45-3a8e-4495-b18a-97f809451a12

import Mathlib
import Definitions.hex_97.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImaginaryLatticeScalingIndex
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_21.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImaginaryLatticeScalingIndexStatement
import Theorems.hex_aa.hex_6f.Thm_GlobalTheory_LieDisc_relIndex_mulLeft_imLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ), Unr E → 1 ≤ r → (AddSubgroup.map (AddMonoidHom.mulLeft (r : E)) (imLat E)).relIndex (imLat E) = r ^ fdeg E := by
  first | exact @GlobalTheory.LieDisc.relIndex_mulLeft_imLat | exact GlobalTheory.LieDisc.relIndex_mulLeft_imLat | (intros; apply GlobalTheory.LieDisc.relIndex_mulLeft_imLat <;> assumption)
end _root_.GlobalTheory.T
