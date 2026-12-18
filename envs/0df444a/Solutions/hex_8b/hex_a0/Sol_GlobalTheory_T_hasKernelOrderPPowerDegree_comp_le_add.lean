-- Prove2me | solution 1 for GlobalTheory.T.hasKernelOrderPPowerDegree_comp_le_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T02:44:02.42349+00:00
-- url     : https://prove2.me/submissions/5e81cbd5-d1ce-4825-bc13-c1c19036b587

import Mathlib
import Definitions.hex_f4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasKernelOrderPPowerDegreeCompLeAdd
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_96.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasKernelOrderPPowerDegreeCompLeAddStatement
import Theorems.hex_c7.hex_77.Thm_GlobalTheory_Dieu_hasLogDeg_comp_le
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (G H K : PDivGroup p k) (f : G ⟶ H) (g : H ⟶ K) (a b c : ℕ), HasLogDeg f a → HasLogDeg g b → HasLogDeg (f ≫ g) c → c ≤ a + b := by
  first | exact @GlobalTheory.Dieu.hasLogDeg_comp_le | exact GlobalTheory.Dieu.hasLogDeg_comp_le | (intros; apply GlobalTheory.Dieu.hasLogDeg_comp_le <;> assumption)
end _root_.GlobalTheory.T
