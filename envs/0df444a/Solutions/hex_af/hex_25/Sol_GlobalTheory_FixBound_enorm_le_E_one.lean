-- Prove2me | solution 1 for GlobalTheory.FixBound.enorm_le_E_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:22:06.632233+00:00
-- url     : https://prove2.me/submissions/81f6cbcd-09fe-4331-b9a5-97067502ce76

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatProductFormula
import Theorems.hex_58.hex_48.Thm_GlobalTheory_FixBound_enorm_nonneg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FixBound
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.FixBound
theorem _root_.solution (G : HTGroup p) (g : Gr G 1) :
    enorm ((g.1 : Matrix (Fin 1) (Fin 1) (Qr p 1)).map (algebraMap (Qr p 1) (PadicAlgCl p))) ≤ E G g :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => enorm_nonneg _)
end GlobalTheory.FixBound
