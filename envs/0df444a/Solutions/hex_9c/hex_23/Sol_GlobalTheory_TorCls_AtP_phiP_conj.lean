-- Prove2me | solution 1 for GlobalTheory.TorCls.AtP.phiP_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:27:35.080349+00:00
-- url     : https://prove2.me/submissions/192416aa-7a6b-4c26-906d-b1387aeb9490

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_65.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.AtP
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.TorCls.AtP
theorem _root_.solution (G : HTGroup p) (X : (ℚ_[p] ⊗[ℚ] G.C)ˣ) (z : (ℚ_[p] ⊗[ℚ] G.C)ˣ × ℚ_[p]ˣ) :
    phiP G (X * z.1 * X⁻¹, z.2) = conjW G X (phiP G z) := by
  refine Prod.ext rfl (funext fun w => ?_)
  show Units.map ((G.locW w).toRingHom.toMonoidHom) (X * z.1 * X⁻¹) =
    Units.map ((G.locW w).toRingHom.toMonoidHom) X * Units.map ((G.locW w).toRingHom.toMonoidHom) z.1 *
      (Units.map ((G.locW w).toRingHom.toMonoidHom) X)⁻¹
  rw [map_mul, map_mul, map_inv]
end GlobalTheory.TorCls.AtP
