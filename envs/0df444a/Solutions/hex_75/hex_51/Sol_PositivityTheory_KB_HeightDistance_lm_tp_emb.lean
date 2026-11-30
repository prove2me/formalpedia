-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.lm_tp_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:29:29.716137+00:00
-- url     : https://prove2.me/submissions/cba799d4-89f3-4822-8373-745dc7f97f57

import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Definitions.hex_c3.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_ContinuousHt
import Theorems.hex_0c.hex_f2.Thm_PositivityTheory_KB_HeightDistance_emb_val
import Theorems.hex_1e.hex_d3.Thm_PositivityTheory_KB_HeightDistance_lm_comp
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.HeightDistance
theorem _root_.solution (γ : Gm L N) (x : Gp L N) : lm (tp (emb L N γ * x)) = lm (tp x) := by
  have h : tp (emb L N γ * x) =
      fun w => tp x w * ((gT γ : Gm L N) : Matrix (Fin N) (Fin N) (𝓞 L)).map (embO w) := by
    funext w
    unfold tp
    simp only [Pi.mul_apply, Units.val_mul, Matrix.transpose_mul, emb_val]
    rfl
  rw [h, lm_comp]
end PositivityTheory.KB.HeightDistance
