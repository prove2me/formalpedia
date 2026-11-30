-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.lm_iv_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:23:59.301234+00:00
-- url     : https://prove2.me/submissions/96c960df-8a7c-4118-8481-7ac21258b47e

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
theorem _root_.solution (γ : Gm L N) (x : Gp L N) : lm (iv (emb L N γ * x)) = lm (iv x) := by
  have h : iv (emb L N γ * x) =
      fun w => iv x w * ((γ⁻¹ : Gm L N) : Matrix (Fin N) (Fin N) (𝓞 L)).map (embO w) := by
    funext w
    rw [← emb_val]
    unfold iv
    simp only [Pi.mul_apply, map_inv]
    rw [_root_.mul_inv_rev, Units.val_mul, Pi.inv_apply]
  rw [h, lm_comp]
end PositivityTheory.KB.HeightDistance
