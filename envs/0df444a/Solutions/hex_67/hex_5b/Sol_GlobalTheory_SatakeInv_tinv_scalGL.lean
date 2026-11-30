-- Prove2me | solution 1 for GlobalTheory.SatakeInv.tinv_scalGL
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T03:08:11.683632+00:00
-- url     : https://prove2.me/submissions/218beedc-26d1-4f08-9626-4ffa57c46efe

import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GlobalTheory.SatakeInv Matrix
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatakeInv
open Matrix
variable {K : Type} [Field K] {r : ℕ}
theorem _root_.solution (c : Kˣ) : tinv (scalGL c : GL (Fin r) K) = scalGL c⁻¹  := by
  apply Units.ext
  show (((scalGL c : GL (Fin r) K)⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K)ᵀ = Matrix.scalar (Fin r) ((c⁻¹ : Kˣ) : K)
  have e : (scalGL c : GL (Fin r) K)⁻¹ = scalGL c⁻¹ := by
    unfold scalGL; rw [map_inv]
  rw [e]
  show (Matrix.scalar (Fin r) ((c⁻¹ : Kˣ) : K))ᵀ = _
  rw [Matrix.scalar_apply, Matrix.diagonal_transpose]

