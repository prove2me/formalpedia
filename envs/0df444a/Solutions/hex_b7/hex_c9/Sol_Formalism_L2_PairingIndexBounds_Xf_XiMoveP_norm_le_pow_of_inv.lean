-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.norm_le_pow_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:36:15.360142+00:00
-- url     : https://prove2.me/submissions/b5889fec-00e6-4f81-ac1b-54b536c4b6a5

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_7c.hex_91.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_pz_pos
import Theorems.hex_bf.hex_a1.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_normC_p_pow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
variable {N N' : ℕ}
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {p : ℕ} [hp : Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
  {La₁ La : AddSubgroup (VC D N N')} {r : ℕ} {b₁ b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
  {c d : Fin r → Fin r → D.host.K} {n : ℕ} {ε : 𝓞 D.host.K} {Φ : LocallyConstant (Fin r → ℤ_[p]) ℂ} {Np : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution {x : ℂ_[p]} (h : ‖((p : ℂ_[p]) ^ n)⁻¹ * x‖ ≤ 1) : ‖x‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [norm_mul, norm_inv, normC_p_pow] at h
  have hpos := pz_pos (p := p) (-(n : ℤ))
  calc ‖x‖ = (p : ℝ) ^ (-(n : ℤ)) * (((p : ℝ) ^ (-(n : ℤ)))⁻¹ * ‖x‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    _ ≤ (p : ℝ) ^ (-(n : ℤ)) * 1 := mul_le_mul_of_nonneg_left h hpos.le
    _ = _ := mul_one _
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
