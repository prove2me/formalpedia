-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.norm_le_one_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:37:39.591154+00:00
-- url     : https://prove2.me/submissions/b314f8e1-99b2-43b6-b93b-0ed3fd23ae6f

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_7c.hex_91.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_pz_pos
import Theorems.hex_bf.hex_a1.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_normC_p_pow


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
theorem _root_.solution {x : ℂ_[p]} (h : ‖(p : ℂ_[p]) ^ n * x‖ ≤ (p : ℝ) ^ (-(n : ℤ))) : ‖x‖ ≤ 1 := by
  rw [norm_mul, normC_p_pow] at h
  have hpos := pz_pos (p := p) (-(n : ℤ))
  by_contra hlt
  push Not at hlt
  have : (p : ℝ) ^ (-(n : ℤ)) * 1 < (p : ℝ) ^ (-(n : ℤ)) * ‖x‖ := mul_lt_mul_of_pos_left hlt hpos
  linarith
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
