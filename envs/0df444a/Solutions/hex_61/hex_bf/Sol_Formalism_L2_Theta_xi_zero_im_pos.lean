-- Prove2me | solution 1 for Formalism.L2.Theta.xi_zero_im_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:36:30.170194+00:00
-- url     : https://prove2.me/submissions/8b70cc7f-895a-4c7c-8171-4f1b419297da

import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Theorems.hex_bf.hex_d1.Thm_Formalism_L2_Theta_tauE_sqrtMinusD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH
open Formalism Formalism.L2 Formalism.L2.Theta
namespace Formalism.L2.Theta
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) : 0 < (tauE D τ D.host.xi0).im := by
  have hN : (Ideal.absNorm D.host.ccK : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]; exact D.host.ccK_ne_bot
  have hNpos : (0 : ℝ) < Ideal.absNorm D.host.ccK := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hN)
  have hd : (0 : ℝ) < Real.sqrt D.host.d := Real.sqrt_pos.mpr (by exact_mod_cast D.host.hyp.2.1.pos)
  have hc0 := mul_pos hNpos hd
  unfold Formalism.BasicNotions.Host.xi0
  rw [map_div₀, map_neg, map_one, map_mul, map_natCast, tauE_sqrtMinusD]
  have hc : ((Ideal.absNorm D.host.ccK : ℕ) : ℂ) * (Complex.I * (Real.sqrt D.host.d : ℂ)) =
      Complex.I * (((Ideal.absNorm D.host.ccK : ℝ) * Real.sqrt D.host.d : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc, div_mul_eq_div_div, Complex.div_I, Complex.div_ofReal_im, neg_mul, one_mul, neg_neg,
    Complex.I_im]
  exact div_pos one_pos hc0
end Formalism.L2.Theta
