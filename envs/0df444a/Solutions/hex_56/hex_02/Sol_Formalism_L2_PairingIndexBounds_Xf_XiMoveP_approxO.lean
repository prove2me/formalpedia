-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.approxO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:54:03.38479+00:00
-- url     : https://prove2.me/submissions/df4c496d-78de-40c5-b45a-0651f9f9998f

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_7d.hex_95.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_tK_apply
import Theorems.hex_20.hex_f4.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_tKc_apply
import Theorems.hex_5a.hex_14.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_idem_norm
import Theorems.hex_0b.hex_89.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_alg_step
import Theorems.hex_bf.hex_a1.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_normC_p_pow
import Theorems.hex_f3.hex_b1.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_norm_Lp_le_one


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
variable (D : D7) {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution {n : ℕ} {ε : 𝓞 D.host.K} (hId : IsIdem D lam (2 * n + 2) ε) (μ : 𝓞 D.host.K) :
    ∃ c0 : ℤ, ‖tKc D lam (μ : D.host.K) - c0‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  obtain ⟨c0, w, hw⟩ := alg_step D lam ε n hId μ
  obtain ⟨-, he, -⟩ := idem_norm D lam (by omega) hId
  refine ⟨c0, ?_⟩
  have h := congrArg (Lp D lam) hw
  rw [map_mul, map_add, map_mul, map_mul, map_intCast, map_pow, map_natCast] at h
  have h2 : tK D lam (ε : D.host.K) * (tKc D lam (μ : D.host.K) - c0) = (p : ℂ_[p]) ^ n * Lp D lam (oE D w) := by
    rw [tK_apply, tKc_apply]
    linear_combination h
  have h3 := congrArg norm h2
  rw [norm_mul, he, one_mul, norm_mul, normC_p_pow] at h3
  rw [h3]
  calc _ ≤ (p : ℝ) ^ (-(n : ℤ)) * 1 :=
        mul_le_mul_of_nonneg_left (norm_Lp_le_one D lam w) (by positivity)
    _ = _ := mul_one _
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
