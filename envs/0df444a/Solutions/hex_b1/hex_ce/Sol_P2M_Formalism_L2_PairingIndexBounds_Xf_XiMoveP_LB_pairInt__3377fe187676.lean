-- Prove2me | solution 1 for P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_pairInt__3377fe187676
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:19:52.375792+00:00
-- url     : https://prove2.me/submissions/04b577ad-d884-4c77-bd61-1a99f13758d9

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_59.hex_b7.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_pairInt
import Theorems.hex_ec.hex_ee.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_im_natCast_pow_mul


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
namespace LB
theorem _root_.solution (h : LB D cc δ p La b) (lam : Qbar →+* ℂ_[p]) {ξ ξ' : Fin r → D.host.K}
    (hn : ∀ i j, Ip D lam (ξ i * cjK D (ξ' j))) (h1 : PT p La (cv D cc δ b ξ)) (h2 : PT p La (cv D cc δ b ξ')) :
    cv D cc δ b ξ' ∈ imIntSub (tor0 D cc δ) (cv D cc δ b ξ) := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  obtain ⟨k, hk⟩ := h.int _ hk1 _ hk2
  refine h.pairInt lam hn (Np := k1 + k2) (k := k) ?_
  rw [← hk, Hf_smul_left, Hf_smul_right, map_pow, Complex.conj_natCast, im_natCast_pow_mul, im_natCast_pow_mul,
    pow_add, mul_assoc]
end LB
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
