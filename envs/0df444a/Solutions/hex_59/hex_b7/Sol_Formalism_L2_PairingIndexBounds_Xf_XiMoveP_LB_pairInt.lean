-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.LB.pairInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:11:26.184072+00:00
-- url     : https://prove2.me/submissions/b507af5a-5ce9-49c5-bac5-3032a17a01c8

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_a7.hex_f9.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_fK_cjK
import Theorems.hex_4f.hex_42.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_locIntVec
import Theorems.hex_33.hex_52.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_int_of_coprime
import Theorems.hex_e0.hex_3c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_cv_smul
import Theorems.hex_ed.hex_6f.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_cvO
import Theorems.hex_0b.hex_ff.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_Hf_sum_right
import Theorems.hex_2d.hex_b6.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_im_natCast_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {La' : AddSubgroup (VC D N N')} {r : ℕ}
  {b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace LB
theorem _root_.solution (h : LB D cc δ p La' b) {ξ ξ' : Fin r → D.host.K}
    (hn : ∀ i j, Ip D lam (ξ i * cjK D (ξ' j))) {Np : ℕ} {k : ℤ}
    (hk : (p : ℝ) ^ Np * (Hf D (tor0 D cc δ) (cv D cc δ b ξ) (cv D cc δ b ξ')).im = k) :
    ∃ k' : ℤ, (Hf D (tor0 D cc δ) (cv D cc δ b ξ) (cv D cc δ b ξ')).im = k' := by
  obtain ⟨s, hs, u, hu⟩ := locIntVec D lam (fun ij : Fin r × Fin r => ξ ij.1 * cjK D (ξ' ij.2))
    (fun ij => hn ij.1 ij.2)
  have hterm : ∀ j, ∃ kj : ℤ, (s : ℝ) * (Hf D (tor0 D cc δ) (cv D cc δ b ξ)
      (fK D (ξ' j) • ee D cc δ b j)).im = kj := by
    intro j
    obtain ⟨kj, hkj⟩ := h.int _ (h.cvO (fun i => u (i, j))) _ (h.mem j)
    refine ⟨kj, ?_⟩
    rw [← hkj, ← im_natCast_mul, Hf_smul_right, ← fK_cjK, ← mul_assoc, ← Hf_smul_left]
    congr 2
    have : ∀ i, ((u (i, j) : 𝓞 D.host.K) : D.host.K) = ((s : D.host.K) * cjK D (ξ' j)) * ξ i := by
      intro i; rw [← hu (i, j)]; ring
    simp_rw [this]
    rw [cv_smul, map_mul, map_natCast]
  choose kj hkj using hterm
  refine int_of_coprime (p := p) hs (k1 := ∑ j, kj j) ?_ hk
  conv_lhs => rw [cv.eq_1 D cc δ b ξ']
  rw [Hf_sum_right, Complex.im_sum, Finset.mul_sum]
  push_cast
  exact Finset.sum_congr rfl fun j _ => hkj j
end LB
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
