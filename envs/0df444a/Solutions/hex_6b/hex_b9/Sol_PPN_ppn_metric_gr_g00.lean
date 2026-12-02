-- Prove2me | solution 1 for PPN.ppn_metric_gr_g00
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-01T21:51:30.039174+00:00
-- url     : https://prove2.me/submissions/11570ff1-8144-4409-81c1-054f62a349e6

import Mathlib
import Definitions.hex_84.hex_68.Def_PPN

open PPN
/-!
Goal: the source's g00 component in Einstein gravity. With the GR parameters
"γ=β=β1=β2=β3=β4=Δ1=Δ2=1 and ζ=η=0" and hence all alpha-zeta parameters
zero ("γ=β=1 and α1=α2=α3=ζ1=ζ2=ζ3=ζ4=ξ=0"), the general PPN expression
"−1+2U−2βU²−2ξΦ_W+(2γ+2+α3+ζ1−2ξ)Φ₁+2(3γ−2β+1+β2+ξ)Φ₂+2(1+ζ3)Φ₃
+2(3γ+3ζ4−2ξ)Φ₄−(ζ1−2ξ)A−(α1−α2−α3)w²U−α2w_iw_jU^ij+(2α3−α1)w_iV_i"
collapses to the standard GR post-Newtonian form
g00 = −1 + 2U − 2U² + 4Φ₁ + 6Φ₂ + 2Φ₃ + 6Φ₄.
-/

/-- The beta-delta field values of the GR parameters that appear directly in
the g00 formula. -/
lemma grPPN_gamma_one : PPN.grPPN.gamma = 1 := by simp [PPN.grPPN]
lemma grPPN_beta_one : PPN.grPPN.beta = 1 := by simp [PPN.grPPN]
lemma grPPN_beta2_one : PPN.grPPN.beta2 = 1 := by simp [PPN.grPPN]

/-- The derived alpha-zeta parameters vanish at the GR parameters. -/
lemma grPPN_alpha1_zero : PPN.alpha1 PPN.grPPN = 0 := by simp [PPN.alpha1, PPN.grPPN]; norm_num
lemma grPPN_alpha2_zero : PPN.alpha2 PPN.grPPN = 0 := by simp [PPN.alpha2, PPN.grPPN]
lemma grPPN_alpha3_zero : PPN.alpha3 PPN.grPPN = 0 := by simp [PPN.alpha3, PPN.grPPN]; norm_num
lemma grPPN_zeta1_zero : PPN.zeta1 PPN.grPPN = 0 := by simp [PPN.zeta1, PPN.grPPN]
lemma grPPN_zeta3_zero : PPN.zeta3 PPN.grPPN = 0 := by simp [PPN.zeta3, PPN.grPPN]
lemma grPPN_zeta4_zero : PPN.zeta4 PPN.grPPN = 0 := by simp [PPN.zeta4, PPN.grPPN]

namespace P2MHole01_415be01a
theorem solution : xi grPPN = (0 : ℝ) := by
  simp [xi, alpha1, alpha2, zeta1, zeta2, grPPN]
  norm_num
end P2MHole01_415be01a

-- riskiest: xi is defined by the division `(3*eta - 12*beta + 3*gamma + 9
-- + 3*alpha1 - 2*alpha2 + 2*zeta1 + zeta2) / 10`; the numerator vanishes at
-- grPPN because eta = 0, beta = gamma = 1 and alpha1 = alpha2 = zeta1 =
-- zeta2 = 0 (zeta2 = 2*beta + 2*beta2 - 3*gamma - 1 = 0).
lemma grPPN_xi_zero : PPN.xi PPN.grPPN = 0 := by
  (first | exact P2MHole01_415be01a.solution | (apply P2MHole01_415be01a.solution <;> assumption))

theorem solution (Φ : PPN.PPNPotentials) :
    PPN.g00 PPN.grPPN Φ
      = -1 + 2 * Φ.U - 2 * Φ.U ^ 2 + 4 * Φ.Phi1 + 6 * Φ.Phi2
        + 2 * Φ.Phi3 + 6 * Φ.Phi4 := by
  simp only [PPN.g00]
  rw [grPPN_gamma_one, grPPN_beta_one, grPPN_beta2_one,
      grPPN_alpha1_zero, grPPN_alpha2_zero, grPPN_alpha3_zero,
      grPPN_zeta1_zero, grPPN_zeta3_zero, grPPN_zeta4_zero,
      grPPN_xi_zero]
  ring
