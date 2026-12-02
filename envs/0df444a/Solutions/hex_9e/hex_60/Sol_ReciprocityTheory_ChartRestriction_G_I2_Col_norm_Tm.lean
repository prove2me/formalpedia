-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.norm_Tm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:59:29.377969+00:00
-- url     : https://prove2.me/submissions/b19746ef-2212-429f-b2f1-45c580eb8dc6

import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_f6.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DifferentiableZeroModeLiftOf
import Theorems.hex_4c.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_re_S
import Theorems.hex_86.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_self_re
import Theorems.hex_49.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_sub_l
import Theorems.hex_60.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_sub_r
import Theorems.hex_ba.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_swap
import Theorems.hex_95.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_hK_of
import Theorems.hex_c5.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_norm_wmap
import Theorems.hex_88.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_I2_Hf_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (q : ℕ) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
include hI
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (γ : X.L) (v : Vsp X.dim) :
    ‖Tm X I q β γ v‖ = Real.exp (q * Real.pi * ‖v‖ ^ 2 / 2) *
      Real.exp (-(q * Real.pi) * ‖uc (IR I) (v - γ)‖ ^ 2) *
        (‖β (wmap (IR I) (v - γ))‖ * Real.exp (-(q * Real.pi) * ‖wmap (IR I) (v - γ)‖ ^ 2 / 2)) := by
  have hK := hK_of hI
  have he : ‖(X.eps (γ : Vsp X.dim) : ℂ)‖ = 1 := by
    rcases X.eps_pm _ γ.2 with h | h <;> simp [h]
  simp only [Tm, Uh, Uq, F0, norm_mul, norm_pow, he, one_pow, one_mul, Complex.norm_exp]
  set w := v - (γ : Vsp X.dim) with hw
  have h1 : (Hf v (γ : Vsp X.dim)).re = (‖v‖ ^ 2 + ‖(γ : Vsp X.dim)‖ ^ 2 - ‖w‖ ^ 2) / 2 := by
    have := Hf_self_re w
    rw [hw, Hf_sub_l, Hf_sub_r, Hf_sub_r, Complex.sub_re, Complex.sub_re, Complex.sub_re,
      Hf_self_re, Hf_self_re, Hf_swap v (γ : Vsp X.dim), Complex.conj_re] at this
    rw [← hw] at this
    linarith
  have h2 := re_S hK w
  rw [norm_wmap hK]
  have hre1 : (q * Real.pi * Hf v (γ : Vsp X.dim) - q * Real.pi * Hf (γ : Vsp X.dim) γ / 2 : ℂ).re =
      q * Real.pi * (Hf v (γ : Vsp X.dim)).re - q * Real.pi * ‖(γ : Vsp X.dim)‖ ^ 2 / 2 := by
    simp [Complex.mul_re, Hf_self_re]
  have hre2 : ((q * Real.pi / 2 : ℂ) * S (IR I) w).re = q * Real.pi / 2 * (S (IR I) w).re := by
    simp [Complex.mul_re]
  rw [hre1, hre2, h1, h2]
  rw [← mul_assoc, ← Real.exp_add, mul_comm (‖β _‖), ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring
end ReciprocityTheory.ChartRestriction.G.I2.Col
