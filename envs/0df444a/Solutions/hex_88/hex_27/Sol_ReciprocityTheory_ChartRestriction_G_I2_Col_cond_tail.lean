-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.cond_tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:36:57.962628+00:00
-- url     : https://prove2.me/submissions/4ab74c6e-18b6-4ed7-b4e0-4ef05aceb78a

import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_f6.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DifferentiableZeroModeLiftOf
import Theorems.hex_cd.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_cutoff_pos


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
theorem _root_.solution (a : ℝ) (ha : 1 / 2 ≤ a) : (dK (IR I) : ℝ) + 1 ≤ a * P.q * b0 (E := E) P.q P.R0 := by
  obtain ⟨ρ, hρm, hρ⟩ := hI.rank
  have hdK : (dK (IR I) : ℝ) ≤ dstar (E := E) P.m := by
    rw [dK, hρ, dstar]; push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hρm) (by positivity)
  have h6 := P.C6
  have hr : 0 ≤ (X.r : ℝ) * Real.log X.r := by
    rcases Nat.eq_zero_or_pos X.r with h | h
    · simp [h]
    · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast h))
  have hDF : 0 ≤ ((DF : ℝ) + 1) * (X.r * Real.log X.r + 3 * X.r + 3) := by positivity
  have hg : 0 ≤ (X.gA : ℝ) * Real.log 2 := by positivity
  have ht0 : t0 (E := E) P.q P.R0 = P.q * b0 (E := E) P.q P.R0 := rfl
  have hb := cutoff_pos P
  have hq : (0 : ℝ) < P.q := by exact_mod_cast P.hq
  have hqb : 0 < (P.q : ℝ) * b0 (E := E) P.q P.R0 := mul_pos hq hb
  rw [ht0] at h6
  nlinarith
end ReciprocityTheory.ChartRestriction.G.I2.Col
