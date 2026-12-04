-- Prove2me | solution 1 for GlobalTheory.RawThetaSup.norm_rawThetaSeries_index_bound_le_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:29:59.235628+00:00
-- url     : https://prove2.me/submissions/6856b385-63c3-4193-8537-ab63e3997d9f

import Mathlib
import Definitions.hex_d1.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormShortGeneratorEvalLeOrthonormalFrame
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_f0.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRawThetaSeriesIndexBoundLeSqrt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2e.hex_4c.Thm_GlobalTheory_Dict_ShortPoint_norm_index_cancellation_le_bound
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.RawThetaSup
open GlobalTheory.Dict.ShortPoint
namespace GlobalTheory.RawThetaSup
theorem _root_.solution {κ t : ℂ} {m z Q : ℕ} {J B : ℝ} {j : ℕ} (hJ : J = j) (hj : 0 < j) (hz : z = m * j)
    (hC : 0 ≤ 1 * (B / Real.sqrt J)) (h : ‖((Q : ℂ))⁻¹ * (κ * t)‖ ≤ 1 * (B / Real.sqrt J)) :
    ‖(1 : ℂ)⁻¹ * (m : ℂ)⁻¹ * (Q : ℂ)⁻¹ * (z : ℂ) * κ * t‖ ≤ Real.sqrt J * B := by
  have hJ0 : 0 < J := by rw [hJ]; exact_mod_cast hj
  have hs : 0 < Real.sqrt J := Real.sqrt_pos.2 hJ0
  have hb : ‖((Real.sqrt J : ℝ) : ℂ)‖ ^ 2 = J := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le, Real.sq_sqrt hJ0.le]
  have h1 := norm_index_cancellation_le_bound hJ hj hz hb hC h
  have e : (1 : ℂ)⁻¹ * (m : ℂ)⁻¹ * (Q : ℂ)⁻¹ * (z : ℂ) * κ * t =
      ((Real.sqrt J : ℝ) : ℂ) * (((Real.sqrt J : ℝ) : ℂ)⁻¹ * (m : ℂ)⁻¹ * (Q : ℂ)⁻¹ * (z : ℂ) * κ * t) := by
    have : ((Real.sqrt J : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  exact mul_le_mul_of_nonneg_left (h1.trans_eq (_root_.one_mul B)) hs.le
end GlobalTheory.RawThetaSup
