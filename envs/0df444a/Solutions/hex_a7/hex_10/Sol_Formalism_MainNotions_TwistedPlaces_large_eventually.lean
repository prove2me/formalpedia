-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.large_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:51:40.963676+00:00
-- url     : https://prove2.me/submissions/487f514a-973a-44d5-b746-f0f65b48ccd1

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Sums
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Sums
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Sums
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Sums
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Sums
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Sums
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Sums
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Sums
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Sums
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Sums
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Sums
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Sums
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
section Point
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
end Point
end Formalism.MainNotions.TwistedPlaces
end
noncomputable section
namespace Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions
private theorem eventually_log_mul_le_rpow_div_two (r K : ℝ) (hr : 0 < r) :
    ∀ᶠ x in Filter.atTop, Real.log x * K ≤ x ^ r / 2 := by
  have hc : (0:ℝ) < 1 / (2 * (|K| + 1)) := by positivity
  have h : ∀ᶠ x in Filter.atTop, ‖Real.log x‖ ≤ 1 / (2 * (|K| + 1)) * ‖x ^ r‖ :=
    (isLittleO_log_rpow_atTop hr).bound hc
  filter_upwards [h, Filter.eventually_ge_atTop (1:ℝ)] with x hx h1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg h1
  have hxr : 0 ≤ x ^ r := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hxr] at hx
  have hK1 : 1 / (2 * (|K| + 1)) * |K| ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith [abs_nonneg K]
  have h2 : Real.log x * K ≤ Real.log x * |K| := mul_le_mul_of_nonneg_left (le_abs_self K) hlog
  have h3 : Real.log x * |K| ≤ 1 / (2 * (|K| + 1)) * x ^ r * |K| :=
    mul_le_mul_of_nonneg_right hx (abs_nonneg K)
  have h4 : 1 / (2 * (|K| + 1)) * x ^ r * |K| ≤ 1 / 2 * x ^ r := by
    calc 1 / (2 * (|K| + 1)) * x ^ r * |K| = (1 / (2 * (|K| + 1)) * |K|) * x ^ r := by ring
      _ ≤ 1 / 2 * x ^ r := mul_le_mul_of_nonneg_right hK1 hxr
  linarith
end Formalism.MainNotions.TwistedPlaces
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (eps C : ℝ) (heps : 0 < eps) : ∃ x0 : ℝ, ∀ x ≥ x0, Large x eps C := by
  have e2 : 0 < eps / 2 := by positivity
  have e3 : 0 < eps / 3 := by positivity
  have e23 : 0 < 2 * eps / 3 := by positivity
  have e12 : 0 < eps / 12 := by positivity
  have F3 := eventually_log_mul_le_rpow_div_two (eps / 3) 1 e3
  have F4 : ∀ᶠ x in Filter.atTop, 2 * Real.log 8 ≤ x ^ (eps / 3) :=
    (tendsto_rpow_atTop e3).eventually_ge_atTop _
  have F5 : ∀ᶠ x in Filter.atTop, (3:ℝ) ≤ x ^ eps := (tendsto_rpow_atTop heps).eventually_ge_atTop _
  have F6 : ∀ᶠ x in Filter.atTop, 48 * C ≤ x ^ ((1:ℝ) / 2) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have F7 := eventually_log_mul_le_rpow_div_two (eps / 2) (|C + 3| + 1) e2
  have F8 : ∀ᶠ x in Filter.atTop, 2 * (|C + 3| + 1) ≤ x ^ (eps / 2) :=
    (tendsto_rpow_atTop e2).eventually_ge_atTop _
  have F9 := eventually_log_mul_le_rpow_div_two eps (C + 2) heps
  have WorkedExample : ∀ᶠ x in Filter.atTop, (2:ℝ) ≤ x ^ (2 * eps / 3) :=
    (tendsto_rpow_atTop e23).eventually_ge_atTop _
  have LargeParameterEstimates := eventually_log_mul_le_rpow_div_two (eps / 3) (20 * C + 40) e3
  have F12 : ∀ᶠ x in Filter.atTop, (40:ℝ) ≤ x ^ (eps / 12) :=
    (tendsto_rpow_atTop e12).eventually_ge_atTop _
  have hev : ∀ᶠ x in Filter.atTop, Large x eps C := by
    filter_upwards [Filter.eventually_ge_atTop (100:ℝ), Filter.eventually_ge_atTop (10 ^ 8 * (C + 1) ^ 3),
      F3, F4, F5, F6, F7, F8, F9, WorkedExample, LargeParameterEstimates, F12] with x f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
    have hx0 : 0 < x := by linarith
    have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hX8 : 8 * x ≤ Real.exp (x ^ (eps / 3)) := by
      have h : Real.log (8 * x) ≤ x ^ (eps / 3) := by
        rw [Real.log_mul (by norm_num) hx0.ne']; linarith
      calc 8 * x = Real.exp (Real.log (8 * x)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (x ^ (eps / 3)) := Real.exp_le_exp.mpr h
    have hb4 : 4 ≤ Real.exp (x ^ eps) := by linarith [Real.add_one_le_exp (x ^ eps)]
    have hs1 : x ^ eps = x ^ (eps / 3) * x ^ (2 * eps / 3) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hp3 : 0 ≤ x ^ (eps / 3) := Real.rpow_nonneg hx0.le _
    have hXb : x ^ (C + 2) * Real.exp (x ^ (eps / 3)) ≤ Real.exp (x ^ eps) := by
      rw [Real.rpow_def_of_pos hx0 (C + 2), ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left f10 hp3]
    have hlg : (C + 3) ^ 2 * (1 + Real.log x) ^ 2 ≤ x ^ eps := by
      have hM1 : (|C + 3| + 1) * (1 + Real.log x) ≤ x ^ (eps / 2) := by linarith
      have hnn : 0 ≤ (|C + 3| + 1) * (1 + Real.log x) := mul_nonneg (by positivity) (by linarith)
      have hCM : (C + 3) ^ 2 ≤ (|C + 3| + 1) ^ 2 := by
        rw [← sq_abs (C + 3)]; nlinarith [abs_nonneg (C + 3)]
      calc (C + 3) ^ 2 * (1 + Real.log x) ^ 2 ≤ (|C + 3| + 1) ^ 2 * (1 + Real.log x) ^ 2 :=
            mul_le_mul_of_nonneg_right hCM (sq_nonneg _)
        _ = ((|C + 3| + 1) * (1 + Real.log x)) * ((|C + 3| + 1) * (1 + Real.log x)) := by ring
        _ ≤ x ^ (eps / 2) * x ^ (eps / 2) := mul_self_le_mul_self hnn hM1
        _ = x ^ eps := by rw [← Real.rpow_add hx0]; congr 1; ring
    have hex : x ^ (20 * C + 40) * Real.exp (20 * x ^ (eps / 4)) ≤ Real.exp (x ^ (eps / 3)) := by
      have hs2 : x ^ (eps / 3) = x ^ (eps / 4) * x ^ (eps / 12) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      have hp4 : 0 ≤ x ^ (eps / 4) := Real.rpow_nonneg hx0.le _
      rw [Real.rpow_def_of_pos hx0 (20 * C + 40), ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left f12 hp4]
    exact ⟨f1, hX8, hb4, hXb, f6, hlg, hex, f2⟩
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp hev
  exact ⟨x0, fun x hx => hx0 x hx⟩
end Formalism.MainNotions.TwistedPlaces
