-- Prove2me | solution 1 for GlobalTheory.FrameSign.factor_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:17:29.720131+00:00
-- url     : https://prove2.me/submissions/71d39abe-e921-431d-89e6-d311accea4d1

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_78.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TripleProductTorusPeriodicBounded
import Definitions.hex_62.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AhFrameFactorEqNegOnePowRiemannForm
import Theorems.hex_5f.hex_e7.Thm_GlobalTheory_AppellHumbertTrivial_hermForm_add_left
import Theorems.hex_c6.hex_08.Thm_GlobalTheory_AppellHumbertTrivial_hermForm_add_right
import Theorems.hex_93.hex_fd.Thm_GlobalTheory_AppellHumbertTrivial_hermForm_swap
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameSign
open GlobalTheory.AppellHumbertTrivial GlobalTheory.FrameUnits GlobalTheory.CubeValues
namespace GlobalTheory.FrameSign
theorem _root_.solution {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.IsHermitian) (f : (Fin g → ℂ) → ℂ)
    (a b : Fin g → ℂ) (x y s : ℂ) (n : ℤ) (hn : (hermForm Hm a b).im = n) (h0 : f 0 ≠ 0)
    (ha : f 0 = x * Complex.exp (Real.pi * hermForm Hm 0 a + Real.pi / 2 * hermForm Hm a a) * f (0 + a))
    (hb : f a = y * Complex.exp (Real.pi * hermForm Hm a b + Real.pi / 2 * hermForm Hm b b) * f (a + b))
    (hs : f 0 = s * Complex.exp (Real.pi * hermForm Hm 0 (a + b) +
      Real.pi / 2 * hermForm Hm (a + b) (a + b)) * f (0 + (a + b))) :
    s = x * y * ((Int.negOnePow n : ℤˣ) : ℤ) := by
  have z0 : ∀ w, hermForm Hm 0 w = 0 := fun w => by simp [hermForm]
  rw [z0, mul_zero, zero_add, zero_add] at ha hs
  have hab : f (a + b) ≠ 0 := fun h => h0 (by rw [hs, h, mul_zero])
  have e1 : hermForm Hm a b - hermForm Hm b a = n * (2 * Complex.I) := by
    rw [hermForm_swap hH a b, Complex.star_def, Complex.sub_conj, hn]
    push_cast
    ring
  have e2 : ((((Int.negOnePow n : ℤˣ) : ℤ)) : ℂ) = Complex.exp (n * (Real.pi * Complex.I)) := by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I, Int.cast_negOnePow]
  have e3 : Complex.exp (Real.pi / 2 * hermForm Hm a a) *
      Complex.exp (Real.pi * hermForm Hm a b + Real.pi / 2 * hermForm Hm b b) =
      Complex.exp (n * (Real.pi * Complex.I)) * Complex.exp (Real.pi / 2 * hermForm Hm (a + b) (a + b)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, hermForm_add_left, hermForm_add_right, hermForm_add_right]
    congr 1
    linear_combination (Real.pi / 2 : ℂ) * e1
  refine mul_right_cancel₀ (mul_ne_zero (Complex.exp_ne_zero (Real.pi / 2 * hermForm Hm (a + b) (a + b))) hab) ?_
  rw [e2]
  rw [hb] at ha
  linear_combination ha - hs + x * y * f (a + b) * e3
end GlobalTheory.FrameSign
