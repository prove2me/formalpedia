-- Prove2me | solution 1 for Formalism.L2.Th1.F.Hk1.vert_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:01:18.466972+00:00
-- url     : https://prove2.me/submissions/4836b5b0-cbb0-4ed7-9d4e-aeaf74ce363d

import Definitions.hex_10.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HkRowIntegral
import Definitions.hex_4a.hex_37.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_HeckeKernelIntegralValue
import Theorems.hex_6d.hex_59.Thm_Formalism_L2_Th1_F_Hk1_hk_smul
import Theorems.hex_d1.hex_ac.Thm_Formalism_L2_Th1_F_Hk1_unit_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
open Formalism.L2.Th1.F.Hk1
namespace Formalism.L2.Th1.F.Hk1
theorem _root_.solution (s c : ℝ) (hs : 0 ≤ s) (hc : c ≠ 0) :
    Integrable (fun x : ℝ => hk s ((x : ℂ) + (c : ℂ) * Complex.I)) ∧
    ∫ x : ℝ, hk s ((x : ℂ) + (c : ℂ) * Complex.I)
      = ((|c| ^ (-(1 + 2 * s)) * (hkJ (1 + s) - 2 * hkJ (2 + s)) : ℝ) : ℂ) := by
  have hc' : 0 < |c| := abs_pos.mpr hc
  have hε : (c / |c|) ^ 2 = 1 := by
    rw [div_pow, sq_abs]; exact div_self (pow_ne_zero 2 hc)
  obtain ⟨iG, vG⟩ := unit_row s (c / |c|) hs hε
  have e : (fun t : ℝ => hk s (((|c| * t : ℝ) : ℂ) + (c : ℂ) * Complex.I)) = fun t : ℝ =>
      ((|c| ^ (-(2 + 2 * s)) : ℝ) : ℂ) * hk s ((t : ℂ) + ((c / |c| : ℝ) : ℂ) * Complex.I) := by
    funext t
    rw [← hk_smul s |c| hc']
    congr 1
    have : ((|c| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc'.ne'
    push_cast
    field_simp
  have i1 : Integrable (fun t : ℝ => hk s (((|c| * t : ℝ) : ℂ) + (c : ℂ) * Complex.I)) := by
    rw [e]; exact iG.const_mul _
  have iH := (integrable_comp_mul_left_iff
    (fun x : ℝ => hk s ((x : ℂ) + (c : ℂ) * Complex.I)) hc'.ne').mp i1
  refine ⟨iH, ?_⟩
  have h2 := Measure.integral_comp_mul_left
    (fun x : ℝ => hk s ((x : ℂ) + (c : ℂ) * Complex.I)) |c|
  rw [e, integral_const_mul, vG, abs_inv, abs_abs] at h2
  have h3 : ∫ x : ℝ, hk s ((x : ℂ) + (c : ℂ) * Complex.I)
      = |c| • (|c|⁻¹ • ∫ x : ℝ, hk s ((x : ℂ) + (c : ℂ) * Complex.I)) := by
    rw [smul_smul, mul_inv_cancel₀ hc'.ne', one_smul]
  rw [h3, ← h2, show -(1 + 2 * s) = (1 : ℝ) + -(2 + 2 * s) by ring, Real.rpow_add hc',
    Real.rpow_one, Complex.real_smul]
  push_cast
  ring
end Formalism.L2.Th1.F.Hk1
