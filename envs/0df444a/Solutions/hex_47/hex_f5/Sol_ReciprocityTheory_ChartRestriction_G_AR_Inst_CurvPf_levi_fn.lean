-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf.levi_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:00:39.951826+00:00
-- url     : https://prove2.me/submissions/b2f19218-137e-4e1e-80ff-2c2282b3c2d2

import Definitions.hex_56.hex_25.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_CoeffMatrixZeroCorrectedLineGramPoly
import Definitions.hex_37.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_DiagonalCurvatureCoefficient
import Theorems.hex_6b.hex_5f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_contDiff_fn
import Theorems.hex_13.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_fn_line
import Theorems.hex_11.hex_ae.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_diagonal_curvature_coefficient
import Theorems.hex_08.hex_54.Thm_ReciprocityTheory_AnForm_P_coeff2_det_of
import Theorems.hex_cd.hex_2d.Thm_ReciprocityTheory_AnForm_P_deriv2_re_eval_zero
import Theorems.hex_63.hex_9f.Thm_ReciprocityTheory_AnForm_P_levi_eq_lines
import Theorems.hex_fc.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_coeffMatrix_one_correctedLineGramPoly
import Theorems.hex_46.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_coeffMatrix_zero_correctedLineGramPoly


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf
open Polynomial Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P Filter Topology
variable {r m : ℕ} (hm : m ≤ r) (D : Fin r → ℝ) (Y : Matrix (Fin r) (Fin r) ℂ)
namespace ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf
theorem _root_.solution (hD : ∀ k, D k ≠ 0) :
    levi (fn hm D Y) 0 (fun _ => 1) =
      (∏ a : Fin m, D (Fin.castLE hm a)) * ∑ a : Fin m, (D (Fin.castLE hm a))⁻¹ * Sa hm D Y a := by
  rw [levi_eq_lines (contDiff_fn hm D Y)]
  have hI : (Complex.I • fun _ : Fin 1 => (1 : ℂ)) = fun _ => Complex.I := by funext i; simp
  have e1 : (fun s : ℝ => fn hm D Y (s • fun _ => (1 : ℂ))) =
      fun s : ℝ => ((GnP hm D Y 1).det.eval (s : ℂ)).re := funext (fn_line hm D Y 1)
  have e2 : (fun s : ℝ => fn hm D Y (s • (Complex.I • fun _ : Fin 1 => (1 : ℂ)))) =
      fun s : ℝ => ((GnP hm D Y Complex.I).det.eval (s : ℂ)).re := by
    rw [hI]; exact funext (fn_line hm D Y Complex.I)
  rw [e1, e2, deriv2_re_eval_zero, deriv2_re_eval_zero]
  set d : Fin m → ℂ := fun a => (D (Fin.castLE hm a) : ℂ) with hdd
  have hd : ∀ a, d a ≠ 0 := fun a => Complex.ofReal_ne_zero.2 (hD _)
  rw [coeff2_det_of _ d hd (coeffMatrix_zero_correctedLineGramPoly hm D Y 1) (coeffMatrix_one_correctedLineGramPoly hm D Y 1),
    coeff2_det_of _ d hd (coeffMatrix_zero_correctedLineGramPoly hm D Y Complex.I) (coeffMatrix_one_correctedLineGramPoly hm D Y _)]
  have hterm : ∀ a, (d a)⁻¹ * cf 2 (GnP hm D Y 1) a a + (d a)⁻¹ * cf 2 (GnP hm D Y Complex.I) a a =
      (d a)⁻¹ * (2 * (Sa hm D Y a : ℂ)) := fun a => by
    rw [← mul_add, ← Matrix.add_apply, diagonal_curvature_coefficient]
  have key : (∏ a, d a) * ∑ a, (d a)⁻¹ * cf 2 (GnP hm D Y 1) a a +
      (∏ a, d a) * ∑ a, (d a)⁻¹ * cf 2 (GnP hm D Y Complex.I) a a =
      (((∏ a : Fin m, D (Fin.castLE hm a)) * ∑ a, (D (Fin.castLE hm a))⁻¹ * (2 * Sa hm D Y a) : ℝ) : ℂ) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    simp_rw [hterm]
    push_cast
    rfl
  have hre := congrArg Complex.re key
  rw [Complex.add_re, Complex.ofReal_re] at hre
  calc (2 * ((∏ a, d a) * ∑ a, (d a)⁻¹ * cf 2 (GnP hm D Y 1) a a).re +
        2 * ((∏ a, d a) * ∑ a, (d a)⁻¹ * cf 2 (GnP hm D Y Complex.I) a a).re) / 4
      = (((∏ a : Fin m, D (Fin.castLE hm a)) * ∑ a, (D (Fin.castLE hm a))⁻¹ * (2 * Sa hm D Y a))) / 2 := by
        rw [← hre]; ring
    _ = _ := by rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]; congr 1; funext a; ring
end ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf
