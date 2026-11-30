-- Prove2me | solution 1 for Auto.aux_reduction_occurrence_zero_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:44:52.505166+00:00
-- url     : https://prove2.me/submissions/e097feb9-4c9e-4d28-94f8-4f23b393132f

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_7a.hex_f8.Thm_Auto_aux_reduction_positive_scale_ratio
public import Theorems.hex_e3.hex_66.Thm_Auto_aux_reduction_loss_u0
public import Theorems.hex_d9.hex_82.Thm_Auto_aux_reduction_rho_occurrence_of_loss
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (hh : 1 ≤ h) (q : ReductionScaleTriple D.a)
    (j : ℤ) (w0 w1 p : ℝ) (hu : q.orientation = 0) :
    |rhoKernel n D.a h j (w0 + p) - rhoKernel n D.a h j w0| *
      (scaledBracketBumpReal (3 / 2 : ℝ) (q.left j)
          ((W q.orientation (-w1 - p, w1 - p)).1) *
        scaledBracketBumpReal (3 / 2 : ℝ) (q.right j)
          ((W q.orientation (-w1 - p, w1 - p)).2)) ≤
      C_rhoKernelsReduction * (2 * Real.rpow 2 (-((h : ℝ) / 3))) *
        ((scaledBracketBumpReal (7 / 6 : ℝ) ((2 : ℝ) ^ h * D.a j) w0 +
          scaledBracketBumpReal (7 / 6 : ℝ) ((2 : ℝ) ^ h * D.a j) (w0 + p)) *
          scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w1 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w1 - p)) := by
  let lam : ℝ := (2 : ℝ) ^ h * D.a j
  let t0 : ℝ := q.left j
  let t1 : ℝ := q.right j
  have hbase : 0 < D.a j := (D.a_spaced j).1
  have hlam : 0 < lam := by
    dsimp [lam]
    exact mul_pos (by positivity) hbase
  have ht0 : 0 < t0 := q.left_spaced j |>.1
  have ht1 : 0 < t1 := q.right_spaced j |>.1
  have hratio0 : t0 / lam ≤ Real.rpow 2 (-(h : ℝ)) :=
    aux_reduction_positive_scale_ratio t0 (D.a j) h ht0.le hbase (q.left_le_base j)
  have hratio1 : t1 / lam ≤ Real.rpow 2 (-(h : ℝ)) :=
    aux_reduction_positive_scale_ratio t1 (D.a j) h ht1.le hbase (q.right_le_base j)
  have hloss := aux_reduction_loss_u0 hlam ht0 ht1 hratio0 hratio1 p w1
  have hcore := aux_reduction_rho_occurrence_of_loss hn D h hh j t0 t1
    (w1 + p) (w1 - p) w0 p ht0 ht1 (by simpa [lam] using hloss)
  have hcoord : W q.orientation (-w1 - p, w1 - p) = (-w1 - p, w1 - p) := by
    rw [hu]
    simp [W]
  rw [hcoord, show -w1 - p = -(w1 + p) by ring,
    aux_scaledBracketBumpReal_neg]
  simpa [lam, t0, t1] using hcore
end Auto
