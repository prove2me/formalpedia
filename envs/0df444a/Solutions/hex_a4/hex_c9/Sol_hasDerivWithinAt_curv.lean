-- Prove2me | solution 1 for hasDerivWithinAt_curv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:27:39.531135+00:00
-- url     : https://prove2.me/submissions/85fc893a-a577-4ec1-9a5f-be6973a34dbd

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_99.hex_ad.Thm_hasDerivAt_dRad
public import Theorems.hex_26.hex_aa.Thm_hasDerivAt_coefOf
public import Theorems.hex_04.hex_47.Thm_commutator_coefAng_coefRad
public import Theorems.hex_cc.hex_bc.Thm_IsAdmissiblePath_hasDerivWithinAt
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball
public import Theorems.hex_9e.hex_e4.Thm_holW_spec
public import Theorems.hex_d3.hex_2d.Thm_star_coefAng


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc 0 (2 * π)) :
    HasDerivWithinAt (fun t => star (holW G k r t) * coefOf k (dRad G r t) * holW G k r t)
      (star (holW G k r t) * coefOf k (dMix G r t) * holW G k r t +
        (I * k ^ 2 / 2) • (((jac G r t : ℝ) : ℂ) • (star (holW G k r t) * projE0 * holW G k r t)))
      (Icc 0 (2 * π)) t := by
  obtain ⟨-, hWd⟩ := holW_spec k isOpen_ball hG (circ_mem_ball hr)
  have hKd : HasDerivAt (fun t => coefOf k (dRad G r t)) (coefOf k (dMix G r t)) t :=
    hasDerivAt_coefOf k (hasDerivAt_dRad hG hr t)
  have hd := (((hWd t ht).star).mul hKd.hasDerivWithinAt).mul (hWd t ht)
  convert! hd using 1
  have hcomm := commutator_coefAng_coefRad k G r t
  set W := holW G k r t
  set K := coefOf k (dRad G r t)
  set C := coefAng G k r t
  have hQ' : (I * k ^ 2 / 2) • (((jac G r t : ℝ) : ℂ) • (star W * projE0 * W)) =
      star W * (K * C - C * K) * W := by
    rw [show K * C - C * K = -(C * K - K * C) by abel, hcomm]
    have hneg (X : L2N →L[ℂ] L2N) : -X = (-1 : ℂ) • X := by
      exact (neg_one_smul ℂ X).symm
    rw [hneg]
    have hscalar (a j : ℂ) (S P W : L2N →L[ℂ] L2N) :
        a • j • (S * P * W) =
          S * ((-1 : ℂ) • ((-1 : ℂ) • (j * a) • P)) * W := by
      simp only [smul_smul, smul_mul_assoc, mul_smul_comm]
      module
    convert hscalar (I * k ^ 2 / 2) (jac G r t : ℂ) (star W) projE0 W using 1 <;>
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), ofReal_neg, neg_smul,
        neg_neg, smul_smul, mul_smul_comm, smul_mul_assoc, mul_assoc,
        neg_one_smul, one_mul, mul_one] <;>
      ring
  rw [hQ', star_mul, star_coefAng]
  simp only [Pi.mul_apply, mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc, add_mul,
    RCLike.real_smul_eq_coe_smul (K := ℂ), neg_one_smul, neg_smul,
    smul_mul_assoc, mul_smul_comm]
  simp only [sub_eq_add_neg, C, mul_assoc, neg_mul, mul_neg]
  have hnegmul :
      -(star W * (coefAng G k r t * (K * W))) =
      star W * (-coefAng G k r t * (K * W)) := by
    apply ContinuousLinearMap.ext
    intro x
    simp [mul_apply_eq_comp]
  rw [hnegmul]
  abel
