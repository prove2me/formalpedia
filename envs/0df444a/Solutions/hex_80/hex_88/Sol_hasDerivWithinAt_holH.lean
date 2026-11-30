-- Prove2me | solution 1 for hasDerivWithinAt_holH
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:34:28.420133+00:00
-- url     : https://prove2.me/submissions/86088303-adb0-451b-aa3c-589f65965cd9

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_69.hex_0a.Thm_hasDerivWithinAt_holV
public import Theorems.hex_02.hex_6b.Thm_integral_curvature
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball
public import Theorems.hex_c7.hex_76.Thm_holR_spec
public import Theorems.hex_f4.hex_33.Thm_holU_mem_unitary
public import Theorems.hex_0f.hex_d0.Thm_seg_mem_ball
public import Theorems.hex_da.hex_ba.Thm_star_coefRad


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (holH G k)
      ((-(I * k ^ 2 / 2)) • (star (holR G k r) * holV G k r * holA G k r * holR G k r))
      (Ico 0 1) r := by
  have hR := (holR_spec k isOpen_ball hG seg_mem_ball).2 r hr
  have hV := hasDerivWithinAt_holV k hG hr
  rw [integral_curvature k hG hr] at hV
  have hVu := (holU_mem_unitary k isOpen_ball hG seg_mem_ball hr (circ_mem_ball hr)).1
  have hVV : ∀ X : L2N →L[ℂ] L2N, holV G k r * (star (holV G k r) * X) = X := fun X => by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem hVu, one_mul]
  have hst : HasDerivWithinAt (fun x => star (holR G k x))
      (star (coefRad G k r * holR G k r)) (Ico 0 1) r :=
    (starL' ℝ (A := L2N →L[ℂ] L2N)).hasFDerivAt.comp_hasDerivWithinAt r hR
  have hd := (hst.mul hV).mul hR
  refine (fun {f₁ f₂ d₁ d₂ s x} (ef : f₁ = f₂) (ed : d₁ = d₂) (h : HasDerivWithinAt f₂ d₂ s x) =>
    (by subst ef; subst ed; exact h : HasDerivWithinAt f₁ d₁ s x)) ?_ ?_ hd
  · funext x; rfl
  · rw [star_mul, star_coefRad]
    simp only [Pi.mul_apply, mul_add, add_mul, sub_mul, mul_sub, mul_assoc, neg_mul, mul_neg, hVV,
      RCLike.real_smul_eq_coe_smul (K := ℂ), mul_smul_comm, smul_mul_assoc,
      neg_smul, neg_one_smul, neg_one_zsmul]
    simp only [sub_eq_add_neg, mul_assoc]
    try rw [neg_smul (R := ℂ) (I * k ^ 2 / 2)]
    abel
