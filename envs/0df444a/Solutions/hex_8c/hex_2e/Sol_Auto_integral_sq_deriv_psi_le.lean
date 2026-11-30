-- Prove2me | solution 1 for Auto.integral_sq_deriv_psi_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:14:19.061397+00:00
-- url     : https://prove2.me/submissions/8a339a34-0630-417c-823e-37a1479f3e25

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
public import Theorems.hex_b5.hex_27.Thm_Auto_abs_deriv_smoothTransition_le
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_b2.hex_d5.Thm_Auto_eta_nonneg
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_8e.hex_e8.Thm_Auto_psi_eq_sub
public import Theorems.hex_07.hex_1e.Thm_Auto_psi_nonneg
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.psiScaled_apply
attribute [local simp] Auto.symForm_self


section
set_option autoImplicit true
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Auto
open MeasureTheory
open scoped ContDiff
variable {α : Type*} [MeasurableSpace α]
private lemma deriv_eta_eq (x : ℝ) :
    deriv eta x = deriv Real.smoothTransition (4 - x ^ 2) * (-2 * x) := by
  have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
    (4 - x ^ 2)).hasDerivAt.comp x
      ((hasDerivAt_const x 4).sub ((hasDerivAt_id x).pow 2))
  convert h.deriv using 1 <;> first | rfl | (dsimp [eta]; ring)
private lemma deriv_eta_zero_of_one (x : ℝ) (hx : x ^ 2 ≤ 3) : deriv eta x = 0 := by
  apply IsLocalMax.deriv_eq_zero
  exact Filter.Eventually.of_forall fun y ↦ by
    rw [eta_eq_one hx]
    exact Real.smoothTransition.le_one _
private lemma deriv_eta_zero_of_two (x : ℝ) (hx : 4 ≤ x ^ 2) : deriv eta x = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Filter.Eventually.of_forall fun y ↦ by
    rw [eta_eq_zero hx]
    exact eta_nonneg y
private lemma deriv_eta_bounds {x : ℝ} (hx : 0 ≤ x) :
    -32 ≤ deriv eta x ∧ deriv eta x ≤ 0 := by
  by_cases hx2 : x ≤ 2
  · rw [deriv_eta_eq]
    have h0 : 0 ≤ deriv Real.smoothTransition (4 - x ^ 2) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have h8 := (abs_le.mp (abs_deriv_smoothTransition_le (4 - x ^ 2))).2
    constructor <;> nlinarith
  · rw [deriv_eta_zero_of_two x (by nlinarith)]
    norm_num
private lemma deriv_psi_eq {x : ℝ} (hx : 0 < x) :
    deriv psi x = deriv eta x - 2 * deriv eta (2 * x) := by
  have he : psi =ᶠ[nhds x] (fun y ↦ eta y - eta (2 * y)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using psi_eq_sub hy
  rw [he.deriv_eq]
  have h := ((contDiff_eta (n := 1)).differentiable (by norm_num) x).hasDerivAt.sub
    (((contDiff_eta (n := 1)).differentiable (by norm_num) (2 * x)).hasDerivAt.comp x
      ((hasDerivAt_id x).const_mul 2))
  convert h.deriv using 1
  · congr 1
  · ring
private lemma deriv_psi_zero {x : ℝ} (hx : x ≤ 0 ∨ 2 ≤ x) : deriv psi x = 0 := by
  have hzero : psi x = 0 := hx.elim
    (fun h ↦ psi_eq_zero_of_lt_half (by linarith)) psi_eq_zero_of_two_le
  apply IsLocalMin.deriv_eq_zero
  exact Filter.Eventually.of_forall fun y ↦ by rw [hzero]; exact psi_nonneg y
private lemma deriv_psi_bounds_left {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ deriv psi x ∧ deriv psi x ≤ 64 := by
  by_cases h : x = 0
  · subst x; rw [deriv_psi_zero (Or.inl le_rfl)]; norm_num
  rw [deriv_psi_eq (lt_of_le_of_ne hx.1 (Ne.symm h)),
    deriv_eta_zero_of_one x (by nlinarith [hx.1, hx.2])]
  have hb := deriv_eta_bounds (x := 2 * x) (by linarith [hx.1])
  constructor <;> linarith
private lemma deriv_psi_bounds_right {x : ℝ} (hx : x ∈ Set.Icc 1 2) :
    -32 ≤ deriv psi x ∧ deriv psi x ≤ 0 := by
  rw [deriv_psi_eq (by linarith [hx.1]),
    deriv_eta_zero_of_two (2 * x) (by nlinarith [hx.1]), mul_zero, sub_zero]
  exact deriv_eta_bounds (by linarith [hx.1])
private lemma continuous_deriv_psi : Continuous (deriv psi) :=
  (contDiff_psi (n := 2)).continuous_deriv (by norm_num)
private lemma psi_endpoints : psi 0 = 0 ∧ psi 1 = 1 ∧ psi 2 = 0 := by
  refine ⟨psi_eq_zero_of_lt_half (by norm_num), ?_, psi_eq_zero_of_two_le le_rfl⟩
  rw [psi_eq_sub (by norm_num), eta_eq_one (by norm_num), eta_eq_zero (by norm_num)]
  norm_num
open FourierTransform SchwartzMap LineDeriv
end Auto
end
end

set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Auto
open MeasureTheory
open scoped ContDiff
variable {α : Type*} [MeasurableSpace α]
namespace Auto
theorem _root_.solution : (∫ x : ℝ, deriv psi x ^ 2) ≤ 96 := by
  have hc := continuous_deriv_psi
  have he : (∫ x : ℝ, deriv psi x ^ 2) = ∫ x in (0 : ℝ)..2, deriv psi x ^ 2 := by
    symm
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    by_contra h
    have hz : deriv psi x = 0 := deriv_psi_zero (by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at h
      exact h.imp_right le_of_lt)
    exact hx (by simp [hz])
  have hleft : (∫ x in (0 : ℝ)..1, deriv psi x ^ 2) ≤
      ∫ x in (0 : ℝ)..1, 64 * deriv psi x := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((hc.pow 2).intervalIntegrable _ _) ((continuous_const.mul hc).intervalIntegrable _ _)
    intro x hx
    have h := deriv_psi_bounds_left hx
    change deriv psi x ^ 2 ≤ 64 * deriv psi x
    nlinarith
  have hright : (∫ x in (1 : ℝ)..2, deriv psi x ^ 2) ≤
      ∫ x in (1 : ℝ)..2, -32 * deriv psi x := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((hc.pow 2).intervalIntegrable _ _) ((continuous_const.mul hc).intervalIntegrable _ _)
    intro x hx
    have h := deriv_psi_bounds_right hx
    change deriv psi x ^ 2 ≤ -32 * deriv psi x
    nlinarith
  have hFTC (a b : ℝ) : (∫ x in a..b, deriv psi x) = psi b - psi a :=
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ (contDiff_psi (n := 1)).differentiable (by norm_num) x)
      (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, hFTC] at hleft hright
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals
    ((show Continuous (fun x ↦ deriv psi x ^ 2) from hc.pow 2).intervalIntegrable 0 1)
    ((show Continuous (fun x ↦ deriv psi x ^ 2) from hc.pow 2).intervalIntegrable 1 2)]
  rcases psi_endpoints with ⟨h0, h1, h2⟩
  rw [h0, h1] at hleft
  rw [h1, h2] at hright
  linarith
end Auto
