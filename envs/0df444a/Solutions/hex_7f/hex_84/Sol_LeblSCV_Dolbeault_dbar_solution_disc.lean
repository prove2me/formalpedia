-- Prove2me | solution 1 for LeblSCV.Dolbeault.dbar_solution_disc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:21:20.676057+00:00
-- url     : https://prove2.me/submissions/c1e5edc9-2a70-423b-9a10-d067b179208c

import Mathlib
import Definitions.hex_6a.hex_d3.Def_LeblSCV_Shared_dbar
import Theorems.hex_d3.hex_e7.Thm_JHolomorphic_contDiff_integral_inv_sub_smul
import Theorems.hex_3c.hex_ee.Thm_JHolomorphic_integrable_inv_sub_smul_of_continuous
open Complex MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real
private lemma outside_diff {c : ℂ} {r : ℝ} {S : Set ℂ} (hS : MeasurableSet S) (sep : ∀ ζ ∈ S, r ≤ dist ζ c) (hr : 0 < r) {g : ℂ → ℂ} (hg : IntegrableOn g S) : DifferentiableOn ℂ (fun z => ∫ ζ in S, (z-ζ)⁻¹*g ζ) (ball c (r/2)) := by
  intro p hp
  let D := ball c (r/2)
  have lower (x) (hx : x ∈ D) (ζ) (hz : ζ ∈ S) : r/2 ≤ ‖x-ζ‖ := by
    have := dist_triangle ζ x c; rw [dist_comm ζ x,dist_eq_norm x ζ] at this; have := sep ζ hz; have := mem_ball.mp hx; linarith
  let μ := volume.restrict S
  have ae : ∀ᵐ ζ ∂μ, ζ ∈ S := ae_restrict_mem hS
  have ms (x : ℂ) : AEStronglyMeasurable (fun ζ => (x-ζ)⁻¹*g ζ) μ := (measurable_const.sub measurable_id).inv.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have bound (x) (hx : x ∈ D) (ζ) (hz : ζ ∈ S) : ‖(x-ζ)⁻¹‖ ≤ (r/2)⁻¹ := by rw [norm_inv]; exact inv_anti₀ (by positivity) (lower x hx ζ hz)
  have hi : Integrable (fun ζ => (p-ζ)⁻¹*g ζ) μ := by
    apply (hg.norm.const_mul ((r/2)⁻¹)).mono' (ms p); filter_upwards [ae] with ζ hz; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (bound p hp ζ hz) (norm_nonneg _)
  have der (x ζ : ℂ) (hx : x ∈ D) (hz : ζ ∈ S) : HasDerivAt (fun y => (y-ζ)⁻¹*g ζ) (-((x-ζ)⁻¹)^2*g ζ) x := by
    have ne : x-ζ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < r/2) (lower x hx ζ hz)); simpa [div_eq_mul_inv,inv_pow] using (((hasDerivAt_id x).sub_const ζ).inv ne).mul_const (g ζ)
  apply DifferentiableAt.differentiableWithinAt; apply HasDerivAt.differentiableAt
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=fun x ζ => (x-ζ)⁻¹*g ζ) (F':=fun x ζ => -((x-ζ)⁻¹)^2*g ζ) (s:=D) (isOpen_ball.mem_nhds hp) (Eventually.of_forall ms) hi _ _ (hg.norm.const_mul (((r/2)⁻¹)^2)) _).2
  · exact (((measurable_const.sub measurable_id).inv.pow_const 2).neg.aestronglyMeasurable).mul hg.aestronglyMeasurable
  · filter_upwards [ae] with ζ hz x hx; rw [norm_mul,norm_neg,norm_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (bound x hx ζ hz) _) (norm_nonneg _)
  · filter_upwards [ae] with ζ hz x hx; exact der x ζ hx hz

private lemma compact_ext {c : ℂ} {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ} {V : Set ℂ} (op : IsOpen V) (sub : closedBall c r ⊆ V) (hg : ContDiffOn ℝ ∞ g V) : ∃ h : ℂ → ℂ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ EqOn h g (closedBall c r) := by
  obtain ⟨δ,pos,ss⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open op sub
  rw [cthickening_closedBall pos.le hr.le] at ss
  let b : ContDiffBump c := ⟨r,δ+r,hr,by linarith⟩
  refine ⟨fun x => b x • g x,?_,b.hasCompactSupport.smul_right,?_⟩
  · apply contDiff_iff_contDiffAt.mpr; intro x
    by_cases h : x ∈ tsupport b
    · rw [b.tsupport_eq] at h; exact b.contDiffAt.smul (hg.contDiffAt (op.mem_nhds (ss h)))
    · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy; simp [hy]
  · intro x hx; simp [b.one_of_mem_closedBall hx]

private lemma real_dbar {f : ℂ → ℂ} {z : ℂ} (d : DifferentiableAt ℝ f z) : LeblSCV.Shared.dbar f z = (2:ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I) := by
  have line (u : ℂ) : HasDerivAt (fun t : ℝ => z + (t:ℂ)*u) u 0 := by simpa using (Complex.ofRealCLM.hasDerivAt.mul_const u).const_add z
  have val (u : ℂ) : deriv (fun t : ℝ => f (z+(t:ℂ)*u)) 0 = fderiv ℝ f z u := by
    have at0 : HasFDerivAt f (fderiv ℝ f z) (z+(↑(0:ℝ):ℂ)*u) := by simpa using d.hasFDerivAt
    exact (at0.comp_hasDerivAt 0 (line u)).deriv
  simp only [LeblSCV.Shared.dbar,one_div,← val 1,← val I,mul_one]

theorem solution {c : ℂ} {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ} (hg : ∃ V : Set ℂ, IsOpen V ∧ closedBall c r ⊆ V ∧ ContDiffOn ℝ ∞ g V) (ψ : ℂ → ℂ) (hψ : ∀ z ∈ ball c r, ψ z = (2 * π * I)⁻¹ * ((-2 * I) * ∫ ζ in ball c r, g ζ / (ζ - z))) : (∀ z ∈ ball c r, IntegrableOn (fun ζ : ℂ => g ζ / (ζ - z)) (ball c r)) ∧ ContDiffOn ℝ ∞ ψ (ball c r) ∧ ∀ z ∈ ball c r, LeblSCV.Shared.dbar ψ z = g z := by
  obtain ⟨V,op,sub,sv⟩ := hg; obtain ⟨h,sh,cs,eq⟩ := compact_ext hr op sub sv
  let D := ball c r
  let F (z : ℂ) := ∫ ζ : ℂ, (z-ζ)⁻¹*h ζ
  let H (z : ℂ) := ∫ ζ in Dᶜ, (z-ζ)⁻¹*h ζ
  have hi (z : ℂ) : Integrable (fun ζ => (z-ζ)⁻¹*h ζ) := JHolomorphic.integrable_inv_sub_smul_of_continuous sh.continuous cs z
  obtain ⟨sF,df⟩ := JHolomorphic.contDiff_integral_inv_sub_smul h sh cs
  have hH : DifferentiableOn ℂ H D := by
    intro p hp; obtain ⟨a,ha,sa⟩ := Metric.isOpen_iff.mp isOpen_ball p hp
    apply DifferentiableAt.differentiableWithinAt
    exact (outside_diff (S:=Dᶜ) isOpen_ball.measurableSet.compl (fun ζ hz => le_of_not_gt (fun e => hz (sa e))) ha (sh.continuous.integrable_of_hasCompactSupport cs).integrableOn).differentiableAt (ball_mem_nhds p (half_pos ha))
  have swap (z ζ : ℂ) (hz : ζ ∈ D) : g ζ / (ζ-z) = -((z-ζ)⁻¹*h ζ) := by rw [eq (ball_subset_closedBall hz),← neg_sub z ζ,div_eq_mul_inv,inv_neg]; ring
  have K : EqOn ψ (fun z => (Real.pi : ℂ)⁻¹*(F z-H z)) D := by
    intro z hz; rw [hψ z hz,setIntegral_congr_fun isOpen_ball.measurableSet (swap z),integral_neg]; have e := integral_add_compl (s:=D) isOpen_ball.measurableSet (hi z)
    change _ + H z = F z at e; change _ = (Real.pi : ℂ)⁻¹ * (F z - H z); rw [← e]; have pp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [pp,Complex.I_ne_zero] <;> ring
  have smooth : ContDiffOn ℝ ∞ ψ D := (contDiffOn_const.mul (sF.contDiffOn.sub ((hH.contDiffOn isOpen_ball).restrict_scalars ℝ))).congr K
  refine ⟨fun z _ => (hi z).integrableOn.neg.congr ((ae_restrict_mem isOpen_ball.measurableSet).mono (fun ζ hζ => (swap z ζ hζ).symm)), smooth,?_⟩
  intro z hz
  have dh := hH.differentiableAt (isOpen_ball.mem_nhds hz)
  have der := dh.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have dF : DifferentiableAt ℝ F z := (sF.differentiable (by simp)) z
  have localEq := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) K
  have fd := ((dF.hasFDerivAt.sub der).const_mul (Real.pi:ℂ)⁻¹).congr_of_eventuallyEq localEq
  rw [real_dbar ((smooth.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hz)),fd.fderiv]
  have t := df z; change fderiv ℝ F z 1 + I*fderiv ℝ F z I = (2 * Real.pi : ℂ)*h z at t
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,smul_eq_mul] at *
  rw [← eq (ball_subset_closedBall hz)]; have pp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,one_mul]
  field_simp [pp] <;> linear_combination (norm := ring_nf) t - deriv H z * Complex.I_sq
