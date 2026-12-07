-- Prove2me | solution 1 for BirkhoffGlobalSection.exitSetup_rotation_exists
-- status  : ACCEPTED   (prove)
-- author  : @arleee
-- created : 2026-12-07T09:42:31.97209+00:00
-- url     : https://prove2.me/submissions/f6c3826d-4766-48be-9de5-a427951d401d

import Definitions.hex_e9.hex_65.Def_BirkhoffGlobalSection_EllipticRationalDisk
import Definitions.hex_b4.hex_85.Def_BirkhoffGlobalSection_SphereContact
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UnitInterval
import Definitions.hex_f0.hex_0f.Def_BirkhoffGlobalSection_AdmissibleSphere
import Definitions.hex_00.hex_32.Def_BirkhoffGlobalSection_ConjInterface
namespace BirkhoffGlobalSection
section
open Set Filter Topology unitInterval Real
namespace Planar
noncomputable section
def dirC (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 hz)]⟩
lemma coe_dirC (z : ℂ) (hz : z ≠ 0) : (dirC z hz : ℂ) = z / (‖z‖ : ℂ) := rfl
structure Avoid (γ : C(I, ℂ)) (w : ℂ) : Prop where
  ne : ∀ t, γ t ≠ w
def dirPath {γ : C(I, ℂ)} {w : ℂ} (h : Avoid γ w) : C(I, Circle) where
  toFun t := dirC (γ t - w) (sub_ne_zero.2 (h.ne t))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun t => γ t - w := γ.continuous.sub continuous_const
    refine hc.div (Complex.continuous_ofReal.comp (continuous_norm.comp hc)) fun t => ?_
    simpa using sub_ne_zero.2 (h.ne t)
lemma circleExp_surjective : Function.Surjective Circle.exp := by
  intro z
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, Complex.exp (θ * Complex.I) = (z : ℂ) := by
    refine ⟨Complex.arg z, ?_⟩
    have h1 : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
    have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [h1, Complex.ofReal_one, one_mul] at this
    exact this
  exact ⟨θ, Circle.coe_injective (by rw [Circle.coe_exp]; exact hθ)⟩
def θ0 {γ : C(I, ℂ)} {w : ℂ} (h : Avoid γ w) : ℝ :=
  Classical.choose (circleExp_surjective (dirPath h 0))
lemma θ0_spec {γ : C(I, ℂ)} {w : ℂ} (h : Avoid γ w) : dirPath h 0 = Circle.exp (θ0 h) :=
  (Classical.choose_spec (circleExp_surjective (dirPath h 0))).symm
def angle {γ : C(I, ℂ)} {w : ℂ} (h : Avoid γ w) : C(I, ℝ) :=
  Circle.isCoveringMap_exp.liftPath (dirPath h) (θ0 h) (θ0_spec h)
lemma angle_lifts {γ : C(I, ℂ)} {w : ℂ} (h : Avoid γ w) (t : I) :
    Circle.exp (angle h t) = dirPath h t :=
  congrFun (Circle.isCoveringMap_exp.liftPath_lifts (dirPath h) (θ0 h) (θ0_spec h)) t
def Δ {γ : C(I, ℂ)} {w : ℂ} (h : Avoid γ w) : ℝ := angle h 1 - angle h 0
lemma circleExp_eq_one_iff (x : ℝ) : Circle.exp x = 1 ↔ ∃ k : ℤ, x = k * (2 * π) := by
  constructor
  · intro hx
    have h2 : Complex.exp (x * Complex.I) = 1 := by
      have := congrArg (fun z : Circle => (z : ℂ)) hx
      simpa [Circle.coe_exp] using this
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h2
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  · rintro ⟨k, rfl⟩
    apply Circle.coe_injective
    rw [Circle.coe_exp]
    simp only [Circle.coe_one]
    rw [Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; ring⟩
lemma lift_diff_const {f g : C(I, ℝ)} (hfg : ∀ t, Circle.exp (f t) = Circle.exp (g t)) :
    ∃ k : ℤ, ∀ t, f t - g t = k * (2 * π) := by
  have hdisc : ∀ t, ∃ k : ℤ, f t - g t = k * (2 * π) := fun t => by
    have e : Circle.exp (f t - g t) = 1 := by
      rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, hfg t, mul_inv_cancel]
    exact (circleExp_eq_one_iff _).1 e
  have hc : Continuous fun t => (f t - g t) / (2 * π) := (f.continuous.sub g.continuous).div_const _
  have hint : ∀ t, ∃ k : ℤ, (f t - g t) / (2 * π) = k := fun t => by
    obtain ⟨k, hk⟩ := hdisc t
    exact ⟨k, by rw [hk]; field_simp⟩
  choose kf hkf using hint
  have hconst : ∀ t, kf t = kf 0 := by
    have hlc : IsLocallyConstant kf := by
      refine (IsLocallyConstant.iff_continuous kf).2 ?_
      have : (fun t => ((kf t : ℤ) : ℝ)) = fun t => (f t - g t) / (2 * π) := funext fun t => (hkf t).symm
      exact (Int.isClosedEmbedding_coe_real.continuous_iff).2 (by rw [Function.comp_def, this]; exact hc)
    exact fun t => hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)
  refine ⟨kf 0, fun t => ?_⟩
  have := hkf t
  rw [hconst t] at this
  field_simp at this
  linarith
lemma Δ_eq_of_lift {γ : C(I, ℂ)} {w : ℂ} (h : Avoid γ w) (Θ : C(I, ℝ))
    (hΘ : ∀ t, Circle.exp (Θ t) = dirPath h t) : Δ h = Θ 1 - Θ 0 := by
  obtain ⟨k, hk⟩ := lift_diff_const (f := angle h) (g := Θ) fun t => by rw [angle_lifts, hΘ]
  have h1 := hk 1; have h0 := hk 0
  simp only [Δ]; linarith
lemma Δ_loop {γ : C(I, ℂ)} {w : ℂ} (h : Avoid γ w) (hγ : γ 0 = γ 1) :
    ∃ k : ℤ, Δ h = k * (2 * π) := by
  have h0 := angle_lifts h 0
  have h1 := angle_lifts h 1
  have hd : dirPath h 0 = dirPath h 1 := by
    apply Subtype.ext; show (γ 0 - w) / _ = (γ 1 - w) / _; rw [hγ]
  rw [hd, ← h1] at h0
  have : Circle.exp (Δ h) = 1 := by
    rw [Δ, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, h0.symm, mul_inv_cancel]
  exact (circleExp_eq_one_iff _).1 this
end
end Planar
end
section
open Set Filter Topology unitInterval Real
namespace Planar
noncomputable section
lemma exp_arg_mul_I {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (Complex.arg z * Complex.I) = z / (‖z‖ : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  rw [eq_div_iff hn, mul_comm]; exact h
theorem Δ_eq_of_slit {γ γ' : C(I, ℂ)} {w w' : ℂ} (h : Avoid γ w) (h' : Avoid γ' w')
    (hγ : γ 0 = γ 1) (hγ' : γ' 0 = γ' 1)
    (hr : ∀ t, (γ' t - w') / (γ t - w) ∈ Complex.slitPlane) : Δ h' = Δ h := by
  set r : I → ℂ := fun t => (γ' t - w') / (γ t - w)
  have hrc : Continuous r :=
    (γ'.continuous.sub continuous_const).div (γ.continuous.sub continuous_const)
      fun t => sub_ne_zero.2 (h.ne t)
  have hφ : Continuous fun t => Complex.arg (r t) :=
    continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (hr t)) hrc.continuousAt
  set Θ : C(I, ℝ) := ⟨fun t => angle h t + Complex.arg (r t), (angle h).continuous.add hφ⟩
  have hΘ : ∀ t, Circle.exp (Θ t) = dirPath h' t := by
    intro t
    apply Circle.coe_injective
    have hne : γ t - w ≠ 0 := sub_ne_zero.2 (h.ne t)
    have hne' : γ' t - w' ≠ 0 := sub_ne_zero.2 (h'.ne t)
    have hrne : r t ≠ 0 := div_ne_zero hne' hne
    have h1 := congrArg (fun z : Circle => (z : ℂ)) (angle_lifts h t)
    simp only [Circle.coe_exp] at h1
    show Complex.exp (↑(angle h t + Complex.arg (r t)) * Complex.I) = (γ' t - w') / (‖γ' t - w'‖ : ℂ)
    rw [show (↑(angle h t + Complex.arg (r t)) : ℂ) * Complex.I =
      ↑(angle h t) * Complex.I + ↑(Complex.arg (r t)) * Complex.I by push_cast; ring,
      Complex.exp_add, h1, exp_arg_mul_I hrne]
    show (γ t - w) / (‖γ t - w‖ : ℂ) * (r t / (‖r t‖ : ℂ)) = _
    have hnr : ‖r t‖ = ‖γ' t - w'‖ / ‖γ t - w‖ := by simp [r, norm_div]
    rw [hnr]
    have hn1 : (‖γ t - w‖ : ℂ) ≠ 0 := by simpa using hne
    have hn2 : (‖γ' t - w'‖ : ℂ) ≠ 0 := by simpa using hne'
    simp only [r]
    push_cast
    field_simp
  rw [Δ_eq_of_lift h' Θ hΘ]
  have hr01 : r 0 = r 1 := by simp [r, hγ, hγ']
  simp only [Θ, ContinuousMap.coe_mk, Δ]
  rw [hr01]; ring
lemma avoid_dist {γ : C(I, ℂ)} {w : ℂ} (h : Avoid γ w) :
    ∃ δ > 0, ∀ t, δ ≤ ‖γ t - w‖ := by
  have hc : Continuous fun t => ‖γ t - w‖ := continuous_norm.comp (γ.continuous.sub continuous_const)
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  exact ⟨‖γ t₀ - w‖, norm_pos_iff.2 (sub_ne_zero.2 (h.ne t₀)), fun t => ht₀ (mem_univ t)⟩
lemma slit_of_small {a b : ℂ} (ha : a ≠ 0) (hb : ‖b‖ < ‖a‖) : (a - b) / a ∈ Complex.slitPlane := by
  rw [sub_div, div_self ha]
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  have hq : ‖b / a‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 ha)]; exact hb
  have := Complex.re_le_norm (b / a)
  simp only [Complex.sub_re, Complex.one_re]
  linarith
theorem Δ_locally_const {γ : C(I, ℂ)} {w : ℂ} (h : Avoid γ w) (hγ : γ 0 = γ 1) :
    ∃ δ > 0, ∀ w', ∀ h' : Avoid γ w', ‖w' - w‖ < δ → Δ h' = Δ h := by
  obtain ⟨δ, hδ, hb⟩ := avoid_dist h
  refine ⟨δ, hδ, fun w' h' hw' => Δ_eq_of_slit h h' hγ hγ fun t => ?_⟩
  have := slit_of_small (a := γ t - w) (b := w' - w) (sub_ne_zero.2 (h.ne t))
    (lt_of_lt_of_le hw' (hb t))
  convert this using 2; ring
end
end Planar
end
section
open Set Filter Topology unitInterval Real
namespace Planar
noncomputable section
def seg (A B : ℂ) : C(I, ℂ) :=
  ⟨fun s => (1 - (s : ℝ)) • A + (s : ℝ) • B, by fun_prop⟩
lemma seg_apply (A B : ℂ) (s : I) : seg A B s = A + (s : ℝ) * (B - A) := by
  simp [seg]; ring
def OffLine (A B q : ℂ) : Prop := ((B - A) / (A - q)).im ≠ 0
lemma offLine_ne {A B q : ℂ} (h : OffLine A B q) : A - q ≠ 0 := by
  intro h0; apply h; simp [h0]
lemma seg_avoid {A B q : ℂ} (h : OffLine A B q) : Avoid (seg A B) q := by
  refine ⟨fun s hs => ?_⟩
  have hA := offLine_ne h
  rw [seg_apply] at hs
  by_cases hs0 : (s : ℝ) = 0
  · rw [hs0] at hs; simp at hs; exact hA (by rw [hs]; ring)
  · apply h
    have : (B - A) / (A - q) = -(1 / (s : ℝ)) := by
      have hsq : A - q = -((s : ℝ) * (B - A)) := by linear_combination hs
      rw [hsq]
      have hBA : B - A ≠ 0 := by
        intro hBA; rw [hBA, mul_zero, neg_zero] at hsq; exact hA hsq
      field_simp
    rw [this]; simp
lemma seg_ratio_slit {A B q : ℂ} (h : OffLine A B q) (s : I) :
    (seg A B s - q) / (A - q) ∈ Complex.slitPlane := by
  have hA := offLine_ne h
  rw [seg_apply, show A + (s : ℝ) * (B - A) - q = (A - q) + (s : ℝ) * (B - A) by ring, add_div,
    div_self hA, mul_div_assoc]
  by_cases hs0 : (s : ℝ) = 0
  · rw [hs0]; simp [Complex.slitPlane]
  · refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
    simp only [Complex.add_im, Complex.one_im, zero_add, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
    exact mul_ne_zero hs0 h
theorem Δ_seg {A B q : ℂ} (h : OffLine A B q) :
    Δ (seg_avoid h) = Complex.arg ((B - q) / (A - q)) := by
  have hA := offLine_ne h
  set r : I → ℂ := fun s => (seg A B s - q) / (A - q)
  have hrc : Continuous r := ((seg A B).continuous.sub continuous_const).div_const _
  have hφ : Continuous fun s => Complex.arg (r s) :=
    continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (seg_ratio_slit h s))
        hrc.continuousAt
  obtain ⟨θA, hθA⟩ := circleExp_surjective (dirC (A - q) hA)
  set Θ : C(I, ℝ) := ⟨fun s => θA + Complex.arg (r s), continuous_const.add hφ⟩
  have hΘ : ∀ s, Circle.exp (Θ s) = dirPath (seg_avoid h) s := by
    intro s
    apply Circle.coe_injective
    have hne : seg A B s - q ≠ 0 := sub_ne_zero.2 ((seg_avoid h).ne s)
    have hrne : r s ≠ 0 := div_ne_zero hne hA
    have h1 := congrArg (fun z : Circle => (z : ℂ)) hθA
    simp only [Circle.coe_exp, coe_dirC] at h1
    show Complex.exp (↑(θA + Complex.arg (r s)) * Complex.I) = (seg A B s - q) / (‖seg A B s - q‖ : ℂ)
    rw [show (↑(θA + Complex.arg (r s)) : ℂ) * Complex.I =
      ↑θA * Complex.I + ↑(Complex.arg (r s)) * Complex.I by push_cast; ring,
      Complex.exp_add, h1, exp_arg_mul_I hrne]
    have hnr : ‖r s‖ = ‖seg A B s - q‖ / ‖A - q‖ := by simp [r, norm_div]
    rw [hnr]
    have hn1 : (‖A - q‖ : ℂ) ≠ 0 := by simpa using hA
    have hn2 : (‖seg A B s - q‖ : ℂ) ≠ 0 := by simpa using hne
    simp only [r]
    push_cast
    field_simp
  rw [Δ_eq_of_lift _ Θ hΘ]
  simp only [Θ, ContinuousMap.coe_mk, r]
  have h0 : seg A B 0 = A := by simp [seg_apply]
  have h1 : seg A B 1 = B := by simp [seg_apply]
  rw [h0, h1, div_self hA, Complex.arg_one]; ring
end
end Planar
end
section
open Set Filter Topology unitInterval Real
namespace Planar
noncomputable section
theorem Δ_slit_formula {γ γ' : C(I, ℂ)} {w w' : ℂ} (h : Avoid γ w) (h' : Avoid γ' w')
    (hr : ∀ t, (γ' t - w') / (γ t - w) ∈ Complex.slitPlane) :
    Δ h' = Δ h + Complex.arg ((γ' 1 - w') / (γ 1 - w)) - Complex.arg ((γ' 0 - w') / (γ 0 - w)) := by
  set r : I → ℂ := fun t => (γ' t - w') / (γ t - w)
  have hrc : Continuous r :=
    (γ'.continuous.sub continuous_const).div (γ.continuous.sub continuous_const)
      fun t => sub_ne_zero.2 (h.ne t)
  have hφ : Continuous fun t => Complex.arg (r t) :=
    continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (hr t)) hrc.continuousAt
  set Θ : C(I, ℝ) := ⟨fun t => angle h t + Complex.arg (r t), (angle h).continuous.add hφ⟩
  have hΘ : ∀ t, Circle.exp (Θ t) = dirPath h' t := by
    intro t
    apply Circle.coe_injective
    have hne : γ t - w ≠ 0 := sub_ne_zero.2 (h.ne t)
    have hne' : γ' t - w' ≠ 0 := sub_ne_zero.2 (h'.ne t)
    have hrne : r t ≠ 0 := div_ne_zero hne' hne
    have h1 := congrArg (fun z : Circle => (z : ℂ)) (angle_lifts h t)
    simp only [Circle.coe_exp] at h1
    show Complex.exp (↑(angle h t + Complex.arg (r t)) * Complex.I) = (γ' t - w') / (‖γ' t - w'‖ : ℂ)
    rw [show (↑(angle h t + Complex.arg (r t)) : ℂ) * Complex.I =
      ↑(angle h t) * Complex.I + ↑(Complex.arg (r t)) * Complex.I by push_cast; ring,
      Complex.exp_add, h1, exp_arg_mul_I hrne]
    show (γ t - w) / (‖γ t - w‖ : ℂ) * (r t / (‖r t‖ : ℂ)) = _
    have hnr : ‖r t‖ = ‖γ' t - w'‖ / ‖γ t - w‖ := by simp [r, norm_div]
    rw [hnr]
    have hn1 : (‖γ t - w‖ : ℂ) ≠ 0 := by simpa using hne
    have hn2 : (‖γ' t - w'‖ : ℂ) ≠ 0 := by simpa using hne'
    simp only [r]
    push_cast
    field_simp
  rw [Δ_eq_of_lift h' Θ hΘ]
  simp only [Θ, ContinuousMap.coe_mk, Δ, r]
  ring
lemma Δ_comp {γ : C(I, ℂ)} {w : ℂ} (h : Avoid γ w) (φ : C(I, I)) (hφ : Avoid (γ.comp φ) w) :
    Δ hφ = angle h (φ 1) - angle h (φ 0) := by
  have := Δ_eq_of_lift hφ ((angle h).comp φ) (fun t => by
    rw [ContinuousMap.comp_apply, angle_lifts]; rfl)
  simpa using this
lemma dirPath_congr {γ γ' : C(I, ℂ)} {w : ℂ} (h : Avoid γ w) (h' : Avoid γ' w) (e : γ = γ') :
    dirPath h = dirPath h' := by subst e; rfl
theorem Δ_trans {a b c : ℂ} (γ₁ : Path a b) (γ₂ : Path b c) {w : ℂ}
    (h₁ : Avoid γ₁.toContinuousMap w) (h₂ : Avoid γ₂.toContinuousMap w)
    (h : Avoid (γ₁.trans γ₂).toContinuousMap w) : Δ h = Δ h₁ + Δ h₂ := by
  set φ₁ : C(I, I) := ⟨fun s => ⟨(s : ℝ) / 2, by constructor <;> [linarith [s.2.1]; linarith [s.2.2]]⟩,
    by fun_prop⟩
  set φ₂ : C(I, I) := ⟨fun s => ⟨(1 + (s : ℝ)) / 2, by constructor <;> [linarith [s.2.1]; linarith [s.2.2]]⟩,
    by fun_prop⟩
  have e1 : (γ₁.trans γ₂).toContinuousMap.comp φ₁ = γ₁.toContinuousMap := by
    ext s
    simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, φ₁, ContinuousMap.coe_mk]
    rw [Path.trans_apply, dif_pos (by show (s : ℝ) / 2 ≤ 1 / 2; linarith [s.2.2])]
    congr 1; ext; simp; ring
  have e2 : (γ₁.trans γ₂).toContinuousMap.comp φ₂ = γ₂.toContinuousMap := by
    ext s
    simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, φ₂, ContinuousMap.coe_mk]
    rw [Path.trans_apply]
    split_ifs with hs
    · have hs0 : (s : ℝ) = 0 := by
        have := s.2.1
        show (s : ℝ) = 0
        have : (1 + (s : ℝ)) / 2 ≤ 1 / 2 := hs
        linarith
      have : s = 0 := Subtype.ext hs0
      subst this
      have key : ∀ p : I, (p : ℝ) = 1 → γ₁ p = γ₂ 0 := fun p hp => by
        rw [show p = 1 from Subtype.ext hp, γ₁.target, γ₂.source]
      exact key _ (by simp)
    · congr 1; ext; simp; ring
  have h1 : Avoid ((γ₁.trans γ₂).toContinuousMap.comp φ₁) w := by rw [e1]; exact h₁
  have h2 : Avoid ((γ₁.trans γ₂).toContinuousMap.comp φ₂) w := by rw [e2]; exact h₂
  have d1 := Δ_comp h φ₁ h1
  have d2 := Δ_comp h φ₂ h2
  have r1 : Δ h₁ = Δ h1 := by
    have := Δ_eq_of_lift h1 (angle h₁) (fun t => by
      rw [angle_lifts, dirPath_congr h₁ h1 e1.symm])
    rw [this]; rfl
  have r2 : Δ h₂ = Δ h2 := by
    have := Δ_eq_of_lift h2 (angle h₂) (fun t => by
      rw [angle_lifts, dirPath_congr h₂ h2 e2.symm])
    rw [this]; rfl
  rw [r1, r2, d1, d2]
  have hφ10 : φ₁ 0 = 0 := by ext; simp [φ₁]
  have hφ11 : φ₁ 1 = φ₂ 0 := by ext; simp [φ₁, φ₂]
  have hφ21 : φ₂ 1 = 1 := by ext; norm_num [φ₂]
  rw [hφ10, hφ11, hφ21, Δ]; ring
end
end Planar
end
section
open Set Filter Topology unitInterval Real
namespace Planar
noncomputable section
def segPath (A B : ℂ) : Path A B := ⟨seg A B, by simp [seg_apply], by simp [seg_apply]⟩
lemma arg_upper {z : ℂ} (hre : z.re < 0) (him : 0 < z.im) : π / 2 < Complex.arg z ∧ Complex.arg z < π := by
  have h1 : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.2 him.le
  have h2 : ¬ |Complex.arg z| ≤ π / 2 := fun h => absurd (Complex.abs_arg_le_pi_div_two_iff.1 h) (by linarith)
  have h3 : Complex.arg z < π := Complex.arg_lt_pi_iff.2 (Or.inr him.ne')
  rw [abs_of_nonneg h1] at h2
  exact ⟨by linarith, h3⟩
lemma arg_lower {z : ℂ} (hre : z.re < 0) (him : z.im < 0) : -π < Complex.arg z ∧ Complex.arg z < -(π / 2) := by
  have h1 : Complex.arg z < 0 := Complex.arg_neg_iff.2 him
  have h2 : ¬ |Complex.arg z| ≤ π / 2 := fun h => absurd (Complex.abs_arg_le_pi_div_two_iff.1 h) (by linarith)
  rw [abs_of_neg h1] at h2
  exact ⟨Complex.neg_pi_lt_arg z, by linarith⟩
lemma abs_arg_small {z : ℂ} (hz : 0 < z.re) : |Complex.arg z| < π / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
end
end Planar
namespace Planar
noncomputable section
def qside (P₁ P₂ : ℂ) (c η : ℝ) : ℂ := P₂ + (c + η * Complex.I) * (P₁ - P₂)
lemma seg_ratio_eq {P₁ P₂ : ℂ} (hd : P₁ - P₂ ≠ 0) (c η : ℝ) (hcη : (c : ℂ) + η * Complex.I ≠ 0) :
    (P₁ - qside P₁ P₂ c η) / (P₂ - qside P₁ P₂ c η) =
      -((1 - c - η * Complex.I) / (c + η * Complex.I)) := by
  simp only [qside]
  field_simp
  ring
lemma ratio_re_im (c η : ℝ) (hcη : 0 < c ^ 2 + η ^ 2) :
    (-((1 - c - η * Complex.I) / (c + η * Complex.I))).re = (η ^ 2 - c * (1 - c)) / (c ^ 2 + η ^ 2) ∧
    (-((1 - c - η * Complex.I) / (c + η * Complex.I))).im = η / (c ^ 2 + η ^ 2) := by
  have hne : (c : ℂ) + η * Complex.I ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h; have h2 := congrArg Complex.im h
    simp at h1 h2; rw [h1, h2] at hcη; norm_num at hcη
  constructor
  · rw [Complex.neg_re, Complex.div_re]
    simp [Complex.normSq_apply]
    field_simp
    ring
  · rw [Complex.neg_im, Complex.div_im]
    simp [Complex.normSq_apply]
    field_simp
    ring
lemma offLine_qside {P₁ P₂ : ℂ} (hd : P₁ - P₂ ≠ 0) {c η : ℝ} (hc : 0 < c) (hη : η ≠ 0) :
    OffLine P₂ P₁ (qside P₁ P₂ c η) := by
  unfold OffLine
  have hcη : (c : ℂ) + η * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have e : (P₁ - P₂) / (P₂ - qside P₁ P₂ c η) = -(1 / (c + η * Complex.I)) := by
    simp only [qside]; field_simp; ring
  rw [e, Complex.neg_im, Complex.div_im]
  simp [Complex.normSq_apply]
  have : 0 < c * c + η * η := by nlinarith [mul_self_nonneg η]
  exact ⟨hη, this.ne'⟩
end
end Planar
end
section
open Set Filter Topology unitInterval Real
namespace Planar
noncomputable section
lemma re_pos_of_small {a b : ℂ} (ha : a ≠ 0) (hb : ‖b‖ < ‖a‖) : 0 < ((a - b) / a).re := by
  rw [sub_div, div_self ha]
  have hq : ‖b / a‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 ha)]; exact hb
  have := Complex.re_le_norm (b / a)
  simp only [Complex.sub_re, Complex.one_re]
  linarith
lemma qside_sub (P₁ P₂ : ℂ) (c η η' : ℝ) :
    qside P₁ P₂ c η - qside P₁ P₂ c η' = ((η - η' : ℝ) * Complex.I) * (P₁ - P₂) := by
  simp only [qside]; push_cast; ring
lemma norm_qside_sub (P₁ P₂ : ℂ) (c η η' : ℝ) :
    ‖qside P₁ P₂ c η - qside P₁ P₂ c η'‖ = |η - η'| * ‖P₁ - P₂‖ := by
  rw [qside_sub, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
theorem jump {P₁ P₂ : ℂ} (arc : Path P₁ P₂) (hd : P₁ - P₂ ≠ 0) {c ρ : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (hρ : 0 < ρ) (harc : ∀ t, ρ ≤ ‖arc t - qside P₁ P₂ c 0‖) :
    ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ →
      ∀ (hp : Avoid (arc.trans (segPath P₂ P₁)).toContinuousMap (qside P₁ P₂ c η))
        (hm : Avoid (arc.trans (segPath P₂ P₁)).toContinuousMap (qside P₁ P₂ c (-η))),
        Δ hp = Δ hm + 2 * π := by
  set N := ‖P₁ - P₂‖
  have hN : 0 < N := norm_pos_iff.2 hd
  have hc : 0 < c * (1 - c) := mul_pos hc0 (by linarith)
  refine ⟨min (c * (1 - c)) (ρ / (3 * N)), lt_min hc (by positivity), fun η hη hη0 hp hm => ?_⟩
  have hη1 : η < c * (1 - c) := lt_of_lt_of_le hη0 (min_le_left _ _)
  have hη2 : η < ρ / (3 * N) := lt_of_lt_of_le hη0 (min_le_right _ _)
  have hη2' : 3 * η * N < ρ := by
    have := (lt_div_iff₀ (by positivity : (0:ℝ) < 3 * N)).1 hη2
    linarith
  have hcc : c * (1 - c) ≤ 1 / 4 := by nlinarith [sq_nonneg (c - 1/2)]
  have hηsq : η ^ 2 < c * (1 - c) := by nlinarith
  set qp := qside P₁ P₂ c η
  set qm := qside P₁ P₂ c (-η)
  have hdp : ∀ t, ρ - η * N ≤ ‖arc t - qp‖ := fun t => by
    have h1 := harc t
    have h2 : ‖qp - qside P₁ P₂ c 0‖ = η * N := by
      rw [norm_qside_sub, sub_zero, abs_of_pos hη]
    have := norm_sub_le_norm_sub_add_norm_sub (arc t) qp (qside P₁ P₂ c 0)
    linarith
  have hdm : ∀ t, ρ - η * N ≤ ‖arc t - qm‖ := fun t => by
    have h1 := harc t
    have h2 : ‖qm - qside P₁ P₂ c 0‖ = η * N := by
      rw [norm_qside_sub, sub_zero, abs_neg, abs_of_pos hη]
    have := norm_sub_le_norm_sub_add_norm_sub (arc t) qm (qside P₁ P₂ c 0)
    linarith
  have hpos : 0 < ρ - η * N := by nlinarith
  have hAp : Avoid arc.toContinuousMap qp := ⟨fun t h => by
    have := hdp t; rw [show arc t - qp = 0 from sub_eq_zero.2 h, norm_zero] at this; linarith⟩
  have hAm : Avoid arc.toContinuousMap qm := ⟨fun t h => by
    have := hdm t; rw [show arc t - qm = 0 from sub_eq_zero.2 h, norm_zero] at this; linarith⟩
  have hOp := offLine_qside (P₁ := P₁) (P₂ := P₂) hd hc0 hη.ne'
  have hOm := offLine_qside (P₁ := P₁) (P₂ := P₂) hd hc0 (neg_ne_zero.2 hη.ne')
  have hSp : Avoid (segPath P₂ P₁).toContinuousMap qp := seg_avoid hOp
  have hSm : Avoid (segPath P₂ P₁).toContinuousMap qm := seg_avoid hOm
  rw [Δ_trans arc (segPath P₂ P₁) hAp hSp hp, Δ_trans arc (segPath P₂ P₁) hAm hSm hm]
  have e1 : Δ hSp = Complex.arg ((P₁ - qp) / (P₂ - qp)) := Δ_seg hOp
  have e2 : Δ hSm = Complex.arg ((P₁ - qm) / (P₂ - qm)) := Δ_seg hOm
  have hcη : ∀ e : ℝ, (c : ℂ) + e * Complex.I ≠ 0 := fun e h => by
    have := congrArg Complex.re h; simp at this; linarith
  rw [seg_ratio_eq hd c η (hcη η)] at e1
  rw [seg_ratio_eq hd c (-η) (hcη (-η))] at e2
  obtain ⟨rp, ip⟩ := ratio_re_im c η (by positivity)
  obtain ⟨rm, im⟩ := ratio_re_im c (-η) (by positivity)
  have hden : 0 < c ^ 2 + η ^ 2 := by positivity
  have hden' : 0 < c ^ 2 + (-η) ^ 2 := by positivity
  obtain ⟨a1, a2⟩ := arg_upper (by rw [rp]; exact div_neg_of_neg_of_pos (by linarith) hden)
    (by rw [ip]; exact div_pos hη hden)
  obtain ⟨b1, b2⟩ := arg_lower (by rw [rm]; exact div_neg_of_neg_of_pos (by nlinarith) hden')
    (by rw [im]; exact div_neg_of_neg_of_pos (by linarith) hden')
  have hr : ∀ t, 0 < ((arc t - qp) / (arc t - qm)).re := fun t => by
    have ha : arc t - qm ≠ 0 := sub_ne_zero.2 (hAm.ne t)
    have hb : ‖qp - qm‖ < ‖arc t - qm‖ := by
      have : ‖qp - qm‖ = 2 * η * N := by
        rw [norm_qside_sub]; rw [show η - -η = 2 * η by ring, abs_of_pos (by linarith)]
      rw [this]; have := hdm t; nlinarith
    have := re_pos_of_small ha hb
    rwa [show arc t - qm - (qp - qm) = arc t - qp by ring] at this
  have harcΔ := Δ_slit_formula hAm hAp (fun t =>
    Complex.mem_slitPlane_iff.2 (Or.inl (hr t)))
  have h1 := abs_arg_small (hr 1)
  have h0 := abs_arg_small (hr 0)
  simp only [Path.coe_toContinuousMap] at harcΔ h1 h0
  rw [harcΔ, e1, e2]
  obtain ⟨kp, hkp⟩ := Δ_loop hp (by simp)
  obtain ⟨km, hkm⟩ := Δ_loop hm (by simp)
  rw [Δ_trans arc (segPath P₂ P₁) hAp hSp hp, e1, harcΔ] at hkp
  rw [Δ_trans arc (segPath P₂ P₁) hAm hSm hm, e2] at hkm
  have hpi := Real.pi_pos
  obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
  obtain ⟨h0a, h0b⟩ := abs_lt.1 h0
  set A1 := Complex.arg ((arc 1 - qp) / (arc 1 - qm))
  set A0 := Complex.arg ((arc 0 - qp) / (arc 0 - qm))
  set m : ℝ := (kp : ℝ) - km
  have hD : m * (2 * π) = A1 - A0 + Complex.arg (-((1 - c - η * Complex.I) / (c + η * Complex.I))) -
      Complex.arg (-((1 - c - (-η : ℝ) * Complex.I) / (c + (-η : ℝ) * Complex.I))) := by
    simp only [m]; linarith [hkp, hkm]
  have hm0 : 0 < m := by
    by_contra hc; push Not at hc
    have : m * (2 * π) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
    linarith
  have hm1 : m < 3 / 2 := by
    by_contra hc; push Not at hc
    have : 3 / 2 * (2 * π) ≤ m * (2 * π) := mul_le_mul_of_nonneg_right hc (by positivity)
    linarith
  have hk : kp - km = 1 := by
    have l1' : 0 < kp - km := by
      have : (0 : ℝ) < (kp : ℝ) - km := hm0
      exact_mod_cast this
    have l2' : kp - km < 2 := by
      have : (kp : ℝ) - km < 2 := by simp only [m] at hm1; linarith
      exact_mod_cast this
    omega
  have hk' : m = 1 := by simp only [m]; exact_mod_cast hk
  rw [hk', one_mul] at hD
  linarith
end
end Planar
end
section
open Set Filter Topology unitInterval Real
namespace Planar
noncomputable section
def W {x : ℂ} (L : Path x x) (q : ℂ) : ℝ :=
  open Classical in if h : Avoid L.toContinuousMap q then Δ h / (2 * π) else 0
lemma W_eq {x : ℂ} (L : Path x x) {q : ℂ} (h : Avoid L.toContinuousMap q) : W L q = Δ h / (2 * π) := by
  simp [W, h]
lemma W_locally_const {x : ℂ} (L : Path x x) {q : ℂ} (h : Avoid L.toContinuousMap q) :
    ∀ᶠ q' in 𝓝 q, W L q' = W L q := by
  obtain ⟨δ, hδ, hloc⟩ := Δ_locally_const h (by simp)
  obtain ⟨δ', hδ', hb⟩ := avoid_dist h
  filter_upwards [Metric.ball_mem_nhds q (lt_min hδ hδ')] with q' hq'
  rw [Metric.mem_ball, dist_eq_norm] at hq'
  have h' : Avoid L.toContinuousMap q' := ⟨fun t ht => by
    have := hb t
    rw [ht] at this
    linarith [lt_of_lt_of_le hq' (min_le_right _ _)]⟩
  rw [W_eq L h', W_eq L h, hloc q' h' (lt_of_lt_of_le hq' (min_le_left _ _))]
theorem W_const_path {x : ℂ} (L : Path x x) {a b : ℝ} (hab : a ≤ b) {c : ℝ → ℂ}
    (hc : ContinuousOn c (Icc a b)) (hav : ∀ s ∈ Icc a b, ∀ t, L t ≠ c s) :
    W L (c a) = W L (c b) := by
  set f : ℝ → ℝ := fun s => W L (c s)
  have hlc : ∀ s ∈ Icc a b, ∀ᶠ s' in 𝓝[Icc a b] s, f s' = f s := fun s hs => by
    have hav' : Avoid L.toContinuousMap (c s) := ⟨fun t => hav s hs t⟩
    exact (hc s hs).eventually (W_locally_const L hav')
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  set g : Icc a b → ℝ := fun s => f s
  have hg : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    have := hlc s s.2
    rw [nhdsWithin_eq_map_subtype_coe s.2, Filter.eventually_map] at this
    exact this
  have := hg.apply_eq_of_isPreconnected isPreconnected_univ (x := ⟨a, left_mem_Icc.2 hab⟩)
    (y := ⟨b, right_mem_Icc.2 hab⟩) (mem_univ _) (mem_univ _)
  exact this
end
end Planar
end
section
open MeasureTheory intervalIntegral Set Filter Topology
open scoped Interval NNReal
namespace GlobalFlow
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {X : ℝ → E → E}
lemma pic_continuous (hX : Continuous fun p : ℝ × E => X p.1 p.2) (y₀ : E) (n : ℕ) :
    Continuous (pic X y₀ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous fun s => X s (pic X y₀ n s) :=
      hX.comp (continuous_id.prodMk ih)
    exact continuous_const.add (continuous_iff_continuousAt.2 fun t =>
      ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).continuousAt)
lemma pic_diff_bound (hX : Continuous fun p : ℝ × E => X p.1 p.2) {L : ℝ≥0}
    (hL : ∀ t, LipschitzWith L (X t)) (y₀ : E) {T M : ℝ} (hM : ∀ s, |s| ≤ T → ‖X s y₀‖ ≤ M)
    (n : ℕ) : ∀ t, |t| ≤ T →
      ‖pic X y₀ (n + 1) t - pic X y₀ n t‖ ≤ M * L ^ n * |t| ^ (n + 1) / (n + 1).factorial := by
  have hM0 : ∀ s, |s| ≤ T → 0 ≤ M := fun s hs => (norm_nonneg _).trans (hM s hs)
  induction n with
  | zero =>
    intro t ht
    simp only [pic, add_sub_cancel_left, pow_zero, mul_one, zero_add, pow_one,
      Nat.factorial_one, Nat.cast_one, div_one]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s => X s y₀) (C := M) (fun s hs => by
        apply hM s
        rw [Set.mem_uIoc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact abs_le.2 ⟨by linarith [neg_abs_le t, abs_nonneg t], h2.trans (le_abs_self t) |>.trans ht⟩
        · exact abs_le.2 ⟨by linarith [neg_abs_le t, ht], by linarith [abs_nonneg t, ht]⟩)
    simpa [abs_sub_comm] using this
  | succ n ih =>
    intro t ht
    have hc : ∀ m, Continuous fun s => X s (pic X y₀ m s) := fun m =>
      hX.comp (continuous_id.prodMk (pic_continuous hX y₀ m))
    have heq : pic X y₀ (n + 2) t - pic X y₀ (n + 1) t =
        ∫ s in (0:ℝ)..t, (X s (pic X y₀ (n + 1) s) - X s (pic X y₀ n s)) := by
      rw [show pic X y₀ (n + 2) t = y₀ + ∫ s in (0:ℝ)..t, X s (pic X y₀ (n + 1) s) from rfl,
        show pic X y₀ (n + 1) t = y₀ + ∫ s in (0:ℝ)..t, X s (pic X y₀ n s) from rfl]
      rw [add_sub_add_left_eq_sub, intervalIntegral.integral_sub
        ((hc (n + 1)).intervalIntegrable _ _) ((hc n).intervalIntegrable _ _)]
    rw [heq]
    have key := intervalIntegral.norm_integral_le_abs_of_norm_le
      (f := fun s => X s (pic X y₀ (n + 1) s) - X s (pic X y₀ n s))
      (g := fun s : ℝ => L * (M * L ^ n * |s| ^ (n + 1) / (n + 1).factorial))
      (a := 0) (b := t) (μ := volume)
      (by
        refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall ?_)
        intro s hs
        rw [Set.mem_uIoc] at hs
        have hst : |s| ≤ |t| := by
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact abs_le.2 ⟨by linarith [abs_nonneg t], h2.trans (le_abs_self t)⟩
          · exact abs_le.2 ⟨by linarith [neg_abs_le t], by linarith [abs_nonneg t]⟩
        calc ‖X s (pic X y₀ (n + 1) s) - X s (pic X y₀ n s)‖
            ≤ L * ‖pic X y₀ (n + 1) s - pic X y₀ n s‖ := by
              rw [← dist_eq_norm, ← dist_eq_norm]; exact (hL s).dist_le_mul _ _
          _ ≤ L * (M * L ^ n * |s| ^ (n + 1) / (n + 1).factorial) := by
              gcongr; exact ih s (hst.trans ht))
      ((by fun_prop : Continuous fun s : ℝ =>
        (L : ℝ) * (M * L ^ n * |s| ^ (n + 1) / (n + 1).factorial)).intervalIntegrable _ _)
    refine key.trans (le_of_eq ?_)
    rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc]
    have hM0' : 0 ≤ M := hM0 0 (by simpa using (abs_nonneg t).trans ht)
    have hpos : ∀ s : ℝ, 0 ≤ (L : ℝ) * (M * L ^ n * |s| ^ (n + 1) / (n + 1).factorial) :=
      fun s => by positivity
    rw [abs_of_nonneg (MeasureTheory.integral_nonneg hpos)]
    have e1 : (∫ s in Ι 0 t, (L : ℝ) * (M * L ^ n * |s| ^ (n + 1) / ((n + 1).factorial : ℝ))) =
        L * M * L ^ n / (n + 1).factorial * ∫ s in Ι 0 t, |s - 0| ^ (n + 1) := by
      rw [← MeasureTheory.integral_const_mul]; congr 1; ext s; simp; ring
    rw [e1, integral_pow_abs_sub_uIoc, sub_zero, Nat.factorial_succ (n + 1)]
    push_cast
    field_simp
    ring
lemma pic_eq_sum (y₀ : E) (N : ℕ) (t : ℝ) :
    pic X y₀ N t = y₀ + ∑ n ∈ Finset.range N, (pic X y₀ (n + 1) t - pic X y₀ n t) := by
  rw [Finset.sum_range_sub (fun n => pic X y₀ n t) N]; simp [pic]
lemma pic_tendstoUniformlyOn (hX : Continuous fun p : ℝ × E => X p.1 p.2) {L : ℝ≥0}
    (hL : ∀ t, LipschitzWith L (X t)) (y₀ : E) (T : ℝ) :
    TendstoUniformlyOn (fun N t => pic X y₀ N t) (sol X y₀) atTop (Icc (-T) T) := by
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    ((hX.comp (continuous_id.prodMk continuous_const)).continuousOn :
      ContinuousOn (fun s => X s y₀) (Icc (-T) T))
  set M := max M0 0
  have hM : ∀ s, |s| ≤ T → ‖X s y₀‖ ≤ M := fun s hs =>
    (hM0 s ⟨by linarith [neg_abs_le s], le_of_abs_le hs⟩).trans (le_max_left _ _)
  set T' := max T 0
  have hbound : ∀ n, ∀ t ∈ Icc (-T) T, ‖pic X y₀ (n + 1) t - pic X y₀ n t‖ ≤
      M * T' * (L * T') ^ n / n.factorial := by
    intro n t ht
    have htT : |t| ≤ T := abs_le.2 ⟨ht.1, ht.2⟩
    refine (pic_diff_bound hX hL y₀ hM n t htT).trans ?_
    have hT' : |t| ≤ T' := htT.trans (le_max_left _ _)
    have hM' : 0 ≤ M := le_max_right _ _
    have hf : (n.factorial : ℝ) ≤ (n + 1).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    have hfp : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    calc M * L ^ n * |t| ^ (n + 1) / (n + 1).factorial
        ≤ M * L ^ n * T' ^ (n + 1) / (n + 1).factorial := by gcongr
      _ ≤ M * L ^ n * T' ^ (n + 1) / n.factorial := by
          apply div_le_div_of_nonneg_left (by positivity) hfp hf
      _ = M * T' * (L * T') ^ n / n.factorial := by ring
  have hsum : Summable fun n : ℕ => M * T' * (L * T') ^ n / n.factorial := by
    have := (Real.summable_pow_div_factorial ((L : ℝ) * T')).mul_left (M * T')
    exact this.congr fun n => by ring
  have hu := tendstoUniformlyOn_tsum_nat hsum hbound
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [hu ε hε] with N hN t ht
  rw [pic_eq_sum]; simp only [sol, dist_add_left]; exact hN t ht
lemma sol_continuous (hX : Continuous fun p : ℝ × E => X p.1 p.2) {L : ℝ≥0}
    (hL : ∀ t, LipschitzWith L (X t)) (y₀ : E) : Continuous (sol X y₀) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hc : ContinuousOn (sol X y₀) (Icc (-(|t| + 1)) (|t| + 1)) :=
    (pic_tendstoUniformlyOn hX hL y₀ (|t| + 1)).continuousOn
      (Frequently.of_forall fun n => (pic_continuous hX y₀ n).continuousOn)
  exact hc.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))
lemma sol_integral (hX : Continuous fun p : ℝ × E => X p.1 p.2) {L : ℝ≥0}
    (hL : ∀ t, LipschitzWith L (X t)) (y₀ : E) (t : ℝ) :
    sol X y₀ t = y₀ + ∫ s in (0:ℝ)..t, X s (sol X y₀ s) := by
  set T := |t| + 1
  have hU := pic_tendstoUniformlyOn hX hL y₀ T
  have htT : t ∈ Icc (-T) T := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hlim1 : Tendsto (fun n => pic X y₀ (n + 1) t) atTop (𝓝 (sol X y₀ t)) :=
    (hU.tendsto_at htT).comp (tendsto_add_atTop_nat 1)
  have hlim2 : Tendsto (fun n => y₀ + ∫ s in (0:ℝ)..t, X s (pic X y₀ n s)) atTop
      (𝓝 (y₀ + ∫ s in (0:ℝ)..t, X s (sol X y₀ s))) := by
    refine tendsto_const_nhds.add ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ : 0 < ε / (((L:ℝ) + 1) * (|t| + 1)) := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.1 hU) _ hδ |> Filter.eventually_atTop.1
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← intervalIntegral.integral_sub]
    · have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun s => X s (pic X y₀ n s) - X s (sol X y₀ s))
        (C := (L:ℝ) * (ε / (((L:ℝ) + 1) * (|t| + 1)))) (fun s hs => by
          have hsT : s ∈ Icc (-T) T := by
            rw [Set.mem_uIoc] at hs
            rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨by linarith [abs_nonneg t], by linarith [le_abs_self t]⟩
            · exact ⟨by linarith [neg_abs_le t], by linarith [abs_nonneg t]⟩
          calc ‖X s (pic X y₀ n s) - X s (sol X y₀ s)‖
              ≤ L * ‖pic X y₀ n s - sol X y₀ s‖ := by
                rw [← dist_eq_norm, ← dist_eq_norm]; exact (hL s).dist_le_mul _ _
            _ ≤ (L:ℝ) * (ε / (((L:ℝ) + 1) * (|t| + 1))) := by
                gcongr
                have := hN n hn s hsT
                rw [dist_comm, dist_eq_norm] at this; exact this.le)
      refine lt_of_le_of_lt hb ?_
      rw [sub_zero]
      set ℓ : ℝ := (L : ℝ)
      have hℓ : 0 ≤ ℓ := L.2
      have hD : 0 < (ℓ + 1) * (|t| + 1) := by positivity
      have hlt : ℓ * |t| < (ℓ + 1) * (|t| + 1) := by nlinarith [abs_nonneg t]
      calc ℓ * (ε / ((ℓ + 1) * (|t| + 1))) * |t|
          = ε * (ℓ * |t| / ((ℓ + 1) * (|t| + 1))) := by ring
        _ < ε * 1 := by
            apply mul_lt_mul_of_pos_left _ hε
            rwa [div_lt_one hD]
        _ = ε := mul_one ε
    · exact ((hX.comp (continuous_id.prodMk (pic_continuous hX y₀ n))).intervalIntegrable _ _)
    · exact ((hX.comp (continuous_id.prodMk (sol_continuous hX hL y₀))).intervalIntegrable _ _)
  have heq : (fun n => pic X y₀ (n + 1) t) = fun n => y₀ + ∫ s in (0:ℝ)..t, X s (pic X y₀ n s) :=
    rfl
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2
theorem global_unique {L : ℝ≥0} (hL : ∀ t, LipschitzWith L (X t)) {f g : ℝ → E}
    (hf : ∀ t, HasDerivAt f (X t (f t)) t) (hg : ∀ t, HasDerivAt g (X t (g t)) t)
    {t₀ : ℝ} (h : f t₀ = g t₀) : f = g := by
  funext t
  have hmem : t ∈ Ioo (t₀ - |t - t₀| - 1) (t₀ + |t - t₀| + 1) :=
    ⟨by linarith [neg_abs_le (t - t₀)], by linarith [le_abs_self (t - t₀)]⟩
  have ht₀ : t₀ ∈ Ioo (t₀ - |t - t₀| - 1) (t₀ + |t - t₀| + 1) :=
    ⟨by linarith [abs_nonneg (t - t₀)], by linarith [abs_nonneg (t - t₀)]⟩
  exact ODE_solution_unique_of_mem_Ioo (s := fun _ => Set.univ) (K := L)
    (fun t _ => (hL t).lipschitzOnWith) ht₀ (fun t _ => ⟨hf t, trivial⟩)
    (fun t _ => ⟨hg t, trivial⟩) h hmem
lemma flow_zero (hX : Continuous fun p : ℝ × E => X p.1 p.2) {L : ℝ≥0}
    (hL : ∀ t, LipschitzWith L (X t)) (y : E) : flow X 0 y = y := by
  simp only [flow]; rw [sol_integral hX hL y 0]; simp
lemma flow_hasDerivAt (hX : Continuous fun p : ℝ × E => X p.1 p.2) {L : ℝ≥0}
    (hL : ∀ t, LipschitzWith L (X t)) (y : E) (t : ℝ) :
    HasDerivAt (fun t => flow X t y) (X t (flow X t y)) t := by
  have hc : Continuous fun s => X s (sol X y s) :=
    hX.comp (continuous_id.prodMk (sol_continuous hX hL y))
  have hd := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add y
  have hfun : (fun t => y + ∫ s in (0:ℝ)..t, X s (sol X y s)) = sol X y :=
    funext fun t => (sol_integral hX hL y t).symm
  rw [hfun] at hd
  exact hd
lemma eq_flow (hX : Continuous fun p : ℝ × E => X p.1 p.2) {L : ℝ≥0}
    (hL : ∀ t, LipschitzWith L (X t)) {f : ℝ → E} (hf : ∀ t, HasDerivAt f (X t (f t)) t) (t : ℝ) :
    f t = flow X t (f 0) := by
  have := global_unique hL hf (flow_hasDerivAt hX hL (f 0)) (t₀ := 0)
    (by rw [flow_zero hX hL])
  exact congrFun this t
lemma flow_dist_le_pos (hX : Continuous fun p : ℝ × E => X p.1 p.2) {L : ℝ≥0}
    (hL : ∀ t, LipschitzWith L (X t)) (y y' : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (flow X t y) (flow X t y') ≤ dist y y' * Real.exp (L * t) := by
  have hc : ∀ y, Continuous fun t => flow X t y := fun y =>
    continuous_iff_continuousAt.2 fun t => (flow_hasDerivAt hX hL y t).continuousAt
  have := dist_le_of_trajectories_ODE (v := X) (K := L) (a := 0) (b := t) hL
    (hc y).continuousOn (fun s _ => (flow_hasDerivAt hX hL y s).hasDerivWithinAt)
    (hc y').continuousOn (fun s _ => (flow_hasDerivAt hX hL y' s).hasDerivWithinAt)
    (by rw [flow_zero hX hL, flow_zero hX hL]) t ⟨ht, le_rfl⟩
  simpa using this
theorem flow_continuous (hX : Continuous fun p : ℝ × E => X p.1 p.2) {L : ℝ≥0}
    (hL : ∀ t, LipschitzWith L (X t)) (t : ℝ) : Continuous (flow X t) := by
  rcases le_total 0 t with ht | ht
  · refine (LipschitzWith.of_dist_le_mul fun y y' => ?_ :
      LipschitzWith ⟨Real.exp (L * t), (Real.exp_pos _).le⟩ (flow X t)).continuous
    rw [mul_comm]; exact flow_dist_le_pos hX hL y y' ht
  · -- reverse time: `s ↦ flow X (-s) y` solves the reversed field
    set Xr : ℝ → E → E := fun s y => -X (-s) y
    have hXr : Continuous fun p : ℝ × E => Xr p.1 p.2 :=
      (hX.comp (continuous_fst.neg.prodMk continuous_snd)).neg
    have hLr : ∀ s, LipschitzWith L (Xr s) := fun s =>
      LipschitzWith.of_dist_le_mul fun a b => by
        simp only [Xr, dist_neg_neg]; exact (hL (-s)).dist_le_mul a b
    have hrev : ∀ y, (fun s => flow X (-s) y) = fun s => flow Xr s y := by
      intro y
      refine global_unique hLr (fun s => ?_) (flow_hasDerivAt hXr hLr y) (t₀ := 0)
        (by simp [flow_zero hX hL, flow_zero hXr hLr])
      have := (flow_hasDerivAt hX hL y (-s)).scomp s (hasDerivAt_neg s)
      exact this.congr_deriv (by simp [Xr])
    have : flow X t = flow Xr (-t) := funext fun y => by
      have := congrFun (hrev y) (-t); simpa using this
    rw [this]
    refine (LipschitzWith.of_dist_le_mul fun y y' => ?_ :
      LipschitzWith ⟨Real.exp (L * (-t)), (Real.exp_pos _).le⟩ (flow Xr (-t))).continuous
    rw [mul_comm]; exact flow_dist_le_pos hXr hLr y y' (by linarith)
end
end GlobalFlow
end
section
open Set Filter Topology unitInterval Real
open scoped NNReal
namespace Planar
noncomputable section
namespace LField
variable (V : LField)
lemma cont : Continuous fun p : ℝ × ℂ => (fun _ : ℝ => V.X) p.1 p.2 :=
  V.lip.continuous.comp continuous_snd
lemma lipt : ∀ t : ℝ, LipschitzWith V.L ((fun _ : ℝ => V.X) t) := fun _ => V.lip
lemma M_nonneg : 0 ≤ V.M := (norm_nonneg _).trans (V.bdd 0)
lemma Fl_zero (z : ℂ) : V.Fl 0 z = z := GlobalFlow.flow_zero V.cont V.lipt z
lemma Fl_deriv (z : ℂ) (t : ℝ) : HasDerivAt (fun t => V.Fl t z) (V.X (V.Fl t z)) t :=
  GlobalFlow.flow_hasDerivAt V.cont V.lipt z t
lemma Fl_add (s t : ℝ) (z : ℂ) : V.Fl (s + t) z = V.Fl t (V.Fl s z) := by
  have hf : ∀ t, HasDerivAt (fun t => V.Fl (s + t) z) (V.X (V.Fl (s + t) z)) t :=
    fun t => (V.Fl_deriv z (s + t)).comp_const_add s t
  have := GlobalFlow.eq_flow V.cont V.lipt hf t
  rw [add_zero] at this
  exact this
lemma Fl_continuous_t (z : ℂ) : Continuous fun t => V.Fl t z :=
  continuous_iff_continuousAt.2 fun t => (V.Fl_deriv z t).continuousAt
lemma Fl_continuous_z (t : ℝ) : Continuous (V.Fl t) :=
  GlobalFlow.flow_continuous V.cont V.lipt t
lemma Fl_dist (z : ℂ) (s t : ℝ) : ‖V.Fl t z - V.Fl s z‖ ≤ V.M * |t - s| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => V.Fl t z)
    (f' := fun t => V.X (V.Fl t z)) (s := univ) (fun t _ => (V.Fl_deriv z t).hasDerivWithinAt)
    (fun t _ => V.bdd _) convex_univ (mem_univ s) (mem_univ t)
  simpa [Real.norm_eq_abs] using this
lemma Fl_dist0 (z : ℂ) (t : ℝ) : ‖V.Fl t z - z‖ ≤ V.M * |t| := by
  have := V.Fl_dist z 0 t
  rwa [V.Fl_zero, sub_zero] at this
theorem Fl_continuous : Continuous fun p : ℝ × ℂ => V.Fl p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, z₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hc := (V.Fl_continuous_z t₀).continuousAt (x := z₀)
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hδ'⟩ := hc (ε / 2) (by positivity)
  refine ⟨min δ (ε / (2 * (V.M + 1))), lt_min hδ (by have := V.M_nonneg; positivity), ?_⟩
  rintro ⟨t, z⟩ hd
  have h1 : dist z z₀ < δ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hd (min_le_left _ _))
  have h2 : dist t t₀ < ε / (2 * (V.M + 1)) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hd (min_le_right _ _))
  simp only at h1 h2 ⊢
  have e : V.Fl t z = V.Fl (t - t₀) (V.Fl t₀ z) := by rw [← V.Fl_add]; ring_nf
  rw [e, dist_eq_norm]
  have a1 := V.Fl_dist0 (V.Fl t₀ z) (t - t₀)
  have a2 := hδ' h1
  rw [dist_eq_norm] at a2
  rw [Real.dist_eq] at h2
  have hM := V.M_nonneg
  have a3 : V.M * |t - t₀| ≤ ε / 2 := by
    have : V.M * |t - t₀| ≤ (V.M + 1) * |t - t₀| := by nlinarith [abs_nonneg (t - t₀)]
    have h2' : (V.M + 1) * |t - t₀| < ε / 2 := by
      rw [lt_div_iff₀ (by positivity)] at h2
      nlinarith
    linarith
  calc ‖V.Fl (t - t₀) (V.Fl t₀ z) - V.Fl t₀ z₀‖
      ≤ ‖V.Fl (t - t₀) (V.Fl t₀ z) - V.Fl t₀ z‖ + ‖V.Fl t₀ z - V.Fl t₀ z₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by linarith
lemma Fl_continuous_comp {α : Type*} [TopologicalSpace α] {f : α → ℝ} {g : α → ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => V.Fl (f a) (g a) :=
  V.Fl_continuous.comp (hf.prodMk hg)
def neg : LField where
  X z := -V.X z
  L := V.L
  lip := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_neg_neg]; exact V.lip.dist_le_mul a b
  M := V.M
  bdd z := by rw [norm_neg]; exact V.bdd z
lemma neg_Fl (t : ℝ) (z : ℂ) : V.neg.Fl t z = V.Fl (-t) z := by
  have hf : ∀ t, HasDerivAt (fun t => V.Fl (-t) z) (V.neg.X (V.Fl (-t) z)) t := fun t => by
    have h := (V.Fl_deriv z (-t)).scomp t (hasDerivAt_neg t)
    simp only [Function.comp_def, neg_one_smul] at h
    exact h
  have := GlobalFlow.eq_flow V.neg.cont V.neg.lipt hf t
  simp only [neg_zero, V.Fl_zero] at this
  exact this.symm
lemma Fl_periodic {z : ℂ} {T : ℝ} (h : V.Fl T z = z) (t : ℝ) : V.Fl (t + T) z = V.Fl t z := by
  rw [add_comm, V.Fl_add, h]
lemma Fl_periodic_int {z : ℂ} {T : ℝ} (h : V.Fl T z = z) (t : ℝ) (n : ℕ) :
    V.Fl (t + n * T) z = V.Fl t z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show t + ((n + 1 : ℕ) : ℝ) * T = (t + n * T) + T by push_cast; ring, V.Fl_periodic h, ih]
lemma Fl_eq_shift {z : ℂ} {s t : ℝ} (h : V.Fl s z = V.Fl t z) (r : ℝ) :
    V.Fl (r + (s - t)) z = V.Fl r z := by
  rw [show r + (s - t) = s + (r - t) by ring, V.Fl_add, h, ← V.Fl_add]
  ring_nf
end LField
end
end Planar
end
section
open Set Filter Topology unitInterval Real
open scoped NNReal
namespace Planar
noncomputable section
structure Trans (V : LField) where
  a : ℂ
  u : ℂ
  hu : u ≠ 0
  tr : ∀ s ∈ Icc (0:ℝ) 1, 0 < (V.X (a + (s : ℂ) * u) / u).im
namespace Trans
variable {V : LField} (T : Trans V)
def ζ (z : ℂ) : ℂ := (z - T.a) / T.u
def hn (z : ℂ) : ℝ := (T.ζ z).im
def sp (z : ℂ) : ℝ := (T.ζ z).re
def pt (s : ℝ) : ℂ := T.a + (s : ℂ) * T.u
def mem (z : ℂ) : Prop := T.hn z = 0 ∧ T.sp z ∈ Icc (0:ℝ) 1
lemma ζ_pt (s : ℝ) : T.ζ (T.pt s) = s := by
  simp only [ζ, pt, add_sub_cancel_left]; field_simp [T.hu]
lemma hn_pt (s : ℝ) : T.hn (T.pt s) = 0 := by simp [hn, ζ_pt]
lemma sp_pt (s : ℝ) : T.sp (T.pt s) = s := by simp [sp, ζ_pt]
lemma eq_pt {z : ℂ} (h : T.hn z = 0) : z = T.pt (T.sp z) := by
  have e : T.ζ z = (T.sp z : ℂ) := Complex.ext (by simp [sp]) (by simp [h.symm, hn])
  simp only [pt]
  rw [← e]; simp only [ζ]; field_simp [T.hu]; ring
lemma mem_iff (z : ℂ) : T.mem z ↔ ∃ s ∈ Icc (0:ℝ) 1, z = T.pt s := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨_, h2, T.eq_pt h1⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨T.hn_pt s, by rw [T.sp_pt]; exact hs⟩
lemma ζ_continuous : Continuous T.ζ := (continuous_id.sub continuous_const).div_const _
lemma hn_continuous : Continuous T.hn := Complex.continuous_im.comp T.ζ_continuous
lemma sp_continuous : Continuous T.sp := Complex.continuous_re.comp T.ζ_continuous
lemma isClosed_mem : IsClosed {z | T.mem z} :=
  (isClosed_eq T.hn_continuous continuous_const).inter
    (isClosed_Icc.preimage T.sp_continuous)
lemma norm_ζ_sub (z w : ℂ) : ‖T.ζ z - T.ζ w‖ = ‖z - w‖ / ‖T.u‖ := by
  simp only [ζ]; rw [← sub_div, norm_div]; ring_nf
lemma abs_sp_sub (z w : ℂ) : |T.sp z - T.sp w| ≤ ‖z - w‖ / ‖T.u‖ := by
  rw [← T.norm_ζ_sub]; simp only [sp, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
lemma hn_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (fun t => T.hn (V.Fl t z)) ((V.X (V.Fl t z) / T.u).im) t := by
  have h := ((V.Fl_deriv z t).sub_const T.a).div_const T.u
  have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  rw [Complex.imCLM_apply] at this
  exact this
structure Box (T : Trans V) where
  r : ℝ
  m : ℝ
  hr : 0 < r
  hm : 0 < m
  tr : ∀ z s, s ∈ Icc (0:ℝ) 1 → ‖z - T.pt s‖ < r → m ≤ (V.X z / T.u).im
lemma Box.exists' : Nonempty (Box T) := by
  set g : ℝ → ℝ := fun s => (V.X (T.pt s) / T.u).im
  have hg : Continuous g := Complex.continuous_im.comp
    ((V.lip.continuous.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const))).div_const _)
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    hg.continuousOn
  have hm₀ : 0 < g s₀ := T.tr s₀ hs₀
  set m₀ := g s₀
  have hu : 0 < ‖T.u‖ := norm_pos_iff.2 T.hu
  refine ⟨⟨m₀ * ‖T.u‖ / (2 * (V.L + 1)), m₀ / 2, by positivity, by positivity, ?_⟩⟩
  intro z s hs hz
  have h1 : m₀ ≤ g s := hmin hs
  have h2 : |(V.X z / T.u).im - g s| ≤ V.L * ‖z - T.pt s‖ / ‖T.u‖ := by
    simp only [g]
    rw [← Complex.sub_im, ← sub_div]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_div]
    gcongr
    have := V.lip.dist_le_mul z (T.pt s)
    rwa [dist_eq_norm, dist_eq_norm] at this
  have h3 : V.L * ‖z - T.pt s‖ / ‖T.u‖ ≤ m₀ / 2 := by
    rw [div_le_iff₀ hu]
    have hL : (0:ℝ) ≤ V.L := V.L.2
    have : V.L * ‖z - T.pt s‖ ≤ V.L * (m₀ * ‖T.u‖ / (2 * (V.L + 1))) :=
      mul_le_mul_of_nonneg_left hz.le hL
    have h4 : V.L * (m₀ * ‖T.u‖ / (2 * (V.L + 1))) ≤ m₀ / 2 * ‖T.u‖ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hm₀ hu]
    linarith
  have := (abs_le.1 h2).1
  linarith
variable {T}
def Box.τ (B : Box T) : ℝ := B.r / (2 * (V.M + 1))
lemma Box.τ_pos (B : Box T) : 0 < B.τ := by
  have := V.M_nonneg; have := B.hr; unfold Box.τ; positivity
lemma Box.Mτ (B : Box T) : V.M * B.τ < B.r / 2 := by
  have := V.M_nonneg; have := B.hr
  unfold Box.τ
  rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith
lemma Box.hn_incr (B : Box T) {z : ℂ} {t₀ s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0:ℝ) 1)
    (h₀ : ‖V.Fl t₀ z - T.pt s₀‖ < B.r / 2) {t t' : ℝ} (ht : t ∈ Icc (t₀ - B.τ) (t₀ + B.τ))
    (ht' : t' ∈ Icc (t₀ - B.τ) (t₀ + B.τ)) (htt : t' ≤ t) :
    B.m * (t - t') ≤ T.hn (V.Fl t z) - T.hn (V.Fl t' z) := by
  have hD : ∀ x ∈ Icc (t₀ - B.τ) (t₀ + B.τ), B.m ≤ (V.X (V.Fl x z) / T.u).im := by
    intro x hx
    apply B.tr _ s₀ hs₀
    have h1 := V.Fl_dist z t₀ x
    have h2 : |x - t₀| ≤ B.τ := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h3 : V.M * |x - t₀| ≤ V.M * B.τ := mul_le_mul_of_nonneg_left h2 V.M_nonneg
    have := B.Mτ
    calc ‖V.Fl x z - T.pt s₀‖ ≤ ‖V.Fl x z - V.Fl t₀ z‖ + ‖V.Fl t₀ z - T.pt s₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < B.r := by linarith
  refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv
    (fun x _ => (T.hn_deriv z x).continuousAt.continuousWithinAt)
    (fun x _ => (T.hn_deriv z x).differentiableAt.differentiableWithinAt) ?_ t' ht' t ht htt
  intro x hx
  rw [interior_Icc] at hx
  rw [(T.hn_deriv z x).deriv]
  exact hD x (Ioo_subset_Icc_self hx)
lemma Box.after (B : Box T) {z : ℂ} {t₀ : ℝ} (h : T.mem (V.Fl t₀ z)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτ' : τ ≤ B.τ) : B.m * τ ≤ T.hn (V.Fl (t₀ + τ) z) := by
  obtain ⟨s₀, hs₀, he⟩ := (T.mem_iff _).1 h
  have h0 : ‖V.Fl t₀ z - T.pt s₀‖ < B.r / 2 := by rw [he, sub_self, norm_zero]; linarith [B.hr]
  have := B.hn_incr hs₀ h0 (t := t₀ + τ) (t' := t₀) ⟨by linarith [B.τ_pos], by linarith⟩
    ⟨by linarith [B.τ_pos], by linarith [B.τ_pos]⟩ (by linarith)
  rw [h.1] at this
  simpa using this
lemma Box.before (B : Box T) {z : ℂ} {t₀ : ℝ} (h : T.mem (V.Fl t₀ z)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτ' : τ ≤ B.τ) : T.hn (V.Fl (t₀ - τ) z) ≤ -(B.m * τ) := by
  obtain ⟨s₀, hs₀, he⟩ := (T.mem_iff _).1 h
  have h0 : ‖V.Fl t₀ z - T.pt s₀‖ < B.r / 2 := by rw [he, sub_self, norm_zero]; linarith [B.hr]
  have := B.hn_incr hs₀ h0 (t := t₀) (t' := t₀ - τ) ⟨by linarith [B.τ_pos], by linarith [B.τ_pos]⟩
    ⟨by linarith, by linarith [B.τ_pos]⟩ (by linarith)
  rw [h.1] at this
  linarith
lemma Box.after_pos (B : Box T) {z : ℂ} {t₀ : ℝ} (h : T.mem (V.Fl t₀ z)) {τ : ℝ} (hτ : 0 < τ)
    (hτ' : τ ≤ B.τ) : 0 < T.hn (V.Fl (t₀ + τ) z) :=
  lt_of_lt_of_le (mul_pos B.hm hτ) (B.after h hτ.le hτ')
lemma Box.before_neg (B : Box T) {z : ℂ} {t₀ : ℝ} (h : T.mem (V.Fl t₀ z)) {τ : ℝ} (hτ : 0 < τ)
    (hτ' : τ ≤ B.τ) : T.hn (V.Fl (t₀ - τ) z) < 0 := by
  have := B.before h hτ.le hτ'
  have := mul_pos B.hm hτ
  linarith
lemma Box.sep (B : Box T) {z : ℂ} {t₀ t : ℝ} (h₀ : T.mem (V.Fl t₀ z)) (h : T.mem (V.Fl t z))
    (hne : t ≠ t₀) : B.τ < |t - t₀| := by
  by_contra hc
  push Not at hc
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := B.before_neg h₀ (τ := t₀ - t) (by linarith) (by rw [abs_sub_comm, abs_of_pos (by linarith)] at hc; exact hc)
    rw [show t₀ - (t₀ - t) = t by ring, h.1] at this
    exact lt_irrefl _ this
  · have := B.after_pos h₀ (τ := t - t₀) (by linarith) (by rw [abs_of_pos (by linarith)] at hc; exact hc)
    rw [show t₀ + (t - t₀) = t by ring, h.1] at this
    exact lt_irrefl _ this
lemma Box.exists_pred (B : Box T) {z : ℂ} {t₀ t₂ : ℝ} (h₀ : T.mem (V.Fl t₀ z))
    (h₂ : T.mem (V.Fl t₂ z)) (hlt : t₀ < t₂) :
    ∃ t₁, t₀ ≤ t₁ ∧ t₁ < t₂ ∧ T.mem (V.Fl t₁ z) ∧ ∀ t ∈ Ioo t₁ t₂, ¬ T.mem (V.Fl t z) := by
  have hsep := B.sep h₀ h₂ hlt.ne'
  rw [abs_of_pos (by linarith)] at hsep
  set S := {t ∈ Icc t₀ (t₂ - B.τ) | T.mem (V.Fl t z)}
  have hS : IsCompact S := isCompact_Icc.inter_right
    (T.isClosed_mem.preimage (V.Fl_continuous_t z))
  have hne : S.Nonempty := ⟨t₀, ⟨le_rfl, by linarith⟩, h₀⟩
  set t₁ := sSup S
  have ht₁ : t₁ ∈ S := hS.sSup_mem hne
  refine ⟨t₁, ht₁.1.1, by linarith [ht₁.1.2, B.τ_pos], ht₁.2, fun t ht hm => ?_⟩
  by_cases hle : t ≤ t₂ - B.τ
  · have : t ∈ S := ⟨⟨by linarith [ht.1, ht₁.1.1], hle⟩, hm⟩
    have := le_csSup hS.bddAbove this
    linarith [ht.1]
  · have := B.sep h₂ hm (by linarith [ht.2])
    rw [abs_of_neg (by linarith [ht.2])] at this
    linarith
lemma Box.exists_first (B : Box T) {z : ℂ} {t₂ tb : ℝ} (P : ℝ → Prop) (hP : IsClosed {t | P t})
    (h₂ : T.mem (V.Fl t₂ z)) (hb : T.mem (V.Fl tb z) ∧ P tb) (hlt : t₂ < tb) :
    ∃ t₃, t₂ < t₃ ∧ T.mem (V.Fl t₃ z) ∧ P t₃ ∧
      ∀ t ∈ Ioo t₂ t₃, ¬ (T.mem (V.Fl t z) ∧ P t) := by
  have hsep := B.sep h₂ hb.1 hlt.ne'
  rw [abs_of_pos (by linarith)] at hsep
  set S := {t ∈ Icc (t₂ + B.τ) tb | T.mem (V.Fl t z) ∧ P t}
  have hS : IsCompact S := isCompact_Icc.inter_right
    ((T.isClosed_mem.preimage (V.Fl_continuous_t z)).inter hP)
  have hne : S.Nonempty := ⟨tb, ⟨by linarith, le_rfl⟩, hb⟩
  set t₃ := sInf S
  have ht₃ : t₃ ∈ S := hS.sInf_mem hne
  refine ⟨t₃, by linarith [ht₃.1.1, B.τ_pos], ht₃.2.1, ht₃.2.2, fun t ht hm => ?_⟩
  by_cases hle : t₂ + B.τ ≤ t
  · have : t ∈ S := ⟨⟨hle, by linarith [ht.2, ht₃.1.2]⟩, hm⟩
    have := csInf_le hS.bddBelow this
    linarith [ht.2]
  · have := B.sep h₂ hm.1 (by linarith [ht.1])
    rw [abs_of_pos (by linarith [ht.1])] at this
    linarith
lemma Box.cross_near (B : Box T) {w : ℂ} (hw : T.hn w = 0) (hw' : T.sp w ∈ Ioo (0:ℝ) 1) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ y in 𝓝 w, ∃ τ, |τ| < ε ∧ T.mem (V.Fl τ y) ∧ ‖V.Fl τ y - w‖ < ε := by
  have hu : 0 < ‖T.u‖ := norm_pos_iff.2 T.hu
  set ε' := min ε (min (T.sp w) (1 - T.sp w) * ‖T.u‖)
  have hε' : 0 < ε' := lt_min hε (mul_pos (lt_min hw'.1 (by linarith [hw'.2])) hu)
  set τ₁ := min B.τ (ε' / (2 * (V.M + 1)))
  have hM := V.M_nonneg
  have hτ₁ : 0 < τ₁ := lt_min B.τ_pos (by positivity)
  have hτ₁B : τ₁ ≤ B.τ := min_le_left _ _
  have hMτ : V.M * τ₁ < ε' / 2 := by
    have : τ₁ ≤ ε' / (2 * (V.M + 1)) := min_le_right _ _
    have h2 : V.M * τ₁ ≤ V.M * (ε' / (2 * (V.M + 1))) := mul_le_mul_of_nonneg_left this hM
    have h3 : V.M * (ε' / (2 * (V.M + 1))) < ε' / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hwm : T.mem (V.Fl 0 w) := by rw [V.Fl_zero]; exact ⟨hw, Ioo_subset_Icc_self hw'⟩
  have hp : 0 < T.hn (V.Fl τ₁ w) := by
    have := B.after_pos hwm hτ₁ hτ₁B; rwa [zero_add] at this
  have hn : T.hn (V.Fl (-τ₁) w) < 0 := by
    have := B.before_neg hwm hτ₁ hτ₁B; rwa [zero_sub] at this
  have e1 : ∀ᶠ y in 𝓝 w, 0 < T.hn (V.Fl τ₁ y) :=
    ((T.hn_continuous.comp (V.Fl_continuous_z τ₁)).continuousAt).eventually (lt_mem_nhds hp)
  have e2 : ∀ᶠ y in 𝓝 w, T.hn (V.Fl (-τ₁) y) < 0 :=
    ((T.hn_continuous.comp (V.Fl_continuous_z (-τ₁))).continuousAt).eventually (gt_mem_nhds hn)
  have e3 : ∀ᶠ y in 𝓝 w, ‖y - w‖ < ε' / 2 := by
    have := Metric.ball_mem_nhds w (half_pos hε')
    filter_upwards [this] with y hy
    rwa [Metric.mem_ball, dist_eq_norm] at hy
  filter_upwards [e1, e2, e3] with y hy1 hy2 hy3
  obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc (by linarith : -τ₁ ≤ τ₁)
    ((T.hn_continuous.comp (V.Fl_continuous_t y)).continuousOn) ⟨hy2.le, hy1.le⟩
  have hτa : |τ| ≤ τ₁ := abs_le.2 ⟨hτ.1, hτ.2⟩
  have hd : ‖V.Fl τ y - w‖ < ε' := by
    have h1 := V.Fl_dist0 y τ
    have h2 : V.M * |τ| ≤ V.M * τ₁ := mul_le_mul_of_nonneg_left hτa hM
    calc ‖V.Fl τ y - w‖ ≤ ‖V.Fl τ y - y‖ + ‖y - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε' := by linarith
  have hτ₁ε : τ₁ < ε := by
    have h1 : τ₁ ≤ ε' / (2 * (V.M + 1)) := min_le_right _ _
    have h2 : ε' / (2 * (V.M + 1)) ≤ ε' / 2 :=
      div_le_div_of_nonneg_left hε'.le (by norm_num) (by linarith)
    have h3 : ε' ≤ ε := min_le_left _ _
    linarith
  refine ⟨τ, lt_of_le_of_lt hτa hτ₁ε, ⟨hτ0, ?_⟩, lt_of_lt_of_le hd (min_le_left _ _)⟩
  · have h1 := T.abs_sp_sub (V.Fl τ y) w
    have h2 : ‖V.Fl τ y - w‖ / ‖T.u‖ < min (T.sp w) (1 - T.sp w) := by
      rw [div_lt_iff₀ hu]
      exact lt_of_lt_of_le hd (min_le_right _ _)
    have h3 := (abs_lt.1 (lt_of_le_of_lt h1 h2))
    constructor
    · linarith [min_le_left (T.sp w) (1 - T.sp w)]
    · linarith [min_le_right (T.sp w) (1 - T.sp w)]
end Trans
end
end Planar
end
section
open Set Filter Topology unitInterval Real
namespace Planar
noncomputable section
def lerp (A B : ℂ) (θ : ℝ) : ℂ := A + (θ : ℂ) * (B - A)
lemma lerp_continuous (A B : ℂ) : Continuous (lerp A B) := by unfold lerp; fun_prop
lemma W_lerp {x : ℂ} (L : Path x x) {A B : ℂ} (h : ∀ θ ∈ Icc (0:ℝ) 1, ∀ t, L t ≠ lerp A B θ) :
    W L A = W L B := by
  have := W_const_path L zero_le_one (lerp_continuous A B).continuousOn h
  simpa [lerp] using this
lemma norm_lerp_sub_lt {A B q : ℂ} {ρ θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (hA : ‖A - q‖ < ρ)
    (hB : ‖B - q‖ < ρ) : ‖lerp A B θ - q‖ < ρ := by
  have e : lerp A B θ - q = ((1 - θ : ℝ) : ℂ) * (A - q) + (θ : ℂ) * (B - q) := by
    simp only [lerp]; push_cast; ring
  rw [e]
  have h1 : ‖((1 - θ : ℝ) : ℂ) * (A - q)‖ = (1 - θ) * ‖A - q‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hθ.2])]
  have h2 : ‖(θ : ℂ) * (B - q)‖ = θ * ‖B - q‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ.1]
  calc ‖((1 - θ : ℝ) : ℂ) * (A - q) + (θ : ℂ) * (B - q)‖
      ≤ (1 - θ) * ‖A - q‖ + θ * ‖B - q‖ := by rw [← h1, ← h2]; exact norm_add_le _ _
    _ < ρ := by
      rcases eq_or_lt_of_le hθ.1 with e0 | hθ0
      · rw [← e0]; simpa using hA
      · nlinarith [hθ.2, norm_nonneg (A - q)]
lemma exists_pos_dist {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {α β γ δ : ℝ}
    (h : ∀ t ∈ Icc α β, ∀ c ∈ Icc γ δ, f t ≠ g c) :
    ∃ ρ > 0, ∀ t ∈ Icc α β, ∀ c ∈ Icc γ δ, ρ ≤ ‖f t - g c‖ := by
  set S := Icc α β ×ˢ Icc γ δ
  by_cases hne : S.Nonempty
  · have hF : Continuous fun p : ℝ × ℝ => ‖f p.1 - g p.2‖ :=
      continuous_norm.comp ((hf.comp continuous_fst).sub (hg.comp continuous_snd))
    obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hne hF.continuousOn
    refine ⟨‖f p.1 - g p.2‖, norm_pos_iff.2 (sub_ne_zero.2 (h _ hp.1 _ hp.2)), ?_⟩
    intro t ht c hc
    exact hmin (show (t, c) ∈ S from ⟨ht, hc⟩)
  · refine ⟨1, one_pos, fun t ht c hc => absurd ⟨(t, c), ⟨ht, hc⟩⟩ hne⟩
lemma qside_sub_qside (P₁ P₂ : ℂ) (c e c' e' : ℝ) :
    qside P₁ P₂ c e - qside P₁ P₂ c' e' = (((c - c' : ℝ) : ℂ) + ((e - e' : ℝ) : ℂ) * Complex.I) * (P₁ - P₂) := by
  simp only [qside]; push_cast; ring
lemma norm_qside_sub_le (P₁ P₂ : ℂ) (c e c' e' : ℝ) :
    ‖qside P₁ P₂ c e - qside P₁ P₂ c' e'‖ ≤ (|c - c'| + |e - e'|) * ‖P₁ - P₂‖ := by
  rw [qside_sub_qside, norm_mul]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
lemma qside_zero (P₁ P₂ : ℂ) : qside P₁ P₂ 0 0 = P₂ := by simp [qside]
lemma qside_one (P₁ P₂ : ℂ) : qside P₁ P₂ 1 0 = P₁ := by simp [qside]
lemma lerp_qside (P₁ P₂ : ℂ) (c e c' e' θ : ℝ) :
    lerp (qside P₁ P₂ c e) (qside P₁ P₂ c' e') θ = qside P₁ P₂ (c + θ * (c' - c)) (e + θ * (e' - e)) := by
  simp only [lerp, qside]; push_cast; ring
namespace LField
variable (V : LField)
def orbArc (t₁ t₂ : ℝ) (z : ℂ) : Path (V.Fl t₁ z) (V.Fl t₂ z) where
  toFun θ := V.Fl (t₁ + (θ : ℝ) * (t₂ - t₁)) z
  continuous_toFun := V.Fl_continuous_comp (by fun_prop) continuous_const
  source' := by simp
  target' := by simp
lemma orbArc_apply (t₁ t₂ : ℝ) (z : ℂ) (θ : I) :
    V.orbArc t₁ t₂ z θ = V.Fl (t₁ + (θ : ℝ) * (t₂ - t₁)) z := rfl
def loop (t₁ t₂ : ℝ) (z : ℂ) : Path (V.Fl t₁ z) (V.Fl t₁ z) :=
  (V.orbArc t₁ t₂ z).trans (segPath (V.Fl t₂ z) (V.Fl t₁ z))
lemma loop_mem {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) (z : ℂ) (θ : I) :
    (∃ t ∈ Icc t₁ t₂, V.loop t₁ t₂ z θ = V.Fl t z) ∨
      (∃ c ∈ Icc (0:ℝ) 1, V.loop t₁ t₂ z θ = qside (V.Fl t₁ z) (V.Fl t₂ z) c 0) := by
  rw [loop, Path.trans_apply]
  split_ifs with hθ
  · left
    refine ⟨_, ⟨?_, ?_⟩, V.orbArc_apply _ _ _ _⟩
    · have : (0:ℝ) ≤ 2 * (θ : ℝ) := by linarith [θ.2.1]
      nlinarith
    · have : 2 * (θ : ℝ) ≤ 1 := by linarith
      nlinarith
  · right
    refine ⟨2 * (θ : ℝ) - 1, ⟨by linarith, by linarith [θ.2.2]⟩, ?_⟩
    show seg _ _ _ = _
    rw [seg_apply]; simp [qside]
lemma loop_ne {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) {z y : ℂ} (h1 : ∀ t ∈ Icc t₁ t₂, V.Fl t z ≠ y)
    (h2 : ∀ c ∈ Icc (0:ℝ) 1, qside (V.Fl t₁ z) (V.Fl t₂ z) c 0 ≠ y) (θ : I) :
    V.loop t₁ t₂ z θ ≠ y := by
  rcases V.loop_mem hle z θ with ⟨t, ht, e⟩ | ⟨c, hc, e⟩
  · rw [e]; exact h1 t ht
  · rw [e]; exact h2 c hc
end LField
namespace Trans
variable {V : LField} (T : Trans V)
lemma ζ_inj {y y' : ℂ} (h : T.ζ y = T.ζ y') : y = y' := by
  simp only [ζ] at h
  rw [div_left_inj' T.hu] at h
  linear_combination h
lemma ζ_qside_pt (s₁ s₂ c e : ℝ) :
    T.ζ (qside (T.pt s₁) (T.pt s₂) c e) =
      ((s₂ + c * (s₁ - s₂) : ℝ) : ℂ) + ((e * (s₁ - s₂) : ℝ) : ℂ) * Complex.I := by
  simp only [ζ, qside, pt]
  field_simp [T.hu]
  push_cast; ring
lemma ζ_qside {q₁ q₂ : ℂ} (h1 : T.hn q₁ = 0) (h2 : T.hn q₂ = 0) (c e : ℝ) :
    T.ζ (qside q₁ q₂ c e) = ((T.sp q₂ + c * (T.sp q₁ - T.sp q₂) : ℝ) : ℂ) +
      ((e * (T.sp q₁ - T.sp q₂) : ℝ) : ℂ) * Complex.I := by
  have e1 := T.eq_pt h1
  have e2 := T.eq_pt h2
  set s₁ := T.sp q₁
  set s₂ := T.sp q₂
  rw [e1, e2]
  exact T.ζ_qside_pt s₁ s₂ c e
lemma hn_qside {q₁ q₂ : ℂ} (h1 : T.hn q₁ = 0) (h2 : T.hn q₂ = 0) (c e : ℝ) :
    T.hn (qside q₁ q₂ c e) = e * (T.sp q₁ - T.sp q₂) := by
  simp only [hn]; rw [T.ζ_qside h1 h2]; simp
lemma sp_qside {q₁ q₂ : ℂ} (h1 : T.hn q₁ = 0) (h2 : T.hn q₂ = 0) (c e : ℝ) :
    T.sp (qside q₁ q₂ c e) = T.sp q₂ + c * (T.sp q₁ - T.sp q₂) := by
  show (T.ζ _).re = _
  rw [T.ζ_qside h1 h2]; simp
lemma eq_qside {q₁ q₂ y : ℂ} (h1 : T.hn q₁ = 0) (h2 : T.hn q₂ = 0) (hy : T.hn y = 0)
    (hd : T.sp q₁ - T.sp q₂ ≠ 0) :
    y = qside q₁ q₂ ((T.sp y - T.sp q₂) / (T.sp q₁ - T.sp q₂)) 0 := by
  apply T.ζ_inj
  rw [T.ζ_qside h1 h2]
  apply Complex.ext
  · have e1 : (T.ζ y).re = T.sp y := rfl
    rw [e1]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one]
    rw [div_mul_cancel₀ _ hd]; ring
  · have e2 : (T.ζ y).im = 0 := hy
    rw [e2]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, add_zero, zero_add]
lemma mem_qside {q₁ q₂ : ℂ} (h1 : T.mem q₁) (h2 : T.mem q₂) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    T.mem (qside q₁ q₂ c 0) := by
  refine ⟨by rw [T.hn_qside h1.1 h2.1]; ring, ?_⟩
  rw [T.sp_qside h1.1 h2.1]
  obtain ⟨a1, b1⟩ := h1.2
  obtain ⟨a2, b2⟩ := h2.2
  obtain ⟨c0, c1⟩ := hc
  constructor <;> nlinarith
lemma hn_lerp (A B : ℂ) (θ : ℝ) : T.hn (lerp A B θ) = T.hn A + θ * (T.hn B - T.hn A) := by
  have : T.ζ (lerp A B θ) = T.ζ A + (θ : ℂ) * (T.ζ B - T.ζ A) := by
    simp only [ζ, lerp]; ring
  simp only [hn]; rw [this]; simp
structure Consec (z : ℂ) (t₁ t₂ : ℝ) : Prop where
  lt : t₁ < t₂
  m1 : T.mem (V.Fl t₁ z)
  m2 : T.mem (V.Fl t₂ z)
  gap : ∀ t ∈ Ioo t₁ t₂, ¬ T.mem (V.Fl t z)
  ne : T.sp (V.Fl t₁ z) ≠ T.sp (V.Fl t₂ z)
variable {T}
namespace Consec
variable {z : ℂ} {t₁ t₂ : ℝ} (h : T.Consec z t₁ t₂)
include h
lemma q_ne : V.Fl t₁ z ≠ V.Fl t₂ z := fun e => h.ne (by rw [e])
lemma d_ne : T.sp (V.Fl t₁ z) - T.sp (V.Fl t₂ z) ≠ 0 := sub_ne_zero.2 h.ne
lemma cross_eq {t : ℝ} (ht : t ∈ Icc t₁ t₂) (hm : T.mem (V.Fl t z)) : t = t₁ ∨ t = t₂ := by
  rcases eq_or_lt_of_le ht.1 with e | h1
  · exact Or.inl e.symm
  rcases eq_or_lt_of_le ht.2 with e | h2
  · exact Or.inr e
  exact absurd hm (h.gap t ⟨h1, h2⟩)
lemma arc_on_trans {t : ℝ} (ht : t ∈ Icc t₁ t₂) (hm : T.mem (V.Fl t z)) :
    V.Fl t z = V.Fl t₁ z ∨ V.Fl t z = V.Fl t₂ z := by
  rcases h.cross_eq ht hm with e | e <;> rw [e] <;> simp
def cc (y : ℂ) : ℝ := (T.sp y - T.sp (V.Fl t₂ z)) / (T.sp (V.Fl t₁ z) - T.sp (V.Fl t₂ z))
omit h in
lemma cc_def (y : ℂ) :
    cc (T := T) (z := z) (t₁ := t₁) (t₂ := t₂) y =
      (T.sp y - T.sp (V.Fl t₂ z)) / (T.sp (V.Fl t₁ z) - T.sp (V.Fl t₂ z)) := rfl
lemma cc_qside (c e : ℝ) :
    cc (T := T) (z := z) (t₁ := t₁) (t₂ := t₂) (qside (V.Fl t₁ z) (V.Fl t₂ z) c e) = c := by
  rw [cc_def, T.sp_qside h.m1.1 h.m2.1]
  field_simp [h.d_ne]
  ring
lemma eq_qside_cc {y : ℂ} (hy : T.hn y = 0) :
    y = qside (V.Fl t₁ z) (V.Fl t₂ z) (cc (T := T) (z := z) (t₁ := t₁) (t₂ := t₂) y) 0 :=
  T.eq_qside h.m1.1 h.m2.1 hy h.d_ne
lemma seg_ne_of_hn {y : ℂ} (hy : T.hn y ≠ 0) (c : ℝ) :
    qside (V.Fl t₁ z) (V.Fl t₂ z) c 0 ≠ y := fun e => by
  apply hy; rw [← e, T.hn_qside h.m1.1 h.m2.1]; ring
lemma seg_ne_of_cc {y : ℂ} {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (hy : cc (T := T) (z := z) (t₁ := t₁) (t₂ := t₂) y ∉ Icc (0:ℝ) 1) :
    qside (V.Fl t₁ z) (V.Fl t₂ z) c 0 ≠ y := fun e => by
  apply hy; rw [← e, h.cc_qside]; exact hc
lemma arc_ne_of_mem {y : ℂ} (hy : T.mem y) (h1 : y ≠ V.Fl t₁ z) (h2 : y ≠ V.Fl t₂ z) :
    ∀ t ∈ Icc t₁ t₂, V.Fl t z ≠ y := fun t ht e => by
  rcases h.arc_on_trans ht (e ▸ hy) with e' | e'
  · exact h1 (e.symm.trans e')
  · exact h2 (e.symm.trans e')
lemma strip {ca cb : ℝ} (h0 : 0 < ca) (h1 : cb < 1) :
    ∃ ρ > 0, ∀ t ∈ Icc t₁ t₂, ∀ c ∈ Icc ca cb,
      ρ ≤ ‖V.Fl t z - qside (V.Fl t₁ z) (V.Fl t₂ z) c 0‖ := by
  refine exists_pos_dist (V.Fl_continuous_t z) (by unfold qside; fun_prop) ?_
  intro t ht c hc e
  have hc01 : c ∈ Icc (0:ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hm := T.mem_qside h.m1 h.m2 hc01
  rw [← e] at hm
  rcases h.arc_on_trans ht hm with e' | e'
  · have := congrArg (cc (T := T) (z := z) (t₁ := t₁) (t₂ := t₂)) (e.symm.trans e')
    rw [h.cc_qside, cc_def, div_self h.d_ne] at this
    linarith [hc.2]
  · have := congrArg (cc (T := T) (z := z) (t₁ := t₁) (t₂ := t₂)) (e.symm.trans e')
    rw [h.cc_qside, cc_def, sub_self, zero_div] at this
    linarith [hc.1]
lemma near_q₂ (B : T.Box) : ∃ ρ > 0, ∀ y, ‖y - V.Fl t₂ z‖ < ρ → 0 < T.hn y →
    ∀ θ, V.loop t₁ t₂ z θ ≠ y := by
  have hsep := B.sep h.m1 h.m2 h.lt.ne'
  rw [abs_of_pos (by linarith [h.lt])] at hsep
  obtain ⟨ρ, hρ, hb⟩ := exists_pos_dist (V.Fl_continuous_t z) continuous_const
    (α := t₁) (β := t₂ - B.τ) (γ := 0) (δ := 0) (g := fun _ => V.Fl t₂ z) (by
      intro t ht _ _ e
      rcases h.cross_eq ⟨ht.1, by linarith [ht.2, B.τ_pos]⟩ (by rw [e]; exact h.m2) with e' | e'
      · exact h.q_ne (by rw [← e', e])
      · linarith [ht.2, B.τ_pos])
  refine ⟨ρ, hρ, fun y hy hpos θ => V.loop_ne h.lt.le (fun t ht e => ?_)
    (fun c _ => h.seg_ne_of_hn hpos.ne' c) θ⟩
  by_cases htb : t ≤ t₂ - B.τ
  · have := hb t ⟨ht.1, htb⟩ 0 ⟨le_rfl, le_rfl⟩
    rw [e] at this; linarith
  · have := B.before h.m2 (τ := t₂ - t) (by linarith [ht.2]) (by linarith)
    rw [show t₂ - (t₂ - t) = t by ring, e] at this
    have := B.hm
    nlinarith [ht.2]
lemma near_q₁ (B : T.Box) : ∃ ρ > 0, ∀ y, ‖y - V.Fl t₁ z‖ < ρ →
    (T.hn y < 0 ∨ (T.hn y = 0 ∧ 1 < cc (T := T) (z := z) (t₁ := t₁) (t₂ := t₂) y)) →
    ∀ θ, V.loop t₁ t₂ z θ ≠ y := by
  have hsep := B.sep h.m1 h.m2 h.lt.ne'
  rw [abs_of_pos (by linarith [h.lt])] at hsep
  obtain ⟨ρ, hρ, hb⟩ := exists_pos_dist (V.Fl_continuous_t z) continuous_const
    (α := t₁ + B.τ) (β := t₂) (γ := 0) (δ := 0) (g := fun _ => V.Fl t₁ z) (by
      intro t ht _ _ e
      rcases h.cross_eq ⟨by linarith [ht.1, B.τ_pos], ht.2⟩ (by rw [e]; exact h.m1) with e' | e'
      · linarith [ht.1, B.τ_pos]
      · exact h.q_ne (by rw [← e', e]))
  refine ⟨ρ, hρ, fun y hy hside θ => V.loop_ne h.lt.le (fun t ht e => ?_) (fun c hc => ?_) θ⟩
  · by_cases htb : t₁ + B.τ ≤ t
    · have := hb t ⟨htb, ht.2⟩ 0 ⟨le_rfl, le_rfl⟩
      rw [e] at this; linarith
    · have ha := B.after h.m1 (τ := t - t₁) (by linarith [ht.1]) (by linarith)
      rw [show t₁ + (t - t₁) = t by ring, e] at ha
      rcases hside with hneg | ⟨h0, h1⟩
      · have := B.hm; nlinarith [ht.1]
      · rw [h0] at ha
        have htt : t = t₁ := by
          have := B.hm
          have : B.m * (t - t₁) ≤ 0 := ha
          nlinarith [ht.1]
        rw [htt] at e
        rw [← e, cc_def, div_self h.d_ne] at h1
        exact lt_irrefl _ h1
  · rcases hside with hneg | ⟨h0, h1⟩
    · exact h.seg_ne_of_hn hneg.ne c
    · exact h.seg_ne_of_cc hc (fun hm => by linarith [hm.2])
end Consec
end Trans
end
end Planar
end
section
open Set Filter Topology unitInterval Real
namespace Planar
noncomputable section
lemma pos_comb {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ : θ ∈ Icc (0:ℝ) 1) :
    0 < a + θ * (b - a) := by
  rcases le_total θ (1/2) with h | h
  · nlinarith [hθ.1]
  · nlinarith [hθ.2]
lemma neg_comb {a b θ : ℝ} (ha : a ≤ 0) (hb : b < 0) (hθ : θ ∈ Icc (0:ℝ) 1) (hθ0 : 0 < θ) :
    a + θ * (b - a) < 0 := by
  nlinarith [hθ.2, mul_pos hθ0 (neg_pos.2 hb)]
lemma between01 {α β c c₃ : ℝ} (h1 : α + 1 * β ∈ Icc (0:ℝ) 1) (h3 : α + c₃ * β ∈ Icc (0:ℝ) 1)
    (hc : 1 ≤ c) (hc3 : c ≤ c₃) : α + c * β ∈ Icc (0:ℝ) 1 := by
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a3, b3⟩ := h3
  rcases le_total 0 β with hβ | hβ
  · have e1 : 1 * β ≤ c * β := mul_le_mul_of_nonneg_right hc hβ
    have e2 : c * β ≤ c₃ * β := mul_le_mul_of_nonneg_right hc3 hβ
    constructor <;> linarith
  · have e1 : c * β ≤ 1 * β := mul_le_mul_of_nonpos_right hc hβ
    have e2 : c₃ * β ≤ c * β := mul_le_mul_of_nonpos_right hc3 hβ
    constructor <;> linarith
namespace Trans
variable {V : LField} {T : Trans V}
namespace Consec
variable {z : ℂ} {t₁ t₂ : ℝ} (h : T.Consec z t₁ t₂)
include h
local notation "CC" => cc (T := T) (z := z) (t₁ := t₁) (t₂ := t₂)
local notation "q₁" => V.Fl t₁ z
local notation "q₂" => V.Fl t₂ z
local notation "Lp" => V.loop t₁ t₂ z
omit h in
lemma cc_continuous : Continuous CC :=
  (T.sp_continuous.sub continuous_const).div_const _
lemma cc_q₁ : CC q₁ = 1 := by rw [cc_def, div_self h.d_ne]
omit h in
lemma cc_q₂ : CC q₂ = 0 := by rw [cc_def, sub_self, zero_div]
lemma hn_qs (c e : ℝ) : T.hn (qside q₁ q₂ c e) = e * (T.sp q₁ - T.sp q₂) :=
  T.hn_qside h.m1.1 h.m2.1 c e
lemma norm_q : 0 < ‖q₁ - q₂‖ := norm_pos_iff.2 (sub_ne_zero.2 h.q_ne)
lemma W_fwd_q₂ (B : T.Box) : ∃ ρ > 0, ∀ y y', ‖y - q₂‖ < ρ → 0 < T.hn y → ‖y' - q₂‖ < ρ →
    0 < T.hn y' → W Lp y = W Lp y' := by
  obtain ⟨ρ, hρ, hav⟩ := h.near_q₂ B
  refine ⟨ρ, hρ, fun y y' hy hy0 hy' hy0' => W_lerp _ fun θ hθ s =>
    hav _ (norm_lerp_sub_lt hθ hy hy') ?_ s⟩
  rw [T.hn_lerp]; exact pos_comb hy0 hy0' hθ
lemma W_bwd_q₁ (B : T.Box) : ∃ ρ > 0, ∀ y y', ‖y - q₁‖ < ρ →
    (T.hn y < 0 ∨ (T.hn y = 0 ∧ 1 < CC y)) → ‖y' - q₁‖ < ρ → T.hn y' < 0 →
    W Lp y = W Lp y' := by
  obtain ⟨ρ, hρ, hav⟩ := h.near_q₁ B
  refine ⟨ρ, hρ, fun y y' hy hside hy' hy0' => W_lerp _ fun θ hθ s => ?_⟩
  rcases eq_or_lt_of_le hθ.1 with e0 | hθ0
  · rw [← e0, show lerp y y' 0 = y by simp [lerp]]; exact hav y hy hside s
  · refine hav _ (norm_lerp_sub_lt hθ hy hy') (Or.inl ?_) s
    rw [T.hn_lerp]
    have : T.hn y ≤ 0 := by rcases hside with h0 | ⟨h0, _⟩ <;> linarith
    exact neg_comb this hy0' hθ hθ0
lemma W_ball_neg {p : ℂ} {ρ : ℝ} (hb : ∀ s ∈ Icc t₁ t₂, ρ ≤ ‖V.Fl s z - p‖) {y y' : ℂ}
    (hy : ‖y - p‖ < ρ) (h0 : T.hn y < 0) (hy' : ‖y' - p‖ < ρ) (h0' : T.hn y' < 0) :
    W Lp y = W Lp y' := by
  refine W_lerp _ fun θ hθ s => V.loop_ne h.lt.le (fun r hr e => ?_) (fun c _ => ?_) s
  · have := hb r hr
    rw [e] at this
    linarith [norm_lerp_sub_lt hθ hy hy']
  · refine h.seg_ne_of_hn ?_ c
    rw [T.hn_lerp]
    rcases eq_or_lt_of_le hθ.1 with e0 | hθ0
    · rw [← e0]; simp; exact h0.ne
    · exact (neg_comb h0.le h0' hθ hθ0).ne
lemma strip_avoid {ρ ca cb : ℝ}
    (hρ : ∀ s ∈ Icc t₁ t₂, ∀ c ∈ Icc ca cb, ρ ≤ ‖V.Fl s z - qside q₁ q₂ c 0‖) {c e : ℝ}
    (hc : c ∈ Icc ca cb) (he : e ≠ 0) (he' : |e| * ‖q₁ - q₂‖ < ρ) (θ : I) :
    Lp θ ≠ qside q₁ q₂ c e := by
  refine V.loop_ne h.lt.le (fun s hs e' => ?_) (fun c' _ => h.seg_ne_of_hn ?_ c') θ
  · have := hρ s hs c hc
    rw [e', norm_qside_sub, sub_zero] at this
    linarith
  · rw [h.hn_qs]; exact mul_ne_zero he h.d_ne
lemma W_strip {ca cb : ℝ} (h0 : 0 < ca) (hab : ca ≤ cb) (h1 : cb < 1) :
    ∃ e₀ > 0, ∀ e, e ≠ 0 → |e| < e₀ →
      W Lp (qside q₁ q₂ ca e) = W Lp (qside q₁ q₂ cb e) := by
  obtain ⟨ρ, hρ, hb⟩ := h.strip h0 h1
  have hN := h.norm_q
  refine ⟨ρ / ‖q₁ - q₂‖, div_pos hρ hN, fun e he he' => W_lerp _ fun θ hθ s => ?_⟩
  rw [lerp_qside, show e + θ * (e - e) = e by ring]
  refine h.strip_avoid hb ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩ he ?_ s
  rwa [lt_div_iff₀ hN] at he'
lemma jump_ne {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ e₀ > 0, ∀ e, e ≠ 0 → |e| < e₀ →
      W Lp (qside q₁ q₂ c e) ≠ W Lp (qside q₁ q₂ c (-e)) := by
  obtain ⟨ρ, hρ, hb⟩ := h.strip (cb := c) hc0 hc1
  have hN := h.norm_q
  have harc : ∀ θ : I, ρ ≤ ‖V.orbArc t₁ t₂ z θ - qside q₁ q₂ c 0‖ := fun θ => by
    rw [V.orbArc_apply]
    refine hb _ ⟨?_, ?_⟩ c ⟨le_rfl, le_rfl⟩
    · nlinarith [θ.2.1, h.lt]
    · nlinarith [θ.2.2, h.lt]
  obtain ⟨η₀, hη₀, hj⟩ := jump (V.orbArc t₁ t₂ z) (sub_ne_zero.2 h.q_ne) hc0 hc1 hρ harc
  refine ⟨min η₀ (ρ / ‖q₁ - q₂‖), lt_min hη₀ (div_pos hρ hN), fun e he he' => ?_⟩
  have he1 : |e| < η₀ := lt_of_lt_of_le he' (min_le_left _ _)
  have he2 : |e| * ‖q₁ - q₂‖ < ρ := by
    have := lt_of_lt_of_le he' (min_le_right _ _); rwa [lt_div_iff₀ hN] at this
  have hav : ∀ e', e' ≠ 0 → |e'| * ‖q₁ - q₂‖ < ρ → Avoid (V.loop t₁ t₂ z).toContinuousMap (qside q₁ q₂ c e') :=
    fun e' h1 h2 => ⟨fun θ => h.strip_avoid hb ⟨le_rfl, le_rfl⟩ h1 h2 θ⟩
  have hp := hav e he he2
  have hm := hav (-e) (neg_ne_zero.2 he) (by rwa [abs_neg])
  rw [W_eq _ hp, W_eq _ hm]
  have hpi := Real.pi_pos
  intro heq
  rw [div_left_inj' (by positivity)] at heq
  rcases lt_or_gt_of_ne he with hneg | hpos
  · have hp' : Avoid (V.loop t₁ t₂ z).toContinuousMap (qside q₁ q₂ c (-(-e))) := by
      rw [neg_neg]; exact hp
    have : Δ hm = Δ hp' + 2 * π :=
      hj (-e) (by linarith) (by rw [abs_of_neg hneg] at he1; exact he1) hm hp'
    have e3 : Δ hp' = Δ hp := by
      have : qside q₁ q₂ c (-(-e)) = qside q₁ q₂ c e := by rw [neg_neg]
      congr 1
    linarith
  · have : Δ hp = Δ hm + 2 * π := hj e hpos (by rw [abs_of_pos hpos] at he1; exact he1) hp hm
    linarith
end Consec
end Trans
end
end Planar
end
section
open Set Filter Topology unitInterval Real
namespace Planar
noncomputable section
namespace Trans
variable {V : LField} {T : Trans V}
namespace Consec
variable {z : ℂ} {t₁ t₂ : ℝ}
local notation "CC" => cc (T := T) (z := z) (t₁ := t₁) (t₂ := t₂)
local notation "q₁" => V.Fl t₁ z
local notation "q₂" => V.Fl t₂ z
local notation "Lp" => V.loop t₁ t₂ z
structure FirstBad (h : T.Consec z t₁ t₂) (t₃ : ℝ) : Prop where
  lt : t₂ < t₃
  mem : T.mem (V.Fl t₃ z)
  bad : 0 ≤ CC (V.Fl t₃ z)
  first : ∀ s ∈ Ioo t₂ t₃, ¬ (T.mem (V.Fl s z) ∧ 0 ≤ CC (V.Fl s z))
namespace FirstBad
variable {h : T.Consec z t₁ t₂} {t₃ : ℝ} (f : FirstBad h t₃)
include f
lemma no_shift {s s' : ℝ} (hs' : s' ∈ Icc t₁ t₂) (hs : t₂ < s) (e : V.Fl s z = V.Fl s' z)
    (hlt : t₁ + (s - s') < t₃) : False := by
  have hsh := V.Fl_eq_shift e t₁
  set t'' := t₁ + (s - s')
  have h1 : t₁ < t'' := by simp only [t'']; linarith [hs'.2]
  rcases le_or_gt t'' t₂ with hle | hgt
  · rcases h.cross_eq ⟨h1.le, hle⟩ (by rw [hsh]; exact h.m1) with e' | e'
    · linarith
    · exact h.q_ne (by rw [← hsh, e'])
  · exact f.first t'' ⟨hgt, hlt⟩ ⟨by rw [hsh]; exact h.m1, by rw [hsh, h.cc_q₁]; norm_num⟩
lemma avoid {s : ℝ} (hs : s ∈ Ioo t₂ t₃) (θ : I) : Lp θ ≠ V.Fl s z := by
  refine V.loop_ne h.lt.le (fun s' hs' e => ?_) (fun c hc e => ?_) θ
  · exact f.no_shift hs' hs.1 e.symm (by linarith [hs'.1, hs.2])
  · refine f.first s hs ⟨?_, ?_⟩
    · rw [← e]; exact T.mem_qside h.m1 h.m2 hc
    · rw [← e, h.cc_qside]; exact hc.1
lemma cc_pos : 0 < CC (V.Fl t₃ z) := by
  rcases eq_or_lt_of_le f.bad with e | hpos
  · exfalso
    have hy : V.Fl t₃ z = q₂ := by
      rw [h.eq_qside_cc f.mem.1, ← e, qside_zero]
    exact f.no_shift ⟨h.lt.le, le_rfl⟩ f.lt hy (by linarith [h.lt])
  · exact hpos
lemma const {a b : ℝ} (ha : a ∈ Ioo t₂ t₃) (hb : b ∈ Ioo t₂ t₃) :
    W Lp (V.Fl a z) = W Lp (V.Fl b z) := by
  rcases le_total a b with hab | hab
  · exact W_const_path _ hab (V.Fl_continuous_t z).continuousOn fun s hs θ =>
      f.avoid ⟨by linarith [ha.1, hs.1], by linarith [hb.2, hs.2]⟩ θ
  · exact (W_const_path _ hab (V.Fl_continuous_t z).continuousOn fun s hs θ =>
      f.avoid ⟨by linarith [hb.1, hs.1], by linarith [ha.2, hs.2]⟩ θ).symm
lemma bwd (B : T.Box) : ∃ c ∈ Ioo (0:ℝ) 1, ∃ s ∈ Ioo t₂ t₃, ∃ e₁ > 0, ∀ e : ℝ,
    0 < e * (T.sp q₁ - T.sp q₂) → |e| < e₁ →
      W Lp (qside q₁ q₂ c (-e)) = W Lp (V.Fl s z) := by
  have hN := h.norm_q
  have hM := V.M_nonneg
  set y₃ := V.Fl t₃ z
  set c₃ := CC y₃
  have hc₃ := f.cc_pos
  have hy₃ : y₃ = qside q₁ q₂ c₃ 0 := h.eq_qside_cc f.mem.1
  have orbit_before : ∀ ρ > 0, ∃ s ∈ Ioo t₂ t₃, T.hn (V.Fl s z) < 0 ∧ ‖V.Fl s z - y₃‖ < ρ := by
    intro ρ hρ
    set τb := min B.τ (min (ρ / (2 * (V.M + 1))) ((t₃ - t₂) / 2))
    have hτb : 0 < τb := lt_min B.τ_pos (lt_min (by positivity) (by linarith [f.lt]))
    have hτb2 : τb ≤ (t₃ - t₂) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨t₃ - τb, ⟨by linarith, by linarith⟩, B.before_neg f.mem hτb (min_le_left _ _), ?_⟩
    have h1 := V.Fl_dist z t₃ (t₃ - τb)
    rw [show t₃ - τb - t₃ = -τb by ring, abs_neg, abs_of_pos hτb] at h1
    have h2 : τb ≤ ρ / (2 * (V.M + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h3 : V.M * τb ≤ V.M * (ρ / (2 * (V.M + 1))) := mul_le_mul_of_nonneg_left h2 hM
    have h4 : V.M * (ρ / (2 * (V.M + 1))) < ρ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  rcases lt_or_ge c₃ 1 with hlt | hge
  · -- the crossing lies inside the segment
    obtain ⟨ρ, hρ, hb⟩ := exists_pos_dist (V.Fl_continuous_t z) continuous_const
      (α := t₁) (β := t₂) (γ := 0) (δ := 0) (g := fun _ => y₃) (by
        intro s hs _ _
        refine h.arc_ne_of_mem f.mem (fun e => ?_) (fun e => ?_) s hs
        · have := congrArg CC e; rw [h.cc_q₁] at this; linarith
        · have := congrArg CC e; rw [cc_q₂] at this; linarith)
    have hb' : ∀ s ∈ Icc t₁ t₂, ρ ≤ ‖V.Fl s z - y₃‖ := fun s hs => hb s hs 0 ⟨le_rfl, le_rfl⟩
    obtain ⟨s, hs, hsn, hsd⟩ := orbit_before ρ hρ
    refine ⟨c₃, ⟨hc₃, hlt⟩, s, hs, ρ / ‖q₁ - q₂‖, div_pos hρ hN, fun e he he' => ?_⟩
    refine h.W_ball_neg hb' ?_ ?_ hsd hsn
    · rw [hy₃, norm_qside_sub, sub_zero, abs_neg]
      rwa [lt_div_iff₀ hN] at he'
    · rw [h.hn_qs]; linarith
  · -- the crossing is at or beyond `q₁`
    obtain ⟨ρ₁, hρ₁, H2⟩ := h.W_bwd_q₁ B
    set δ := min (1 / 2) (ρ₁ / (2 * ‖q₁ - q₂‖))
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδN : δ * ‖q₁ - q₂‖ ≤ ρ₁ / 2 := by
      have : δ ≤ ρ₁ / (2 * ‖q₁ - q₂‖) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have hbw : ∀ e : ℝ, 0 < e * (T.sp q₁ - T.sp q₂) → |e| < ρ₁ / (2 * ‖q₁ - q₂‖) →
        ‖qside q₁ q₂ (1 - δ) (-e) - q₁‖ < ρ₁ ∧ T.hn (qside q₁ q₂ (1 - δ) (-e)) < 0 := by
      intro e he he'
      refine ⟨?_, by rw [h.hn_qs]; linarith⟩
      have := norm_qside_sub_le q₁ q₂ (1 - δ) (-e) 1 0
      rw [qside_one, show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδ, sub_zero, abs_neg] at this
      have h2 : |e| * ‖q₁ - q₂‖ < ρ₁ / 2 := by
        rw [lt_div_iff₀ (by positivity)] at he'; linarith
      nlinarith
    rcases eq_or_lt_of_le hge with e1 | hgt
    · -- the crossing is at `q₁`
      have hyq : y₃ = q₁ := by rw [hy₃, ← e1, qside_one]
      obtain ⟨s, hs, hsn, hsd⟩ := orbit_before ρ₁ hρ₁
      refine ⟨1 - δ, ⟨by linarith, by linarith⟩, s, hs, ρ₁ / (2 * ‖q₁ - q₂‖), by positivity,
        fun e he he' => ?_⟩
      obtain ⟨b1, b2⟩ := hbw e he he'
      rw [hyq] at hsd
      exact (H2 _ _ hsd (Or.inl hsn) b1 b2).symm
    · -- the crossing is beyond `q₁`: walk back along the transversal
      set δ' := min δ ((c₃ - 1) / 2)
      have hδ' : 0 < δ' := lt_min hδ (by linarith)
      have hδ'δ : δ' ≤ δ := min_le_left _ _
      have hδ'c : δ' ≤ (c₃ - 1) / 2 := min_le_right _ _
      set y' := qside q₁ q₂ (1 + δ') 0
      have hsp1 : T.sp q₂ + 1 * (T.sp q₁ - T.sp q₂) ∈ Icc (0:ℝ) 1 := by
        rw [one_mul, add_sub_cancel]; exact h.m1.2
      have hsp3 : T.sp q₂ + c₃ * (T.sp q₁ - T.sp q₂) ∈ Icc (0:ℝ) 1 := by
        have : T.sp y₃ ∈ Icc (0:ℝ) 1 := f.mem.2
        rw [hy₃, T.sp_qside h.m1.1 h.m2.1] at this; exact this
      have hSig : ∀ c, 1 < c → c ≤ c₃ → ∀ θ, Lp θ ≠ qside q₁ q₂ c 0 := by
        intro c hc1 hc3 θ
        have hm : T.mem (qside q₁ q₂ c 0) :=
          ⟨by rw [h.hn_qs]; ring, by rw [T.sp_qside h.m1.1 h.m2.1]; exact between01 hsp1 hsp3 hc1.le hc3⟩
        refine V.loop_ne h.lt.le (h.arc_ne_of_mem hm (fun e => ?_) (fun e => ?_))
          (fun c' hc' => h.seg_ne_of_cc hc' ?_) θ
        · have := congrArg CC e; rw [h.cc_qside, h.cc_q₁] at this; linarith
        · have := congrArg CC e; rw [h.cc_qside, cc_q₂] at this; linarith
        · rw [h.cc_qside]; exact fun hm' => by linarith [hm'.2]
      have hWy : W Lp y₃ = W Lp y' := by
        rw [hy₃]
        refine W_lerp _ fun θ hθ s => ?_
        rw [lerp_qside, show (0:ℝ) + θ * (0 - 0) = 0 by ring]
        exact hSig _ (by nlinarith [hθ.1, hθ.2]) (by nlinarith [hθ.1, hθ.2]) s
      have hav3 : ∀ θ, Lp θ ≠ y₃ := by rw [hy₃]; exact hSig c₃ hgt le_rfl
      set s₀ := (t₂ + t₃) / 2 with hs₀def
      have hs₀ : s₀ ∈ Ioo t₂ t₃ := ⟨by linarith [f.lt], by linarith [f.lt]⟩
      have hWo : W Lp (V.Fl s₀ z) = W Lp y₃ :=
        W_const_path _ hs₀.2.le (V.Fl_continuous_t z).continuousOn fun s hs θ => by
          rcases eq_or_lt_of_le hs.2 with e | hlt
          · rw [e]; exact hav3 θ
          · exact f.avoid ⟨by linarith [hs.1, hs₀.1], hlt⟩ θ
      have hy'd : ‖y' - q₁‖ < ρ₁ := by
        have := norm_qside_sub_le q₁ q₂ (1 + δ') 0 1 0
        rw [qside_one, show 1 + δ' - 1 = δ' by ring, abs_of_pos hδ', sub_zero, abs_zero,
          add_zero] at this
        have : δ' * ‖q₁ - q₂‖ ≤ δ * ‖q₁ - q₂‖ := mul_le_mul_of_nonneg_right hδ'δ hN.le
        linarith [hρ₁]
      have hy'side : T.hn y' < 0 ∨ (T.hn y' = 0 ∧ 1 < CC y') :=
        Or.inr ⟨by rw [h.hn_qs]; ring, by rw [h.cc_qside]; linarith⟩
      refine ⟨1 - δ, ⟨by linarith, by linarith⟩, s₀, hs₀, ρ₁ / (2 * ‖q₁ - q₂‖), by positivity,
        fun e he he' => ?_⟩
      obtain ⟨b1, b2⟩ := hbw e he he'
      rw [hWo, hWy]
      exact (H2 _ _ hy'd hy'side b1 b2).symm
lemma false (B : T.Box) : False := by
  have hN := h.norm_q
  have hM := V.M_nonneg
  set d := T.sp q₁ - T.sp q₂
  have hd : d ≠ 0 := h.d_ne
  obtain ⟨c, hc, s, hs, e₁, he₁, Hb⟩ := f.bwd B
  obtain ⟨ρ₂, hρ₂, H1⟩ := h.W_fwd_q₂ B
  obtain ⟨ej, hej, Hj⟩ := h.jump_ne hc.1 hc.2
  set cs := min (c / 2) (ρ₂ / (4 * ‖q₁ - q₂‖))
  have hcs : 0 < cs := lt_min (by linarith [hc.1]) (by positivity)
  have hcsc : cs ≤ c := (min_le_left _ _).trans (by linarith [hc.1])
  obtain ⟨es, hes, Hs⟩ := h.W_strip hcs hcsc hc.2
  set τa := min B.τ (min (ρ₂ / (2 * (V.M + 1))) ((t₃ - t₂) / 2))
  have hτa : 0 < τa := lt_min B.τ_pos (lt_min (by positivity) (by linarith [f.lt]))
  have hτa2 : τa ≤ (t₃ - t₂) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hOa : t₂ + τa ∈ Ioo t₂ t₃ := ⟨by linarith, by linarith [f.lt]⟩
  have hOa_hn : 0 < T.hn (V.Fl (t₂ + τa) z) := B.after_pos h.m2 hτa (min_le_left _ _)
  have hOa_d : ‖V.Fl (t₂ + τa) z - q₂‖ < ρ₂ := by
    have h1 := V.Fl_dist z t₂ (t₂ + τa)
    rw [show t₂ + τa - t₂ = τa by ring, abs_of_pos hτa] at h1
    have h2 : τa ≤ ρ₂ / (2 * (V.M + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : V.M * τa ≤ V.M * (ρ₂ / (2 * (V.M + 1))) := mul_le_mul_of_nonneg_left h2 hM
    have h4 : V.M * (ρ₂ / (2 * (V.M + 1))) < ρ₂ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  set E := min (min e₁ ej) (min es (ρ₂ / (4 * ‖q₁ - q₂‖)))
  have hE : 0 < E := lt_min (lt_min he₁ hej) (lt_min hes (by positivity))
  have key : ∀ e : ℝ, 0 < e * d → |e| < E → False := by
    intro e he he'
    have hne : e ≠ 0 := by rintro rfl; simp at he
    have a1 : |e| < e₁ := lt_of_lt_of_le he' ((min_le_left _ _).trans (min_le_left _ _))
    have a2 : |e| < ej := lt_of_lt_of_le he' ((min_le_left _ _).trans (min_le_right _ _))
    have a3 : |e| < es := lt_of_lt_of_le he' ((min_le_right _ _).trans (min_le_left _ _))
    have a4 : |e| < ρ₂ / (4 * ‖q₁ - q₂‖) :=
      lt_of_lt_of_le he' ((min_le_right _ _).trans (min_le_right _ _))
    have w1 := Hb e he a1
    have w2 := Hj e hne a2
    have w3 := Hs e hne a3
    have hfd : ‖qside q₁ q₂ cs e - q₂‖ < ρ₂ := by
      have := norm_qside_sub_le q₁ q₂ cs e 0 0
      rw [qside_zero, sub_zero, sub_zero, abs_of_pos hcs] at this
      have b1 : cs * ‖q₁ - q₂‖ ≤ ρ₂ / 4 := by
        have : cs ≤ ρ₂ / (4 * ‖q₁ - q₂‖) := min_le_right _ _
        rw [le_div_iff₀ (by positivity)] at this; linarith
      have b2 : |e| * ‖q₁ - q₂‖ < ρ₂ / 4 := by
        rw [lt_div_iff₀ (by positivity)] at a4; linarith
      nlinarith
    have w4 := H1 _ _ hOa_d hOa_hn hfd (by rw [h.hn_qs]; exact he)
    have w5 := f.const hOa hs
    exact w2 (by rw [← w3, ← w4, w5, w1])
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · exact key (-(E / 2)) (by nlinarith) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  · exact key (E / 2) (by nlinarith) (by rw [abs_of_pos (by linarith)]; linarith)
end FirstBad
end Consec
theorem Consec.later {z : ℂ} {t₁ t₂ : ℝ} (h : T.Consec z t₁ t₂) (B : T.Box) {t : ℝ}
    (ht : t₂ < t) (hm : T.mem (V.Fl t z)) :
    0 < (T.sp (V.Fl t z) - T.sp (V.Fl t₂ z)) * (T.sp (V.Fl t₂ z) - T.sp (V.Fl t₁ z)) := by
  have hd := h.d_ne
  suffices hneg : cc (T := T) (z := z) (t₁ := t₁) (t₂ := t₂) (V.Fl t z) < 0 by
    rw [cc_def, div_neg_iff] at hneg
    rcases hneg with ⟨a, b⟩ | ⟨a, b⟩ <;> nlinarith
  by_contra hbad
  push Not at hbad
  obtain ⟨t₃, h23, hm3, hc3, hfirst⟩ := B.exists_first (z := z) (t₂ := t₂) (tb := t)
    (fun s => 0 ≤ cc (T := T) (z := z) (t₁ := t₁) (t₂ := t₂) (V.Fl s z))
    (isClosed_le continuous_const (cc_continuous.comp (V.Fl_continuous_t z))) h.m2 ⟨hm, hbad⟩ ht
  exact Consec.FirstBad.false (h := h) (t₃ := t₃) ⟨h23, hm3, hc3, hfirst⟩ B
end Trans
end
end Planar
end
section
open Set Filter Topology unitInterval Real
namespace Planar
noncomputable section
namespace Trans
variable {V : LField} (T : Trans V)
def rev : Trans V.neg where
  a := T.a + T.u
  u := -T.u
  hu := neg_ne_zero.2 T.hu
  tr s hs := by
    have := T.tr (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have e : T.a + T.u + (s : ℂ) * -T.u = T.a + ((1 - s : ℝ) : ℂ) * T.u := by push_cast; ring
    show 0 < ((-V.X (T.a + T.u + (s : ℂ) * -T.u)) / -T.u).im
    rw [e, neg_div_neg_eq]; exact this
lemma rev_ζ (y : ℂ) : T.rev.ζ y = 1 - T.ζ y := by
  simp only [ζ, rev]; field_simp [T.hu]; ring
lemma rev_hn (y : ℂ) : T.rev.hn y = -T.hn y := by
  simp only [hn]; rw [rev_ζ]; simp
lemma rev_sp (y : ℂ) : T.rev.sp y = 1 - T.sp y := by
  simp only [sp]; rw [rev_ζ]; simp
lemma rev_mem (y : ℂ) : T.rev.mem y ↔ T.mem y := by
  simp only [mem, rev_hn, rev_sp, neg_eq_zero, mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
variable {T}
lemma Consec.rev {z : ℂ} {t₁ t₂ : ℝ} (h : T.Consec z t₁ t₂) : T.rev.Consec z (-t₂) (-t₁) where
  lt := by linarith [h.lt]
  m1 := by rw [V.neg_Fl, neg_neg, rev_mem]; exact h.m2
  m2 := by rw [V.neg_Fl, neg_neg, rev_mem]; exact h.m1
  gap t ht hm := by
    rw [V.neg_Fl, rev_mem] at hm
    exact h.gap (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hm
  ne := by
    rw [V.neg_Fl, V.neg_Fl, neg_neg, neg_neg, rev_sp, rev_sp]
    intro e; exact h.ne (by linarith)
theorem Consec.earlier {z : ℂ} {t₁ t₂ : ℝ} (h : T.Consec z t₁ t₂) {t : ℝ} (ht : t < t₁)
    (hm : T.mem (V.Fl t z)) :
    0 < (T.sp (V.Fl t z) - T.sp (V.Fl t₁ z)) * (T.sp (V.Fl t₁ z) - T.sp (V.Fl t₂ z)) := by
  obtain ⟨B'⟩ := Box.exists' T.rev
  have := h.rev.later B' (t := -t) (by linarith) (by rw [V.neg_Fl, neg_neg, rev_mem]; exact hm)
  rw [V.neg_Fl, V.neg_Fl, V.neg_Fl, neg_neg, neg_neg, neg_neg, rev_sp, rev_sp, rev_sp] at this
  nlinarith
end Trans
namespace LField
variable (V : LField)
def through (r : ℂ) (hr : V.X r ≠ 0) : Trans V where
  a := r - V.X r * (-Complex.I * ((1 / (2 * (V.L + 1)) : ℝ) : ℂ)) / 2
  u := V.X r * (-Complex.I * ((1 / (2 * (V.L + 1)) : ℝ) : ℂ))
  hu := by
    refine mul_ne_zero hr (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) ?_)
    have : (0:ℝ) < 1 / (2 * (V.L + 1)) := by positivity
    exact_mod_cast this.ne'
  tr s hs := by
    set κ : ℝ := 1 / (2 * (V.L + 1))
    have hκ : 0 < κ := by positivity
    set u := V.X r * (-Complex.I * (κ : ℂ))
    have hu : u ≠ 0 := mul_ne_zero hr (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero)
      (by exact_mod_cast hκ.ne'))
    set y := r - u / 2 + (s : ℂ) * u
    have hy : y - r = ((s - 1 / 2 : ℝ) : ℂ) * u := by simp only [y]; push_cast; ring
    have h1 : (V.X r / u).im = 1 / κ := by
      simp only [u]
      rw [div_mul_cancel_left₀ hr, mul_inv, inv_neg, Complex.inv_I, neg_neg, ← Complex.ofReal_inv]
      simp
    have h2 : |((V.X y - V.X r) / u).im| ≤ V.L / 2 := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_div]
      have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
      rw [div_le_iff₀ hun]
      have := V.lip.dist_le_mul y r
      rw [dist_eq_norm, dist_eq_norm, hy, norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
      have hs' : |s - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hL : (0:ℝ) ≤ V.L := V.L.2
      calc ‖V.X y - V.X r‖ ≤ V.L * (|s - 1 / 2| * ‖u‖) := this
        _ ≤ V.L * (1 / 2 * ‖u‖) := by gcongr
        _ = V.L / 2 * ‖u‖ := by ring
    have e : V.X y / u = V.X r / u + (V.X y - V.X r) / u := by ring
    show 0 < (V.X y / u).im
    rw [e, Complex.add_im, h1]
    have h3 := (abs_le.1 h2).1
    have hL : (0:ℝ) ≤ V.L := V.L.2
    have : 1 / κ = 2 * (V.L + 1) := by simp only [κ]; field_simp
    rw [this]
    linarith
lemma through_pt (r : ℂ) (hr : V.X r ≠ 0) : (V.through r hr).pt (1 / 2) = r := by
  simp only [Trans.pt, through]; push_cast; ring
lemma through_hn (r : ℂ) (hr : V.X r ≠ 0) : (V.through r hr).hn r = 0 := by
  have := Trans.hn_pt (V.through r hr) (1 / 2)
  rwa [V.through_pt] at this
lemma through_sp (r : ℂ) (hr : V.X r ≠ 0) : (V.through r hr).sp r = 1 / 2 := by
  have := Trans.sp_pt (V.through r hr) (1 / 2)
  rwa [V.through_pt] at this
end LField
end
end Planar
end
section
open Set Filter Topology unitInterval Real
namespace Planar
noncomputable section
namespace LField
variable (V : LField)
def Om (z q : ℂ) : Prop := ∀ ε > 0, ∀ T₀ : ℝ, ∃ t ≥ T₀, ‖V.Fl t z - q‖ < ε
variable {V}
lemma om_exists {K : Set ℂ} (hK : IsCompact K) {z : ℂ} (hz : ∀ t ≥ 0, V.Fl t z ∈ K) :
    ∃ q ∈ K, V.Om z q := by
  have hf : map (fun t => V.Fl t z) atTop ≤ 𝓟 K :=
    tendsto_principal.2 (eventually_atTop.2 ⟨0, hz⟩)
  obtain ⟨q, hqK, hc⟩ := hK.exists_clusterPt hf
  refine ⟨q, hqK, fun ε hε T₀ => ?_⟩
  have := (mapClusterPt_iff_frequently.1 hc) (Metric.ball q ε) (Metric.ball_mem_nhds q hε)
  obtain ⟨t, ht, htb⟩ := frequently_atTop.1 this T₀
  exact ⟨t, ht, by rwa [Metric.mem_ball, dist_eq_norm] at htb⟩
lemma om_flow {z q : ℂ} (hq : V.Om z q) (s : ℝ) : V.Om z (V.Fl s q) := by
  intro ε hε T₀
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 ((V.Fl_continuous_z s).continuousAt (x := q)) ε hε
  obtain ⟨t, ht, htd⟩ := hq δ hδ (T₀ - s)
  refine ⟨t + s, by linarith, ?_⟩
  have := hδ' (by rwa [dist_eq_norm])
  rw [V.Fl_add]; rwa [dist_eq_norm] at this
lemma om_mem {K : Set ℂ} (hK : IsClosed K) {z q : ℂ} (hz : ∀ t ≥ 0, V.Fl t z ∈ K)
    (hq : V.Om z q) : q ∈ K := by
  by_contra hqK
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl q hqK
  obtain ⟨t, ht, htd⟩ := hq ε hε 0
  exact hball (by rw [Metric.mem_ball, dist_eq_norm]; exact htd) (hz t ht)
lemma om_cross (T : Trans V) (B : T.Box) {q r : ℂ} (hr : V.Om q r) (hrn : T.hn r = 0)
    (hrs : T.sp r ∈ Ioo (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) (T₀ : ℝ) :
    ∃ t ≥ T₀, T.mem (V.Fl t q) ∧ ‖V.Fl t q - r‖ < ε := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (B.cross_near hrn hrs hε)
  obtain ⟨t, ht, htd⟩ := hr δ hδ (T₀ + ε)
  obtain ⟨τ, hτ, hm, hd⟩ := hball (y := V.Fl t q) (by rwa [dist_eq_norm])
  refine ⟨t + τ, by linarith [(abs_lt.1 hτ).1], ?_, ?_⟩
  · rw [V.Fl_add]; exact hm
  · rw [V.Fl_add]; exact hd
lemma pb_core (T : Trans V) (B : T.Box) {z wl wh : ℂ} (hl : V.Om z wl) (hh : V.Om z wh)
    (hln : T.hn wl = 0) (hhn : T.hn wh = 0) (hls : T.sp wl ∈ Ioo (0:ℝ) 1)
    (hhs : T.sp wh ∈ Ioo (0:ℝ) 1) (hlt : T.sp wl < T.sp wh)
    (hnp : ∀ t ≥ 0, ∀ P > 0, V.Fl P (V.Fl t z) ≠ V.Fl t z) : False := by
  have hN : 0 < ‖T.u‖ := norm_pos_iff.2 T.hu
  set δ := (T.sp wh - T.sp wl) / 3 with hδdef
  have hδ : 0 < δ := by simp only [δ]; linarith
  have close : ∀ {w y : ℂ}, ‖y - w‖ < δ * ‖T.u‖ → |T.sp y - T.sp w| < δ := fun {w y} h => by
    refine lt_of_le_of_lt (T.abs_sp_sub y w) ?_
    rwa [div_lt_iff₀ hN]
  obtain ⟨α, hα0, hαm, hαd⟩ := om_cross T B hh hhn hhs (mul_pos hδ hN) 0
  obtain ⟨β, hβα, hβm, hβd⟩ := om_cross T B hl hln hls (mul_pos hδ hN) (α + 1)
  obtain ⟨γ, hγβ, hγm, hγd⟩ := om_cross T B hh hhn hhs (mul_pos hδ hN) (β + 1)
  have pα := abs_lt.1 (close hαd)
  have pβ := abs_lt.1 (close hβd)
  have pγ := abs_lt.1 (close hγd)
  obtain ⟨t₁, ht₁α, ht₁β, ht₁m, hgap⟩ := B.exists_pred hαm hβm (by linarith)
  by_cases heq : V.Fl t₁ z = V.Fl β z
  · refine hnp t₁ (by linarith) (β - t₁) (by linarith) ?_
    rw [← V.Fl_add, show t₁ + (β - t₁) = β by ring, heq]
  have hne : T.sp (V.Fl t₁ z) ≠ T.sp (V.Fl β z) := fun e =>
    heq (by rw [T.eq_pt ht₁m.1, T.eq_pt hβm.1, e])
  have hc : T.Consec z t₁ β := ⟨ht₁β, ht₁m, hβm, hgap, hne⟩
  rcases lt_or_gt_of_ne hne with hup | hdown
  · -- increasing at `β`: the earlier crossing `α` is out of order
    rcases eq_or_lt_of_le ht₁α with e | hlt'
    · rw [← e] at hup; linarith
    · have := hc.earlier hlt' hαm
      have h2 : T.sp (V.Fl t₁ z) - T.sp (V.Fl β z) < 0 := by linarith
      have h3 : T.sp (V.Fl α z) - T.sp (V.Fl t₁ z) < 0 := by
        by_contra h4; push Not at h4; nlinarith
      linarith
  · -- decreasing at `β`: the later crossing `γ` is out of order
    have := hc.later B (t := γ) (by linarith) hγm
    have h2 : T.sp (V.Fl β z) - T.sp (V.Fl t₁ z) < 0 := by linarith
    have h3 : T.sp (V.Fl γ z) - T.sp (V.Fl β z) < 0 := by
      by_contra h4; push Not at h4; nlinarith
    linarith
theorem pb {K : Set ℂ} (hK : IsCompact K) (hX : ∀ y ∈ K, V.X y ≠ 0) {z : ℂ}
    (hz : ∀ t ≥ 0, V.Fl t z ∈ K) : ∃ y ∈ K, ∃ P > 0, V.Fl P y = y := by
  by_contra hno
  push Not at hno
  obtain ⟨q, hqK, hq⟩ := om_exists hK hz
  have hqorb : ∀ t, V.Fl t q ∈ K := fun t => om_mem hK.isClosed hz (om_flow hq t)
  obtain ⟨r, hrK, hr⟩ := om_exists (z := q) hK (fun t _ => hqorb t)
  have hXr := hX r hrK
  set T := V.through r hXr
  obtain ⟨B⟩ := Trans.Box.exists' T
  have hrn : T.hn r = 0 := V.through_hn r hXr
  have hrs : T.sp r = 1 / 2 := V.through_sp r hXr
  have hN : 0 < ‖T.u‖ := norm_pos_iff.2 T.hu
  have hrs' : T.sp r ∈ Ioo (0:ℝ) 1 := by rw [hrs]; constructor <;> norm_num
  obtain ⟨a, ha0, ham, had⟩ := om_cross T B hr hrn hrs' (ε := ‖T.u‖ / 4) (by positivity) 0
  obtain ⟨b, hba, hbm, hbd⟩ := om_cross T B hr hrn hrs' (ε := ‖T.u‖ / 4) (by positivity) (a + 1)
  have hint : ∀ {y : ℂ}, ‖y - r‖ < ‖T.u‖ / 4 → T.sp y ∈ Ioo (0:ℝ) 1 := fun {y} h => by
    have h1 := T.abs_sp_sub y r
    have h2 : ‖y - r‖ / ‖T.u‖ < 1 / 4 := by rw [div_lt_iff₀ hN]; linarith
    have := abs_lt.1 (lt_of_le_of_lt h1 h2)
    rw [hrs] at this
    constructor <;> linarith [this.1, this.2]
  have hne : V.Fl a q ≠ V.Fl b q := fun e => by
    refine hno (V.Fl a q) (hqorb a) (b - a) (by linarith) ?_
    rw [← V.Fl_add, show a + (b - a) = b by ring, e]
  have hsp : T.sp (V.Fl a q) ≠ T.sp (V.Fl b q) := fun e =>
    hne (by rw [T.eq_pt ham.1, T.eq_pt hbm.1, e])
  have hnp : ∀ t ≥ 0, ∀ P > 0, V.Fl P (V.Fl t z) ≠ V.Fl t z := fun t ht P hP =>
    hno _ (hz t ht) P hP
  rcases lt_or_gt_of_ne hsp with h1 | h2
  · exact pb_core T B (om_flow hq a) (om_flow hq b) ham.1 hbm.1 (hint had) (hint hbd) h1 hnp
  · exact pb_core T B (om_flow hq b) (om_flow hq a) hbm.1 ham.1 (hint hbd) (hint had) h2 hnp
end LField
end
end Planar
end
section
open Set Filter Topology unitInterval Real
namespace Planar
noncomputable section
lemma ip_self (a : ℂ) : ip a a = ‖a‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl
lemma ip_continuous : Continuous fun p : ℂ × ℂ => ip p.1 p.2 := by
  unfold ip; fun_prop
namespace LField
variable (V : LField)
lemma nsq_deriv (w : ℂ) (t : ℝ) :
    HasDerivAt (fun t => ‖V.Fl t w‖ ^ 2) (2 * ip (V.X (V.Fl t w)) (V.Fl t w)) t := by
  have hre : HasDerivAt (fun t => (V.Fl t w).re) (V.X (V.Fl t w)).re t := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (V.Fl_deriv w t)
    rw [Complex.reCLM_apply] at this; exact this
  have him : HasDerivAt (fun t => (V.Fl t w).im) (V.X (V.Fl t w)).im t := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (V.Fl_deriv w t)
    rw [Complex.imCLM_apply] at this; exact this
  have h2 : HasDerivAt (fun t => (V.Fl t w).re * (V.Fl t w).re + (V.Fl t w).im * (V.Fl t w).im)
      (2 * ip (V.X (V.Fl t w)) (V.Fl t w)) t := by
    refine ((hre.mul hre).add (him.mul him)).congr_deriv ?_
    simp only [ip]; ring
  have e : (fun t => ‖V.Fl t w‖ ^ 2) =
      fun t => (V.Fl t w).re * (V.Fl t w).re + (V.Fl t w).im * (V.Fl t w).im := by
    funext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [e]; exact h2
lemma ipX_continuous (w : ℂ) : Continuous fun t => ip (V.X (V.Fl t w)) (V.Fl t w) :=
  ip_continuous.comp ((V.lip.continuous.comp (V.Fl_continuous_t w)).prodMk (V.Fl_continuous_t w))
lemma nsq_strictMono_near {w : ℂ} {t₀ : ℝ} (h : 0 < ip (V.X (V.Fl t₀ w)) (V.Fl t₀ w)) :
    ∃ ε > 0, StrictMonoOn (fun t => ‖V.Fl t w‖ ^ 2) (Icc (t₀ - ε) (t₀ + ε)) := by
  have hev := (V.ipX_continuous w).continuousAt (x := t₀) |>.eventually (lt_mem_nhds h)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, half_pos hε, strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t _ => (V.nsq_deriv w t).continuousAt.continuousWithinAt) ?_⟩
  intro t ht
  rw [interior_Icc] at ht
  rw [(V.nsq_deriv w t).deriv]
  have : dist t t₀ < ε := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have := hball this
  positivity
lemma stay_out {ρ : ℝ} (hρ : 0 < ρ) (hout : ∀ y, ‖y‖ = ρ → 0 < ip (V.X y) y) {w : ℂ} {s t : ℝ}
    (hs : ρ ≤ ‖V.Fl s w‖) (hst : s < t) : ρ < ‖V.Fl t w‖ := by
  set g := fun t => ‖V.Fl t w‖ ^ 2
  have gc : Continuous g := (continuous_norm.comp (V.Fl_continuous_t w)).pow 2
  have key : ∀ τ, g τ = ρ ^ 2 → ∃ ε > 0, StrictMonoOn g (Icc (τ - ε) (τ + ε)) := fun τ hτ => by
    refine V.nsq_strictMono_near (hout _ ?_)
    have : ‖V.Fl τ w‖ ^ 2 = ρ ^ 2 := hτ
    nlinarith [norm_nonneg (V.Fl τ w), sq_nonneg (‖V.Fl τ w‖ - ρ), sq_nonneg (‖V.Fl τ w‖ + ρ)]
  have hgs : ρ ^ 2 ≤ g s := by simp only [g]; nlinarith
  have weak : ∀ t, s ≤ t → ρ ^ 2 ≤ g t := by
    intro t hst'
    by_contra hlt
    push Not at hlt
    set S := {τ ∈ Icc s t | ρ ^ 2 ≤ g τ}
    have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const gc)
    have hne : S.Nonempty := ⟨s, ⟨le_rfl, hst'⟩, hgs⟩
    set τ₁ := sSup S
    have hτ₁ : τ₁ ∈ S := hS.sSup_mem hne
    have hτ₁t : τ₁ < t := lt_of_le_of_ne hτ₁.1.2 (fun e => by rw [e] at hτ₁; linarith [hτ₁.2])
    have after : ∀ τ ∈ Ioc τ₁ t, g τ < ρ ^ 2 := fun τ hτ => by
      by_contra hc; push Not at hc
      have := le_csSup hS.bddAbove ⟨⟨by linarith [hτ₁.1.1, hτ.1], hτ.2⟩, hc⟩
      linarith [hτ.1]
    rcases eq_or_lt_of_le hτ₁.2 with e | hgt
    · obtain ⟨ε, hε, hmono⟩ := key τ₁ e.symm
      set τ := min (τ₁ + ε) t
      have hτ : τ ∈ Ioc τ₁ t := ⟨lt_min (by linarith) hτ₁t, min_le_right _ _⟩
      have := hmono (a := τ₁) (b := τ) ⟨by linarith, by linarith⟩
        ⟨by linarith [hτ.1], min_le_left _ _⟩ hτ.1
      linarith [after τ hτ]
    · have hev := gc.continuousAt (x := τ₁) |>.eventually (lt_mem_nhds hgt)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
      set τ := min (τ₁ + ε / 2) t
      have hτ : τ ∈ Ioc τ₁ t := ⟨lt_min (by linarith) hτ₁t, min_le_right _ _⟩
      have : dist τ τ₁ < ε := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left (τ₁ + ε / 2) t, hτ.1]
      linarith [hball this, after τ hτ]
  have ht := weak t hst.le
  rcases eq_or_lt_of_le ht with e | hgt
  · obtain ⟨ε, hε, hmono⟩ := key t e.symm
    set τ := max (t - ε) ((s + t) / 2)
    have hτs : s ≤ τ := le_max_of_le_right (by linarith)
    have hτt : τ < t := max_lt (by linarith) (by linarith)
    have := hmono ⟨le_max_left _ _, by linarith⟩ ⟨by linarith, by linarith⟩ hτt
    linarith [weak τ hτs]
  · have h0 : 0 ≤ ‖V.Fl t w‖ := norm_nonneg _
    simp only [g] at hgt
    nlinarith
lemma stay_in_back {ρ : ℝ} (hρ : 0 < ρ) (hout : ∀ y, ‖y‖ = ρ → 0 < ip (V.X y) y) {w : ℂ} {s t : ℝ}
    (hs : ‖V.Fl s w‖ ≤ ρ) (hts : t < s) : ‖V.Fl t w‖ < ρ := by
  by_contra hc; push Not at hc
  have := V.stay_out hρ hout hc hts
  linarith
lemma exit_ball {r₀ c : ℝ} (hc : 0 < c) (hsrc : ∀ y, ‖y‖ ≤ r₀ → c * ‖y‖ ^ 2 ≤ ip (V.X y) y)
    {w : ℂ} (hw : w ≠ 0) : ∃ t ≥ 0, r₀ ≤ ‖V.Fl t w‖ := by
  by_contra hno
  push Not at hno
  set g := fun t => ‖V.Fl t w‖ ^ 2
  set h := fun t => g t * Real.exp (-(2 * c) * t)
  have hderiv : ∀ t, HasDerivAt h (2 * ip (V.X (V.Fl t w)) (V.Fl t w) * Real.exp (-(2 * c) * t) +
      g t * (Real.exp (-(2 * c) * t) * (-(2 * c)))) t := fun t => by
    have h2 := ((hasDerivAt_id t).const_mul (-(2 * c))).exp
    simp only [mul_one, id] at h2
    exact (V.nsq_deriv w t).mul h2
  have hmono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    have := hsrc _ (hno t (le_of_lt ht)).le
    have he := Real.exp_pos (-(2 * c) * t)
    simp only [g]
    nlinarith
  have hg0 : 0 < g 0 := by simp only [g, V.Fl_zero]; positivity
  have hr₀ : 0 < r₀ := lt_of_le_of_lt (norm_nonneg _) (hno 0 le_rfl)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, r₀ ^ 2 / g 0 < Real.exp (2 * c * t) := by
    refine ⟨(Real.log (r₀ ^ 2 / g 0) + 1) / (2 * c), ?_⟩
    rw [show 2 * c * ((Real.log (r₀ ^ 2 / g 0) + 1) / (2 * c)) = Real.log (r₀ ^ 2 / g 0) + 1 by
      field_simp]
    calc r₀ ^ 2 / g 0 = Real.exp (Real.log (r₀ ^ 2 / g 0)) := (Real.exp_log (by positivity)).symm
      _ < _ := Real.exp_lt_exp.2 (by linarith)
  have ht0 : 0 ≤ t := by
    by_contra hneg; push Not at hneg
    have : Real.exp (2 * c * t) < 1 := by
      have := Real.exp_lt_exp.2 (show 2 * c * t < 0 by nlinarith)
      rwa [Real.exp_zero] at this
    have h1 : r₀ ^ 2 / g 0 < 1 := by linarith
    have h2 : g 0 < r₀ ^ 2 := by
      have := hno 0 le_rfl; simp only [g]; nlinarith [norm_nonneg (V.Fl 0 w)]
    rw [div_lt_one hg0] at h1
    linarith
  have hm := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht0) ht0
  simp only [h, mul_zero, Real.exp_zero, mul_one] at hm
  have hgt : g 0 * Real.exp (2 * c * t) ≤ g t := by
    have hm' : g 0 ≤ g t / Real.exp (2 * c * t) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, show -(2 * c * t) = -(2 * c) * t by ring]; exact hm
    rwa [le_div_iff₀ (Real.exp_pos _)] at hm'
  have hlt : g t < r₀ ^ 2 := by
    have := hno t ht0; simp only [g]; nlinarith [norm_nonneg (V.Fl t w)]
  rw [div_lt_iff₀ hg0] at ht
  nlinarith
variable {V}
lemma SourceDisk.hR (S : SourceDisk V) : 0 < S.R := S.hr₀.trans S.hr₀1
lemma SourceDisk.out₀ (S : SourceDisk V) : ∀ y, ‖y‖ = S.r₀ → 0 < ip (V.X y) y := fun y hy => by
  have := S.src y hy.le
  rw [hy] at this
  have := mul_pos S.hc (pow_pos S.hr₀ 2)
  linarith
lemma SourceDisk.no_per_annulus (S : SourceDisk V) {y : ℂ} (h0 : S.r₀ ≤ ‖y‖) (h1 : ‖y‖ ≤ S.R)
    {P : ℝ} (hP : 0 < P) (hper : V.Fl P y = y) : False := by
  rcases eq_or_lt_of_le h1 with e | hlt
  · have := V.stay_out S.hR S.out (s := 0) (t := P) (w := y) (by rw [V.Fl_zero, e]) hP
    rw [hper, e] at this; exact lt_irrefl _ this
  · exact S.noper y (lt_of_lt_of_le S.hr₀ h0) hlt P hP hper
lemma isCompact_annulus (a b : ℝ) : IsCompact {y : ℂ | a ≤ ‖y‖ ∧ ‖y‖ ≤ b} :=
  (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun y hy => by rw [mem_closedBall_zero_iff]; exact hy.2)
theorem SourceDisk.exit (S : SourceDisk V) {w : ℂ} (hw : w ≠ 0) : ∃ t ≥ 0, S.R ≤ ‖V.Fl t w‖ := by
  by_contra hno
  push Not at hno
  obtain ⟨t₁, ht₁, ht₁r⟩ := V.exit_ball S.hc S.src hw
  have hK : ∀ t ≥ 0, V.Fl t (V.Fl t₁ w) ∈ {y : ℂ | S.r₀ ≤ ‖y‖ ∧ ‖y‖ ≤ S.R} := by
    intro t ht
    rw [← V.Fl_add]
    refine ⟨?_, (hno _ (by linarith)).le⟩
    rcases eq_or_lt_of_le ht with e | hpos
    · rw [← e, add_zero]; exact ht₁r
    · exact (V.stay_out S.hr₀ S.out₀ ht₁r (by linarith : t₁ < t₁ + t)).le
  obtain ⟨y, hy, P, hP, hper⟩ := pb (isCompact_annulus _ _) (fun y hy => S.nz y hy.1 hy.2) hK
  exact S.no_per_annulus hy.1 hy.2 hP hper
end LField
end
end Planar
end
section
open Set Filter Topology Metric Asymptotics
open scoped ContDiff
universe u
namespace Superpose
noncomputable section
variable {α : Type*} [TopologicalSpace α] [CompactSpace α]
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma unif_taylor {G : E → F} (hG : ContDiff ℝ 1 G) {K : Set E} (hK : IsCompact K) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ v : E, ‖v‖ < δ →
      ‖G (x + v) - G x - fderiv ℝ G x v‖ ≤ ε * ‖v‖ := by
  intro ε hε
  set S := cthickening 1 K
  have hS : IsCompact S := hK.cthickening
  have hcont : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by norm_num)
  obtain ⟨δ₀, hδ₀, hU⟩ := Metric.uniformContinuousOn_iff.1
    (hS.uniformContinuousOn_of_continuous hcont.continuousOn) ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun x hx v hv => ?_⟩
  have hdiff : Differentiable ℝ G := hG.differentiable (by norm_num)
  set f : E → F := fun w => G w - fderiv ℝ G x w
  have hfd : ∀ w, HasFDerivAt f (fderiv ℝ G w - fderiv ℝ G x) w := fun w =>
    (hdiff w).hasFDerivAt.sub (fderiv ℝ G x).hasFDerivAt
  have hball : closedBall x ‖v‖ ⊆ S := by
    intro w hw
    refine Metric.mem_cthickening_of_dist_le w x 1 K hx ?_
    have := mem_closedBall.1 hw
    linarith [min_le_right δ₀ 1]
  have hbound : ∀ w ∈ closedBall x ‖v‖, ‖fderiv ℝ f w‖ ≤ ε := by
    intro w hw
    rw [(hfd w).fderiv]
    have hxS : x ∈ S := Metric.self_subset_cthickening K hx
    have hd : dist w x < δ₀ := lt_of_le_of_lt (mem_closedBall.1 hw)
      (lt_of_lt_of_le hv (min_le_left _ _))
    have := hU w (hball hw) x hxS hd
    rw [dist_eq_norm] at this
    exact this.le
  have hmv := (convex_closedBall x ‖v‖).norm_image_sub_le_of_norm_fderiv_le (y := x + v)
    (fun w _ => (hfd w).differentiableAt) hbound (mem_closedBall_self (norm_nonneg v))
    (by simp [mem_closedBall, dist_eq_norm])
  have e1 : f (x + v) - f x = G (x + v) - G x - fderiv ℝ G x v := by
    simp only [f, map_add]; abel
  rw [e1, add_sub_cancel_left] at hmv
  exact hmv
def N (G : E → F) (hG : Continuous G) (γ : C(α, E)) : C(α, F) :=
  (⟨G, hG⟩ : C(E, F)).comp γ
lemma N_apply (G : E → F) (hG : Continuous G) (γ : C(α, E)) (s : α) : N G hG γ s = G (γ s) := rfl
def B : C(α, E →L[ℝ] F) →L[ℝ] C(α, E) →L[ℝ] C(α, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : C(α, E →L[ℝ] F)) (h : C(α, E)) =>
      (⟨fun s => A s (h s), A.continuous.clm_apply h.continuous⟩ : C(α, F)))
      (fun A A' h => by ext s; simp)
      (fun r A h => by ext s; simp)
      (fun A h h' => by ext s; simp)
      (fun r A h => by ext s; simp))
    1 (fun A h => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg h))).2 fun s => ?_
      simp only [LinearMap.mk₂_apply, ContinuousMap.coe_mk]
      exact ((A s).le_opNorm (h s)).trans (mul_le_mul (A.norm_coe_le_norm s)
        (h.norm_coe_le_norm s) (norm_nonneg _) (norm_nonneg _)))
lemma B_apply (A : C(α, E →L[ℝ] F)) (h : C(α, E)) (s : α) : B A h s = A s (h s) := rfl
lemma N_continuous {G : E → F} (hG : Continuous G) : Continuous (N (α := α) G hG) := by
  refine continuous_iff_continuousAt.2 fun γ₀ => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hK : IsCompact (range γ₀) := isCompact_range γ₀.continuous
  have hS : IsCompact (cthickening 1 (range γ₀)) := hK.cthickening
  obtain ⟨δ₀, hδ₀, hU⟩ := Metric.uniformContinuousOn_iff.1
    (hS.uniformContinuousOn_of_continuous hG.continuousOn) (ε / 2) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun γ hγ => ?_⟩
  have hpt : ∀ s, dist (γ s) (γ₀ s) < min δ₀ 1 := fun s =>
    lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist s) hγ
  have hle : dist (N G hG γ) (N G hG γ₀) ≤ ε / 2 := by
    refine (ContinuousMap.dist_le (by positivity)).2 fun s => ?_
    simp only [N_apply]
    have h0 : γ₀ s ∈ cthickening 1 (range γ₀) :=
      Metric.self_subset_cthickening _ ⟨s, rfl⟩
    have h1 : γ s ∈ cthickening 1 (range γ₀) :=
      Metric.mem_cthickening_of_dist_le _ (γ₀ s) 1 _ ⟨s, rfl⟩
        ((hpt s).le.trans (min_le_right _ _))
    exact (hU _ h1 _ h0 (lt_of_lt_of_le (hpt s) (min_le_left _ _))).le
  linarith
lemma N_hasFDerivAt {G : E → F} (hG : ContDiff ℝ 1 G) (γ₀ : C(α, E)) :
    HasFDerivAt (N G hG.continuous)
      (B (N (fderiv ℝ G) (hG.continuous_fderiv (by norm_num)) γ₀)) γ₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hT⟩ := unif_taylor hG (isCompact_range γ₀.continuous) c hc
  filter_upwards [Metric.ball_mem_nhds (0 : C(α, E)) hδ] with h hh
  rw [mem_ball_zero_iff] at hh
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
  simp only [ContinuousMap.sub_apply, N_apply, B_apply, ContinuousMap.add_apply]
  calc ‖G (γ₀ s + h s) - G (γ₀ s) - fderiv ℝ G (γ₀ s) (h s)‖ ≤ c * ‖h s‖ :=
        hT _ ⟨s, rfl⟩ _ (lt_of_le_of_lt (h.norm_coe_le_norm s) hh)
    _ ≤ c * ‖h‖ := by gcongr; exact h.norm_coe_le_norm s
theorem N_contDiff : ∀ (n : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} (hG : ContDiff ℝ n G), ContDiff ℝ n (N (α := α) G hG.continuous) := by
  intro n
  induction n with
  | zero =>
    intro F _ _ G hG
    exact contDiff_zero.2 (N_continuous hG.continuous)
  | succ n ih =>
    intro F _ _ G hG
    have hG1 : ContDiff ℝ 1 G := hG.of_le (by
      have : ((1 : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      simpa using this)
    have hDG : ContDiff ℝ n (fderiv ℝ G) := hG.fderiv_right (by push_cast; rfl)
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    have hG' : ContDiff ℝ ((n : WithTop ℕ∞) + 1) G := hcast ▸ hG
    change ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (N G hG'.continuous)
    rw [hcast, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun γ => B (N (fderiv ℝ G) hDG.continuous γ), ?_, fun γ => ?_⟩
    · exact B.contDiff.comp (ih hDG)
    · exact N_hasFDerivAt hG1 γ
end
end Superpose
end
section
open Set Filter Topology MeasureTheory intervalIntegral unitInterval
open scoped ContDiff
namespace SmoothFlow
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
def ext (γ : C(I, E)) (s : ℝ) : E := γ (projIcc 0 1 zero_le_one s)
lemma ext_continuous (γ : C(I, E)) : Continuous (ext γ) :=
  γ.continuous.comp continuous_projIcc
lemma ext_coe (γ : C(I, E)) (t : I) : ext γ t = γ t := by
  simp [ext, projIcc_val]
lemma norm_ext_le (γ : C(I, E)) (s : ℝ) : ‖ext γ s‖ ≤ ‖γ‖ := γ.norm_coe_le_norm _
def Vlin : C(I, E) →ₗ[ℝ] C(I, E) where
  toFun γ := ⟨fun t => ∫ s in (0:ℝ)..(t : ℝ), ext γ s,
    (continuous_iff_continuousAt.2 fun t =>
      ((ext_continuous γ).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt).comp
        continuous_subtype_val⟩
  map_add' γ δ := by
    ext t
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
    rw [← intervalIntegral.integral_add ((ext_continuous γ).intervalIntegrable _ _)
      ((ext_continuous δ).intervalIntegrable _ _)]
    rfl
  map_smul' r γ := by
    ext t
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply]
    rw [← intervalIntegral.integral_smul]
    rfl
lemma Vlin_apply (γ : C(I, E)) (t : I) : Vlin γ t = ∫ s in (0:ℝ)..(t : ℝ), ext γ s := rfl
def V : C(I, E) →L[ℝ] C(I, E) :=
  Vlin.mkContinuous 1 fun γ => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => ?_
    rw [Vlin_apply]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := ‖γ‖) (f := ext γ) (fun s _ => norm_ext_le γ s)
    refine h.trans ?_
    have : |(t : ℝ) - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
    nlinarith [norm_nonneg γ]
lemma V_apply (γ : C(I, E)) (t : I) : V γ t = ∫ s in (0:ℝ)..(t : ℝ), ext γ s := rfl
def T (A : C(I, E →L[ℝ] E)) : C(I, E) →L[ℝ] C(I, E) :=
  (V : C(I, E) →L[ℝ] C(I, E)).comp (Superpose.B A)
lemma T_pow_apply_le (A : C(I, E →L[ℝ] E)) (n : ℕ) (γ : C(I, E)) (t : I) :
    ‖((T A) ^ n) γ t‖ ≤ (‖A‖ * t) ^ n / n.factorial * ‖γ‖ := by
  induction n generalizing t with
  | zero => simp [γ.norm_coe_le_norm]
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    simp only [T, ContinuousLinearMap.coe_comp', Function.comp_apply, V_apply]
    have hint : IntervalIntegrable (fun s : ℝ => ‖A‖ * ((‖A‖ * s) ^ n / n.factorial * ‖γ‖))
        volume 0 t := (by fun_prop : Continuous fun s : ℝ =>
          ‖A‖ * ((‖A‖ * s) ^ n / n.factorial * ‖γ‖)).intervalIntegrable _ _
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) t.2.1
      (f := ext (Superpose.B A ((T A ^ n) γ)))
      (g := fun s : ℝ => ‖A‖ * ((‖A‖ * s) ^ n / n.factorial * ‖γ‖))
      (Eventually.of_forall fun s hs => by
        have hs01 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2.trans t.2.2⟩
        have hproj : projIcc (0:ℝ) 1 zero_le_one s = ⟨s, hs01⟩ := projIcc_of_mem _ hs01
        simp only [ext, hproj, Superpose.B_apply]
        calc ‖A ⟨s, hs01⟩ (((T A) ^ n) γ ⟨s, hs01⟩)‖
            ≤ ‖A ⟨s, hs01⟩‖ * ‖((T A) ^ n) γ ⟨s, hs01⟩‖ := (A _).le_opNorm _
          _ ≤ ‖A‖ * ((‖A‖ * s) ^ n / n.factorial * ‖γ‖) :=
              mul_le_mul (A.norm_coe_le_norm _) (ih ⟨s, hs01⟩) (norm_nonneg _)
                (by positivity))
      hint
    refine hb.trans (le_of_eq ?_)
    have e : (fun s : ℝ => ‖A‖ * ((‖A‖ * s) ^ n / n.factorial * ‖γ‖)) =
        fun s => (‖A‖ ^ (n + 1) / n.factorial * ‖γ‖) * s ^ n := by
      funext s; ring
    rw [e, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
    push_cast
    field_simp
    ring
lemma T_pow_norm_le (A : C(I, E →L[ℝ] E)) (n : ℕ) :
    ‖(T A) ^ n‖ ≤ ‖A‖ ^ n / n.factorial := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun γ => ?_
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  refine (T_pow_apply_le A n γ t).trans ?_
  have hA : 0 ≤ ‖A‖ := by positivity
  have h1 : ‖A‖ * (t : ℝ) ≤ ‖A‖ := mul_le_of_le_one_right hA t.2.2
  have h0 : 0 ≤ ‖A‖ * (t : ℝ) := mul_nonneg hA t.2.1
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg γ)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ h0 h1 n
lemma isUnit_one_sub {R : Type*} [NormedRing R] [HasSummableGeomSeries R] (x : R) (n : ℕ)
    (hn : ‖x ^ n‖ < 1) : IsUnit (1 - x) := by
  set u := Units.oneSub (x ^ n) hn
  set S := ∑ i ∈ Finset.range n, x ^ i
  have hu : (u : R) = 1 - x ^ n := rfl
  have h1 : (1 - x) * S = u := by rw [hu, mul_neg_geom_sum]
  have h2 : S * (1 - x) = u := by rw [hu, geom_sum_mul_neg]
  have hx : Commute x (x ^ n) := Commute.self_pow x n
  have hc : Commute (1 - x) (u : R) := by
    rw [hu]
    exact (Commute.one_left _).sub_left ((Commute.one_right x).sub_right hx)
  have hci := hc.units_inv_right
  refine isUnit_iff_exists.2 ⟨S * ↑u⁻¹, ?_, ?_⟩
  · rw [← mul_assoc, h1, Units.mul_inv]
  · rw [mul_assoc, ← hci.eq, ← mul_assoc, h2, Units.mul_inv]
end
end SmoothFlow
end
section
open Set Filter Topology MeasureTheory intervalIntegral unitInterval
open scoped ContDiff NNReal
universe u
namespace SmoothFlow
noncomputable section
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma oneSubT_isUnit (A : C(I, E →L[ℝ] E)) : IsUnit (1 - T A) := by
  have ht := (Real.summable_pow_div_factorial ‖A‖).tendsto_atTop_zero
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds one_pos)).exists
  exact isUnit_one_sub (T A) n (lt_of_le_of_lt (T_pow_norm_le A n) hn)
def constL : E →L[ℝ] C(I, E) :=
  LinearMap.mkContinuous
    { toFun := fun y => ContinuousMap.const I y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun y => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl)
lemma constL_apply (y : E) (t : I) : constL y t = y := rfl
def P0 : C(I, ℝ × E) := ⟨fun t => ((t : ℝ), 0), by fun_prop⟩
def Lin : C(I, E) →L[ℝ] C(I, ℝ × E) :=
  LinearMap.mkContinuous
    { toFun := fun γ => (⟨fun t => ((0 : ℝ), γ t), by fun_prop⟩ : C(I, ℝ × E))
      map_add' := fun γ δ => by ext t <;> simp
      map_smul' := fun r γ => by ext t <;> simp }
    1 (fun γ => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, Prod.norm_def,
        norm_zero]
      exact max_le (norm_nonneg _) (γ.norm_coe_le_norm t))
lemma Lin_apply (γ : C(I, E)) (t : I) : Lin γ t = ((0 : ℝ), γ t) := rfl
lemma graph_apply (γ : C(I, E)) (t : I) :
    ((P0 (E := E)) + Lin γ) t = ((t : ℝ), γ t) := by
  rw [ContinuousMap.add_apply, Lin_apply]; simp [P0]
variable (X : ℝ → E → E)
def G (p : ℝ × E) : E := X p.1 p.2
variable {X}
def Nx (hG : Continuous (G X)) (γ : C(I, E)) : C(I, E) :=
  Superpose.N (G X) hG ((P0 (E := E)) + Lin γ)
lemma Nx_apply (hG : Continuous (G X)) (γ : C(I, E)) (t : I) : Nx hG γ t = X t (γ t) := by
  simp only [Nx, Superpose.N_apply, G]
  rw [graph_apply]
def Ψ (hG : Continuous (G X)) (q : E × C(I, E)) : C(I, E) :=
  q.2 - constL q.1 - V (Nx hG q.2)
def Φ (hG : Continuous (G X)) (q : E × C(I, E)) : E × C(I, E) := (q.1, Ψ hG q)
lemma contDiff_Φ (hG : ContDiff ℝ ∞ (G X)) : ContDiff ℝ ∞ (Φ hG.continuous) := by
  have hN : ContDiff ℝ ∞ (fun γ : C(I, E) => Nx hG.continuous γ) := by
    rw [contDiff_infty]
    intro n
    have := Superpose.N_contDiff (α := I) n (hG.of_le (by exact_mod_cast le_top))
    exact this.comp (contDiff_const.add (Lin (E := E)).contDiff)
  unfold Φ Ψ
  refine contDiff_fst.prodMk ?_
  exact (contDiff_snd.sub (constL.contDiff.comp contDiff_fst)).sub
    (V.contDiff.comp (hN.comp contDiff_snd))
def Afield (hG : ContDiff ℝ ∞ (G X)) (γ₀ : C(I, E)) : C(I, E →L[ℝ] E) :=
  ⟨fun t => (fderiv ℝ (G X) ((t : ℝ), γ₀ t)).comp (ContinuousLinearMap.inr ℝ ℝ E), by
    have hc : Continuous (fderiv ℝ (G X)) := hG.continuous_fderiv (by simp)
    exact (hc.comp (continuous_subtype_val.prodMk γ₀.continuous)).clm_comp continuous_const⟩
lemma hasFDerivAt_Nx (hG : ContDiff ℝ ∞ (G X)) (γ₀ : C(I, E)) :
    HasFDerivAt (Nx hG.continuous) (Superpose.B (Afield hG γ₀)) γ₀ := by
  have hG1 : ContDiff ℝ 1 (G X) := hG.of_le (by exact_mod_cast le_top)
  have h1 := Superpose.N_hasFDerivAt (α := I) hG1 ((P0 (E := E)) + Lin γ₀)
  have h2 : HasFDerivAt (fun γ : C(I, E) => (P0 (E := E)) + Lin γ) (Lin (E := E)) γ₀ :=
    ((Lin (E := E)).hasFDerivAt).const_add P0
  have := h1.comp γ₀ h2
  refine (this.congr_fderiv ?_ : HasFDerivAt (Nx hG.continuous) _ γ₀)
  refine ContinuousLinearMap.ext fun (h : C(I, E)) => ?_
  apply ContinuousMap.ext
  intro t
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, Superpose.B_apply,
    Superpose.N_apply, Afield, ContinuousMap.coe_mk, ContinuousLinearMap.coe_comp']
  rw [graph_apply, Lin_apply]
  rfl
def Φlin (A : C(I, E →L[ℝ] E)) : E × C(I, E) →L[ℝ] E × C(I, E) :=
  (ContinuousLinearMap.fst ℝ E C(I, E)).prod
    ((1 - T A).comp (ContinuousLinearMap.snd ℝ E C(I, E)) -
      (constL : E →L[ℝ] C(I, E)).comp (ContinuousLinearMap.fst ℝ E C(I, E)))
lemma hasFDerivAt_Φ (hG : ContDiff ℝ ∞ (G X)) (q : E × C(I, E)) :
    HasFDerivAt (Φ hG.continuous) (Φlin (Afield hG q.2)) q := by
  have hN := (hasFDerivAt_Nx hG q.2).comp q (hasFDerivAt_snd (p := q))
  have hV := (V : C(I, E) →L[ℝ] C(I, E)).hasFDerivAt.comp q hN
  have hc := (constL : E →L[ℝ] C(I, E)).hasFDerivAt.comp q (hasFDerivAt_fst (p := q))
  have hΨ := ((hasFDerivAt_snd (p := q)).sub hc).sub hV
  have := (hasFDerivAt_fst (p := q)).prodMk hΨ
  refine (this.congr_fderiv ?_ : HasFDerivAt (Φ hG.continuous) _ q)
  refine ContinuousLinearMap.ext fun r => ?_
  simp only [Φlin, T, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, ContinuousLinearMap.coe_sub', Pi.sub_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  congr 1
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply]
  abel
def ΦlinEquiv (A : C(I, E →L[ℝ] E)) : (E × C(I, E)) ≃L[ℝ] (E × C(I, E)) :=
  let u := (oneSubT_isUnit A).unit
  ContinuousLinearEquiv.equivOfInverse (Φlin A)
    ((ContinuousLinearMap.fst ℝ E C(I, E)).prod
      ((↑u⁻¹ : C(I, E) →L[ℝ] C(I, E)).comp ((ContinuousLinearMap.snd ℝ E C(I, E)) +
        (constL : E →L[ℝ] C(I, E)).comp (ContinuousLinearMap.fst ℝ E C(I, E)))))
    (fun r => by
      have hu : (u : C(I, E) →L[ℝ] C(I, E)) = 1 - T A := (oneSubT_isUnit A).unit_spec
      show (r.1, (↑u⁻¹ : C(I, E) →L[ℝ] C(I, E)) (((1 - T A) r.2 - constL r.1) + constL r.1)) = r
      rw [sub_add_cancel, ← hu, ← ContinuousLinearMap.mul_apply, Units.inv_mul,
        ContinuousLinearMap.one_apply])
    (fun r => by
      have hu : (u : C(I, E) →L[ℝ] C(I, E)) = 1 - T A := (oneSubT_isUnit A).unit_spec
      show (r.1, (1 - T A) ((↑u⁻¹ : C(I, E) →L[ℝ] C(I, E)) (r.2 + constL r.1)) - constL r.1) = r
      rw [← hu, ← ContinuousLinearMap.mul_apply, Units.mul_inv, ContinuousLinearMap.one_apply,
        add_sub_cancel_right])
lemma ΦlinEquiv_coe (A : C(I, E →L[ℝ] E)) :
    ((ΦlinEquiv A : (E × C(I, E)) →L[ℝ] (E × C(I, E)))) = Φlin A := by
  ext r <;> rfl
variable {L : ℝ≥0}
lemma path_eq_flow (hX : Continuous fun p : ℝ × E => X p.1 p.2) (hL : ∀ t, LipschitzWith L (X t))
    (η : C(I, E)) (y : E) (hη : ∀ s : I, η s = y + ∫ r in (0:ℝ)..(s : ℝ), X r (ext η r)) :
    ∀ s : I, η s = GlobalFlow.flow X s y := by
  set F : ℝ → E := fun τ => y + ∫ r in (0:ℝ)..τ, X r (ext η r)
  have hc : Continuous fun r => X r (ext η r) := hX.comp (continuous_id.prodMk (ext_continuous η))
  have hF : ∀ τ, HasDerivAt F (X τ (ext η τ)) τ := fun τ =>
    (hc.integral_hasStrictDerivAt 0 τ).hasDerivAt.const_add y
  have hFη : ∀ τ ∈ Icc (0:ℝ) 1, F τ = ext η τ := by
    intro τ hτ
    have := hη ⟨τ, hτ⟩
    simp only [ext, projIcc_of_mem _ hτ] at this ⊢
    exact this.symm
  have hfl : ∀ τ, HasDerivAt (fun τ => GlobalFlow.flow X τ y) (X τ (GlobalFlow.flow X τ y)) τ :=
    GlobalFlow.flow_hasDerivAt hX hL y
  have heq := ODE_solution_unique_of_mem_Icc_right (v := X) (s := fun _ => Set.univ) (K := L)
    (a := 0) (b := 1) (f := F) (g := fun τ => GlobalFlow.flow X τ y)
    (fun t _ => (hL t).lipschitzOnWith)
    (continuous_iff_continuousAt.2 fun τ => (hF τ).continuousAt).continuousOn
    (fun τ hτ => by
      have := (hF τ).hasDerivWithinAt (s := Ici τ)
      rwa [← hFη τ ⟨hτ.1, hτ.2.le⟩] at this)
    (fun _ _ => trivial)
    (continuous_iff_continuousAt.2 fun τ => (hfl τ).continuousAt).continuousOn
    (fun τ _ => (hfl τ).hasDerivWithinAt) (fun _ _ => trivial)
    (by simp [F, GlobalFlow.flow_zero hX hL])
  intro s
  have h1 : F s = GlobalFlow.flow X s y := heq s.2
  rw [← h1, hFη s s.2, ext_coe]
lemma ext_Nx (hG : Continuous (G X)) (γ : C(I, E)) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ext (Nx hG γ) r = X r (ext γ r) := by
  have h := Nx_apply hG γ ⟨r, hr⟩
  simp only [ext, projIcc_of_mem _ hr] at h ⊢
  exact h
lemma Ψ_eq_zero_iff (hG : Continuous (G X)) (q : E × C(I, E)) :
    Ψ hG q = 0 ↔ ∀ s : I, q.2 s = q.1 + ∫ r in (0:ℝ)..(s : ℝ), X r (ext q.2 r) := by
  have key : ∀ s : I, V (Nx hG q.2) s = ∫ r in (0:ℝ)..(s : ℝ), X r (ext q.2 r) := by
    intro s
    rw [V_apply]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le s.2.1] at hr
    exact ext_Nx hG q.2 ⟨hr.1, hr.2.trans s.2.2⟩
  constructor
  · intro h s
    have := congrArg (fun γ : C(I, E) => γ s) h
    simp only [Ψ, ContinuousMap.sub_apply, constL_apply, ContinuousMap.zero_apply, key] at this
    rw [sub_sub, sub_eq_zero] at this
    exact this
  · intro h
    ext s
    simp only [Ψ, ContinuousMap.sub_apply, constL_apply, ContinuousMap.zero_apply, key]
    rw [h s]; abel
theorem flow_contDiff (hG : ContDiff ℝ ∞ (G X)) (hL : ∀ t, LipschitzWith L (X t)) (t : I) :
    ContDiff ℝ ∞ (GlobalFlow.flow X t) := by
  have hX : Continuous fun p : ℝ × E => X p.1 p.2 := hG.continuous
  refine contDiff_iff_contDiffAt.2 fun y₀ => ?_
  have hfc : ∀ y, Continuous fun s : ℝ => GlobalFlow.flow X s y := fun y =>
    continuous_iff_continuousAt.2 fun s => (GlobalFlow.flow_hasDerivAt hX hL y s).continuousAt
  set γ₀ : C(I, E) := ⟨fun s => GlobalFlow.flow X s y₀, (hfc y₀).comp continuous_subtype_val⟩
  have hΨ0 : Ψ hG.continuous (y₀, γ₀) = 0 := by
    rw [Ψ_eq_zero_iff]
    intro s
    show GlobalFlow.flow X s y₀ = y₀ + ∫ r in (0:ℝ)..(s : ℝ), X r (ext γ₀ r)
    have hc : Continuous fun r => X r (GlobalFlow.flow X r y₀) :=
      hX.comp (continuous_id.prodMk (hfc y₀))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => GlobalFlow.flow_hasDerivAt hX hL y₀ r) (hc.intervalIntegrable 0 s)
    rw [GlobalFlow.flow_zero hX hL] at hint
    have hcongr : (∫ r in (0:ℝ)..(s : ℝ), X r (ext γ₀ r)) =
        ∫ r in (0:ℝ)..(s : ℝ), X r (GlobalFlow.flow X r y₀) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le s.2.1] at hr
      have hr01 : r ∈ Icc (0:ℝ) 1 := ⟨hr.1, hr.2.trans s.2.2⟩
      simp only [ext, projIcc_of_mem _ hr01]
      rfl
    rw [hcongr, hint]; abel
  set a : E × C(I, E) := (y₀, γ₀)
  set f := Φ hG.continuous
  set f' := ΦlinEquiv (Afield hG γ₀)
  have hf : ContDiffAt ℝ ∞ f a := (contDiff_Φ hG).contDiffAt
  have hf' : HasFDerivAt f (f' : (E × C(I, E)) →L[ℝ] (E × C(I, E))) a := by
    rw [ΦlinEquiv_coe]; exact hasFDerivAt_Φ hG a
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hg := hf.to_localInverse hf' hn
  have hfa : f a = (y₀, 0) := by
    show (y₀, Ψ hG.continuous (y₀, γ₀)) = (y₀, 0); rw [hΨ0]
  have hright := (hf.hasStrictFDerivAt' hf' hn).eventually_right_inverse
  set g := hf.localInverse hf' hn
  have hι : Filter.Tendsto (fun y : E => ((y, 0) : E × C(I, E))) (𝓝 y₀) (𝓝 (f a)) := by
    rw [hfa]; exact (continuous_id.prodMk continuous_const).tendsto y₀
  have hev : ∀ᶠ y in 𝓝 y₀, f (g (y, 0)) = (y, 0) := hι.eventually hright
  have heq : (fun y => GlobalFlow.flow X t y) =ᶠ[𝓝 y₀]
      fun y => ContinuousMap.evalCLM ℝ t ((g (y, 0)).2) := by
    filter_upwards [hev] with y hy
    have h1 : (g (y, 0)).1 = y := congrArg Prod.fst hy
    have h2 : Ψ hG.continuous (g (y, 0)) = 0 := congrArg Prod.snd hy
    rw [Ψ_eq_zero_iff, h1] at h2
    exact (path_eq_flow hX hL _ y h2 t).symm
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hgι : ContDiffAt ℝ ∞ (fun y : E => g (y, 0)) y₀ := by
    have hg' : ContDiffAt ℝ ∞ g ((y₀, 0) : E × C(I, E)) := by rw [← hfa]; exact hg
    exact hg'.comp y₀ (contDiff_id.prodMk contDiff_const).contDiffAt
  exact (ContinuousMap.evalCLM ℝ t).contDiff.contDiffAt.comp y₀
    (contDiff_snd.contDiffAt.comp y₀ hgι)
end
end SmoothFlow
end
section
open Set Filter Topology
open scoped ContDiff NNReal
namespace SmoothFlow
noncomputable section
local notation "sT" => Real.smoothTransition
lemma bump_eq_zero_of_ge {a b u : ℝ} (hu : b + 1 ≤ u) : bump a b u = 0 := by
  simp only [bump]; rw [Real.smoothTransition.zero_of_nonpos (x := b + 1 - u) (by linarith), mul_zero]
lemma bump_nonneg (a b u : ℝ) : 0 ≤ bump a b u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
lemma bump_le_one (a b u : ℝ) : bump a b u ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)
def clampF (a b : ℝ) (t : ℝ) : ℝ := a + ∫ u in a..t, bump a b u
lemma clampF_hasDerivAt (a b t : ℝ) : HasDerivAt (clampF a b) (bump a b t) t :=
  ((bump_contDiff a b).continuous.integral_hasStrictDerivAt a t).hasDerivAt.const_add a
lemma clampF_contDiff (a b : ℝ) : ContDiff ℝ ∞ (clampF a b) := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t =>
      (clampF_hasDerivAt a b t).continuousAt)
  | succ n _ =>
    have e : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [e, contDiff_succ_iff_deriv]
    refine ⟨fun t => (clampF_hasDerivAt a b t).differentiableAt, fun h => absurd h (by simp), ?_⟩
    have : deriv (clampF a b) = bump a b := funext fun t => (clampF_hasDerivAt a b t).deriv
    rw [this]
    exact (bump_contDiff a b).of_le (by exact_mod_cast le_top)
lemma clampF_eq {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc a b) : clampF a b t = t := by
  simp only [clampF]
  rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (fun u hu => by
    rw [uIcc_of_le ht.1] at hu
    exact bump_eq_one ⟨hu.1, hu.2.trans ht.2⟩)]
  simp
lemma clampF_mem (a b : ℝ) (hab : a ≤ b) (t : ℝ) : clampF a b t ∈ Icc (a - 1) (b + 1) := by
  have hm : Monotone (clampF a b) := monotone_of_deriv_nonneg
    (fun t => (clampF_hasDerivAt a b t).differentiableAt)
    (fun t => by rw [(clampF_hasDerivAt a b t).deriv]; exact bump_nonneg a b t)
  have hlow : ∀ t ≤ a, a - 1 ≤ clampF a b t := by
    intro t ht
    simp only [clampF]
    rw [intervalIntegral.integral_symm]
    have : ∫ u in t..a, bump a b u ≤ 1 := by
      rcases le_or_gt (a - 1) t with h | h
      · calc ∫ u in t..a, bump a b u ≤ ∫ u in t..a, (1:ℝ) :=
              intervalIntegral.integral_mono_on ht
                ((bump_contDiff a b).continuous.intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _) fun u _ => bump_le_one a b u
          _ = a - t := by simp
          _ ≤ 1 := by linarith
      · rw [← intervalIntegral.integral_add_adjacent_intervals (b := a - 1)
          ((bump_contDiff a b).continuous.intervalIntegrable _ _)
          ((bump_contDiff a b).continuous.intervalIntegrable _ _)]
        have h0 : ∫ u in t..(a - 1), bump a b u = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun u hu => by
            rw [uIcc_of_le h.le] at hu
            exact bump_eq_zero_of_le hu.2)]
          simp
        rw [h0, zero_add]
        calc ∫ u in (a - 1)..a, bump a b u ≤ ∫ u in (a - 1)..a, (1:ℝ) :=
              intervalIntegral.integral_mono_on (by linarith)
                ((bump_contDiff a b).continuous.intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _) fun u _ => bump_le_one a b u
          _ = 1 := by simp
    linarith
  have hhigh : ∀ t ≥ b, clampF a b t ≤ b + 1 := by
    intro t ht
    have hb : clampF a b b = b := clampF_eq hab ⟨hab, le_rfl⟩
    have hsplit : clampF a b t = clampF a b b + ∫ u in b..t, bump a b u := by
      simp only [clampF]
      rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals
        ((bump_contDiff a b).continuous.intervalIntegrable _ _)
        ((bump_contDiff a b).continuous.intervalIntegrable _ _)]
    rw [hsplit, hb]
    have : ∫ u in b..t, bump a b u ≤ 1 := by
      rcases le_or_gt t (b + 1) with h | h
      · calc ∫ u in b..t, bump a b u ≤ ∫ u in b..t, (1:ℝ) :=
              intervalIntegral.integral_mono_on ht
                ((bump_contDiff a b).continuous.intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _) fun u _ => bump_le_one a b u
          _ = t - b := by simp
          _ ≤ 1 := by linarith
      · rw [← intervalIntegral.integral_add_adjacent_intervals (b := b + 1)
          ((bump_contDiff a b).continuous.intervalIntegrable _ _)
          ((bump_contDiff a b).continuous.intervalIntegrable _ _)]
        have h0 : ∫ u in (b + 1)..t, bump a b u = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun u hu => by
            rw [uIcc_of_le h.le] at hu
            exact bump_eq_zero_of_ge hu.1)]
          simp
        rw [h0, add_zero]
        calc ∫ u in b..(b + 1), bump a b u ≤ ∫ u in b..(b + 1), (1:ℝ) :=
              intervalIntegral.integral_mono_on (by linarith)
                ((bump_contDiff a b).continuous.intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _) fun u _ => bump_le_one a b u
          _ = 1 := by simp
    linarith
  constructor
  · rcases le_total t a with h | h
    · exact hlow t h
    · exact (hlow a le_rfl).trans (hm h)
  · rcases le_total b t with h | h
    · exact hhigh t h
    · exact (hm h).trans (hhigh b le_rfl)
section Lip
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma lip_compact (F : ℝ × E → V) (hF : ContDiff ℝ 1 F) (a b R : ℝ)
    (hsupp : ∀ t x, R ≤ ‖x‖ → F (t, x) = 0) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzWith L (fun x => F (t, x)) := by
  have hK : IsCompact (Icc a b ×ˢ Metric.closedBall (0 : E) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hcont : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  set C' := max C 0
  refine ⟨⟨C', le_max_right _ _⟩, fun t ht => ?_⟩
  have hdiff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hslice : ∀ x, HasFDerivAt (fun x => F (t, x))
      ((fderiv ℝ F (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := fun x =>
    (hdiff (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  apply lipschitzWith_of_nnnorm_fderiv_le (fun x => (hslice x).differentiableAt)
  intro x
  refine NNReal.coe_le_coe.1 ?_
  show ‖fderiv ℝ (fun x => F (t, x)) x‖ ≤ C'
  by_cases hx : ‖x‖ ≤ R
  · rw [(hslice x).fderiv]
    calc ‖(fderiv ℝ F (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖
        ≤ ‖fderiv ℝ F (t, x)‖ * ‖ContinuousLinearMap.inr ℝ ℝ E‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C' * 1 := by
          apply mul_le_mul _ (ContinuousLinearMap.norm_inr_le_one ℝ ℝ E) (norm_nonneg _)
            (le_max_right _ _)
          exact (hC (t, x) ⟨ht, by simpa using hx⟩).trans (le_max_left _ _)
      _ = C' := mul_one _
  · push Not at hx
    have hev : (fun x => F (t, x)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
      exact hsupp t z hz.le
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    exact le_max_right _ _
end Lip
end
end SmoothFlow
end
section
open Set Filter Topology
open scoped ContDiff NNReal
universe u
namespace SmoothFlow
noncomputable section
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
section Package
variable (X : ℝ → E → E)
def Xc (t : ℝ) (y : E) : E := X (clampF 0 1 t) y
def flowC (t : ℝ) (y : E) : E := GlobalFlow.flow (Xc X) t y
variable {X}
structure CField (X : ℝ → E → E) (R : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (G X)
  supp : ∀ t y, R ≤ ‖y‖ → X t y = 0
variable {R : ℝ}
lemma Xc_smooth (hX : CField X R) : ContDiff ℝ ∞ (G (Xc X)) := by
  have : G (Xc X) = G X ∘ fun p : ℝ × E => (clampF 0 1 p.1, p.2) := rfl
  rw [this]
  exact hX.smooth.comp (((clampF_contDiff 0 1).comp contDiff_fst).prodMk contDiff_snd)
lemma Xc_cont (hX : CField X R) : Continuous fun p : ℝ × E => Xc X p.1 p.2 :=
  (Xc_smooth hX).continuous
lemma Xc_lip (hX : CField X R) : ∃ L : ℝ≥0, ∀ t, LipschitzWith L (Xc X t) := by
  obtain ⟨L, hL⟩ := lip_compact (G X) (hX.smooth.of_le (by exact_mod_cast le_top)) (0 - 1) (1 + 1) R
    (fun t x hx => hX.supp t x hx)
  exact ⟨L, fun t => hL _ (clampF_mem 0 1 zero_le_one t)⟩
lemma flowC_hasDerivAt (hX : CField X R) (y : E) (t : ℝ) :
    HasDerivAt (fun t => flowC X t y) (Xc X t (flowC X t y)) t := by
  obtain ⟨L, hL⟩ := Xc_lip hX
  exact GlobalFlow.flow_hasDerivAt (Xc_cont hX) hL y t
lemma flowC_zero (hX : CField X R) (y : E) : flowC X 0 y = y := by
  obtain ⟨L, hL⟩ := Xc_lip hX
  exact GlobalFlow.flow_zero (Xc_cont hX) hL y
end Package
end
end SmoothFlow
end
section
open Set Filter Topology
open scoped ContDiff NNReal
universe u
namespace SmoothFlow
noncomputable section
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
section Rescale
variable {Y : ℝ → E → E} {L : ℝ≥0}
end Rescale
section Joint
variable {X : ℝ → E → E} {R : ℝ}
def mcut (a b τ : ℝ) : ℝ := bump a b τ * τ
lemma mcut_contDiff (a b : ℝ) : ContDiff ℝ ∞ (mcut a b) :=
  (bump_contDiff a b).mul contDiff_id
lemma mcut_eq {a b τ : ℝ} (h : τ ∈ Icc a b) : mcut a b τ = τ := by
  simp [mcut, bump_eq_one h]
def augF (X : ℝ → E → E) (a b : ℝ) (q : ℝ × (ℝ × E)) : ℝ × E :=
  (0, mcut a b q.2.1 • Xc X (mcut a b q.2.1 * q.1) q.2.2)
def aug (X : ℝ → E → E) (a b : ℝ) (s : ℝ) (p : ℝ × E) : ℝ × E := augF X a b (clampF 0 1 s, p)
lemma augF_smooth (hX : CField X R) (a b : ℝ) : ContDiff ℝ ∞ (augF X a b) := by
  have hm : ContDiff ℝ ∞ fun q : ℝ × (ℝ × E) => mcut a b q.2.1 :=
    (mcut_contDiff a b).comp (contDiff_fst.comp contDiff_snd)
  have hXc := Xc_smooth hX
  refine contDiff_const.prodMk (hm.smul ?_)
  exact hXc.comp ((hm.mul contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd))
lemma aug_smooth (hX : CField X R) (a b : ℝ) : ContDiff ℝ ∞ (G (aug X a b)) := by
  have : G (aug X a b) = augF X a b ∘ fun p : ℝ × (ℝ × E) => (clampF 0 1 p.1, p.2) := rfl
  rw [this]
  exact (augF_smooth hX a b).comp (((clampF_contDiff 0 1).comp contDiff_fst).prodMk contDiff_snd)
lemma aug_lip (hX : CField X R) (a b : ℝ) : ∃ L : ℝ≥0, ∀ s, LipschitzWith L (aug X a b s) := by
  set R' := max R (|a - 1| + |b + 1| + 1)
  have hsupp : ∀ (σ : ℝ) (p : ℝ × E), R' ≤ ‖p‖ → augF X a b (σ, p) = 0 := by
    intro σ p hp
    rw [Prod.norm_def] at hp
    simp only [augF]
    rcases le_max_iff.1 hp with h | h
    · -- `|τ|` is large, so the cutoff vanishes
      have hτ : R' ≤ |p.1| := by simpa [Real.norm_eq_abs] using h
      have hc : bump a b p.1 = 0 := by
        have h2 : |a - 1| + |b + 1| + 1 ≤ |p.1| := (le_max_right _ _).trans hτ
        rcases le_or_gt 0 p.1 with h0 | h0
        · rw [abs_of_nonneg h0] at h2
          exact bump_eq_zero_of_ge (by linarith [le_abs_self (b + 1), abs_nonneg (a - 1)])
        · rw [abs_of_neg h0] at h2
          exact bump_eq_zero_of_le (by linarith [neg_abs_le (a - 1), abs_nonneg (b + 1)])
      simp [mcut, hc]
    · have hy : R ≤ ‖p.2‖ := (le_max_left _ _).trans h
      simp [Xc, hX.supp _ _ hy]
  obtain ⟨L, hL⟩ := lip_compact (augF X a b) ((augF_smooth hX a b).of_le (by exact_mod_cast le_top))
    (0 - 1) (1 + 1) R' hsupp
  exact ⟨L, fun s => hL _ (clampF_mem 0 1 zero_le_one s)⟩
lemma aug_flow (hX : CField X R) {a b τ : ℝ} (hτ : τ ∈ Icc a b) (y : E) :
    GlobalFlow.flow (aug X a b) 1 (τ, y) = (τ, flowC X τ y) := by
  obtain ⟨L, hL⟩ := aug_lip hX a b
  obtain ⟨L₀, hL₀⟩ := Xc_lip hX
  have hZ : Continuous fun p : ℝ × (ℝ × E) => aug X a b p.1 p.2 := (aug_smooth hX a b).continuous
  set P : ℝ → ℝ × E := fun s => (τ, flowC X (τ * s) y)
  have hP : ∀ s, HasDerivAt P ((0 : ℝ), τ • Xc X (τ * s) (flowC X (τ * s) y)) s := fun s => by
    have h := (flowC_hasDerivAt hX y (τ * s)).scomp s ((hasDerivAt_id s).const_mul τ)
    simp only [mul_one] at h
    exact (hasDerivAt_const s τ).prodMk h
  have hfl := GlobalFlow.flow_hasDerivAt hZ hL (τ, y)
  have heq := ODE_solution_unique_of_mem_Icc_right (v := aug X a b) (s := fun _ => Set.univ) (K := L)
    (a := 0) (b := 1) (f := P) (g := fun s => GlobalFlow.flow (aug X a b) s (τ, y))
    (fun t _ => (hL t).lipschitzOnWith)
    (continuous_iff_continuousAt.2 fun s => (hP s).continuousAt).continuousOn
    (fun s hs => by
      have h1 := (hP s).hasDerivWithinAt (s := Ici s)
      have h2 : aug X a b s (P s) = ((0 : ℝ), τ • Xc X (τ * s) (flowC X (τ * s) y)) := by
        simp only [aug, augF, P, mcut_eq hτ, clampF_eq zero_le_one ⟨hs.1, hs.2.le⟩]
      rwa [h2])
    (fun _ _ => trivial)
    (continuous_iff_continuousAt.2 fun s => (hfl s).continuousAt).continuousOn
    (fun s _ => (hfl s).hasDerivWithinAt) (fun _ _ => trivial)
    (by simp [P, GlobalFlow.flow_zero hZ hL, flowC_zero hX])
  have := heq (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  simp only [P, mul_one] at this
  exact this.symm
theorem flowC_joint (hX : CField X R) : ContDiff ℝ ∞ fun p : ℝ × E => flowC X p.1 p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p₀ => ?_
  set a := p₀.1 - 1
  set b := p₀.1 + 1
  obtain ⟨L, hL⟩ := aug_lip hX a b
  have hsm : ContDiff ℝ ∞ (GlobalFlow.flow (aug X a b) 1) := by
    have := flow_contDiff (aug_smooth hX a b) hL 1
    simpa using this
  have hev : (fun p : ℝ × E => flowC X p.1 p.2) =ᶠ[𝓝 p₀]
      fun p => (GlobalFlow.flow (aug X a b) 1 p).2 := by
    have hmem : Icc a b ×ˢ (univ : Set E) ∈ 𝓝 p₀ := by
      refine prod_mem_nhds (Icc_mem_nhds ?_ ?_) univ_mem <;> simp [a, b]
    filter_upwards [hmem] with p hp
    have h := aug_flow hX hp.1 p.2
    rw [show ((p.1, p.2) : ℝ × E) = p from rfl] at h
    rw [h]
  exact (contDiff_snd.comp hsm).contDiffAt.congr_of_eventuallyEq hev
end Joint
end
end SmoothFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
open SmoothFlow
lemma nrm_eq_zero {y : Phase} (h : nrm y = 0) : y = 0 := by
  simp only [nrm, phaseDot] at h
  have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  have h2 : y 2 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  have h3 : y 3 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  ext i; fin_cases i <;> simp [h0, h1, h2, h3]
variable {W : ℝ → Phase → Phase}
variable {X : ℝ → Phase → Phase} {R : ℝ}
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
def p0pt : Phase := ![0, 1, 0, 0]
lemma LuFun_p0 (p : Phase) : LuFun p p0pt = p := by
  ext i; fin_cases i <;> simp [LuFun, p0pt]
lemma LuFun_nrm (p y : Phase) : nrm (LuFun p y) = nrm p * nrm y := by
  simp only [nrm, phaseDot, LuFun]; simp; ring
lemma LuFun_lam (p y v : Phase) :
    phaseRadialContact (LuFun p y) (LuFun p v) = nrm p * phaseRadialContact y v := by
  simp only [phaseRadialContact, phaseSymplecticForm, nrm, phaseDot, LuFun]; simp; ring
lemma LuAdj_LuFun {p : Phase} (hp : nrm p = 1) (y : Phase) : LuAdj p (LuFun p y) = y := by
  have h : p 0 * p 0 + p 1 * p 1 + p 2 * p 2 + p 3 * p 3 = 1 := hp
  ext i; fin_cases i
  · simp [LuAdj, LuFun]; linear_combination (y 0) * h
  · simp [LuAdj, LuFun]; linear_combination (y 1) * h
  · simp [LuAdj, LuFun]; linear_combination (y 2) * h
  · simp [LuAdj, LuFun]; linear_combination (y 3) * h
lemma LuFun_LuAdj {p : Phase} (hp : nrm p = 1) (y : Phase) : LuFun p (LuAdj p y) = y := by
  have h : p 0 * p 0 + p 1 * p 1 + p 2 * p 2 + p 3 * p 3 = 1 := hp
  ext i; fin_cases i
  · simp [LuAdj, LuFun]; linear_combination (y 0) * h
  · simp [LuAdj, LuFun]; linear_combination (y 1) * h
  · simp [LuAdj, LuFun]; linear_combination (y 2) * h
  · simp [LuAdj, LuFun]; linear_combination (y 3) * h
lemma Lu_apply (p y : Phase) : Lu p y = LuFun p y := rfl
lemma LuA_apply (p y : Phase) : LuA p y = LuAdj p y := rfl
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
def adjv (M : Plane →L[ℝ] Plane) (w : Plane) : Plane :=
  ![mat M 1 1 * w 0 - mat M 0 1 * w 1, -mat M 1 0 * w 0 + mat M 0 0 * w 1]
lemma plane_expand (w : Plane) : w = w 0 • e0 + w 1 • e1 := by
  ext i; fin_cases i <;> simp [planeCoordinateVector]
lemma map_plane {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (M : Plane →L[ℝ] E) (w : Plane) : M w = w 0 • M e0 + w 1 • M e1 := by
  conv_lhs => rw [plane_expand w]
  simp [map_add, map_smul]
lemma adjv_map (M : Plane →L[ℝ] Plane) (w : Plane) : adjv M (M w) = detP M • w := by
  rw [map_plane M w]
  ext i; fin_cases i <;> simp [adjv, detP, mat] <;> ring
variable {f : Plane → Phase} {ψ : Plane → Plane}
theorem diskChar_comp {v : Plane} (hf : DifferentiableAt ℝ f (ψ v))
    (hψ : DifferentiableAt ℝ ψ v) :
    diskCharacteristic (f ∘ ψ) v = adjv (fderiv ℝ ψ v) (diskCharacteristic f (ψ v)) := by
  have hc : fderiv ℝ (f ∘ ψ) v = (fderiv ℝ f (ψ v)).comp (fderiv ℝ ψ v) := fderiv_comp v hf hψ
  set M := fderiv ℝ ψ v
  set F := fderiv ℝ f (ψ v)
  set z := f (ψ v)
  have hl : ∀ w : Plane, phaseRadialContact z (F w) =
      w 0 * phaseRadialContact z (F e0) + w 1 * phaseRadialContact z (F e1) := by
    intro w
    rw [map_plane F w, ← lamL_apply, map_add, map_smul, map_smul]
    simp [lamL_apply]
  have hz : (f ∘ ψ) v = z := rfl
  ext i; fin_cases i
  · show phaseRadialContact ((f ∘ ψ) v) (fderiv ℝ (f ∘ ψ) v e1) = _
    rw [hc, ContinuousLinearMap.comp_apply, hz, hl]
    simp [adjv, mat, diskCharacteristic]
    ring
  · show -phaseRadialContact ((f ∘ ψ) v) (fderiv ℝ (f ∘ ψ) v e0) = _
    rw [hc, ContinuousLinearMap.comp_apply, hz, hl]
    simp [adjv, mat, diskCharacteristic]
    ring
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
lemma diskChar_Lu {p : Phase} (hp : nrm p = 1) {f : Plane → Phase} {u : Plane}
    (hf : DifferentiableAt ℝ f u) :
    diskCharacteristic (fun v => Lu p (f v)) u = diskCharacteristic f u := by
  have hd : fderiv ℝ (fun v => Lu p (f v)) u = (Lu p).comp (fderiv ℝ f u) :=
    ((Lu p).hasFDerivAt.comp u hf.hasFDerivAt).fderiv
  ext i; fin_cases i <;>
    simp only [diskCharacteristic, hd, ContinuousLinearMap.comp_apply] <;>
    simp only [Lu_apply, LuFun_lam, hp, one_mul]
variable {f : Plane → Phase} {ψ : Plane → Plane}
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
lemma LuAdj_lam (p y v : Phase) :
    phaseRadialContact (LuAdj p y) (LuAdj p v) = nrm p * phaseRadialContact y v := by
  simp only [phaseRadialContact, phaseSymplecticForm, nrm, phaseDot, LuAdj]; simp; ring
lemma LuAdj_dot (p y v : Phase) : phaseDot (LuAdj p y) (LuAdj p v) = nrm p * phaseDot y v := by
  simp only [phaseDot, nrm, LuAdj]; simp; ring
lemma LuAdj_p {p : Phase} (hp : nrm p = 1) : LuAdj p p = p0pt := by
  have := LuAdj_LuFun hp p0pt
  rwa [LuFun_p0] at this
lemma πL_apply (y : Phase) : πL y = ![y 0, y 2] := rfl
variable {D : Plane → Phase} {r : ℝ}
lemma ECentre.p_nrm (h : ECentre D r) : nrm (D 0) = 1 :=
  (mem_sphere_iff _).1 (h.sphere 0 (Metric.mem_ball_self h.rpos))
lemma ECentre.tangent (h : ECentre D r) (w : Plane) :
    phaseRadialContact (D 0) (fderiv ℝ D 0 w) = 0 ∧ phaseDot (D 0) (fderiv ℝ D 0 w) = 0 := by
  have hz := h.zero
  have h0 : phaseRadialContact (D 0) (fderiv ℝ D 0 e1) = 0 := by
    have := congrFun hz 0; simpa [diskCharacteristic] using this
  have h1 : phaseRadialContact (D 0) (fderiv ℝ D 0 e0) = 0 := by
    have := congrFun hz 1; simpa [diskCharacteristic] using this
  constructor
  · rw [map_plane (fderiv ℝ D 0) w, ← lamL_apply, map_add, map_smul, map_smul]
    simp [lamL_apply, h0, h1]
  · -- `nrm ∘ D = 1` near `0`
    have hd : DifferentiableAt ℝ D 0 :=
      (h.smooth 0 (Metric.mem_ball_self h.rpos)).differentiableAt (by simp)
    have hl : HasDerivAt (fun s : ℝ => s • w) w 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const w
    have h1' := nrm_hasDerivAt_comp (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp))
    have hconst : (fun s : ℝ => nrm ((D ∘ fun s => s • w) s)) =ᶠ[𝓝 0] fun _ => 1 := by
      have : ∀ᶠ s in 𝓝 (0:ℝ), s • w ∈ Metric.ball (0 : Plane) r := by
        have hc : Continuous fun s : ℝ => s • w := continuous_id.smul continuous_const
        exact hc.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds 0 h.rpos)
      filter_upwards [this] with s hs
      exact (mem_sphere_iff _).1 (h.sphere _ hs)
    have := (h1'.congr_of_eventuallyEq hconst.symm).unique (hasDerivAt_const (0:ℝ) (1:ℝ))
    simp only [Function.comp_apply, zero_smul] at this
    linarith
lemma Dt_zero (h : ECentre D r) : Dt D 0 = p0pt := LuAdj_p h.p_nrm
lemma Dt_d (h : ECentre D r) :
    fderiv ℝ (Dt D) 0 = (LuA (D 0)).comp (fderiv ℝ D 0) := by
  have hd : DifferentiableAt ℝ D 0 :=
    (h.smooth 0 (Metric.mem_ball_self h.rpos)).differentiableAt (by simp)
  exact ((LuA (D 0)).hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv
lemma πDt_injective (h : ECentre D r) : Function.Injective (πL.comp (fderiv ℝ (Dt D) 0)) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [Dt_d h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hw
  set v := LuA (D 0) (fderiv ℝ D 0 w)
  have hv0 : v 0 = 0 := by have := congrFun hw 0; simpa [πL_apply] using this
  have hv2 : v 2 = 0 := by have := congrFun hw 1; simpa [πL_apply] using this
  obtain ⟨hl, hd⟩ := h.tangent w
  have hp := h.p_nrm
  have hv3 : v 3 = 0 := by
    have := LuAdj_lam (D 0) (D 0) (fderiv ℝ D 0 w)
    rw [hl, mul_zero, LuAdj_p hp] at this
    simp [phaseRadialContact, phaseSymplecticForm, p0pt] at this
    simpa [v, LuA_apply] using this
  have hv1 : v 1 = 0 := by
    have := LuAdj_dot (D 0) (D 0) (fderiv ℝ D 0 w)
    rw [hd, mul_zero, LuAdj_p hp] at this
    simpa [phaseDot, p0pt, v, LuA_apply] using this
  have hv : v = 0 := by ext i; fin_cases i <;> simp [hv0, hv1, hv2, hv3]
  have hw' : fderiv ℝ D 0 w = 0 := by
    have := LuFun_LuAdj hp (fderiv ℝ D 0 w)
    rw [show LuAdj (D 0) (fderiv ℝ D 0 w) = v from rfl, hv] at this
    rw [← this]; ext i; fin_cases i <;> simp [LuFun]
  exact h.imm (by rw [hw', map_zero])
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "sT" => Real.smoothTransition
variable {D : Plane → Phase} {r : ℝ}
lemma Dt_contDiffAt (h : ECentre D r) {u : Plane} (hu : u ∈ Metric.ball (0 : Plane) r) :
    ContDiffAt ℝ ∞ (Dt D) u :=
  (LuA (D 0)).contDiff.contDiffAt.comp u (h.smooth u hu)
lemma Fp_contDiffAt (h : ECentre D r) {u : Plane} (hu : u ∈ Metric.ball (0 : Plane) r) :
    ContDiffAt ℝ ∞ (Fp D) u :=
  πL.contDiff.contDiffAt.comp u (Dt_contDiffAt h hu)
def cutP (s : ℝ) (u : Plane) : ℝ := 1 - sT (4 * planeNormSq u / s - 1)
lemma cutP_contDiff (s : ℝ) : ContDiff ℝ ∞ (cutP s) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul planeNormSq_contDiff).div_const s).sub contDiff_const))
lemma cutP_one {s : ℝ} (hs : 0 < s) {u : Plane} (hu : planeNormSq u ≤ s / 4) : cutP s u = 1 := by
  simp only [cutP]
  rw [Real.smoothTransition.zero_of_nonpos]; · ring
  rw [sub_nonpos, div_le_one hs]; linarith
lemma norm_sq_le_planeNormSq (u : Plane) : ‖u‖ ^ 2 ≤ planeNormSq u := by
  have h : ‖u‖ ≤ Real.sqrt (planeNormSq u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    fin_cases i <;> simp [planeNormSq] <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  calc ‖u‖ ^ 2 ≤ Real.sqrt (planeNormSq u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = planeNormSq u := Real.sq_sqrt (planeNormSq_nonneg u)
lemma cutP_supp {s : ℝ} (hs : 0 < s) {u : Plane} (hu : cutP s u ≠ 0) : planeNormSq u < s / 2 := by
  by_contra hc
  push Not at hc
  apply hu
  simp only [cutP]
  rw [Real.smoothTransition.one_of_one_le]; · ring
  rw [le_sub_iff_add_le, le_div_iff₀ hs]; linarith
def Fc (D : Plane → Phase) (r : ℝ) (u : Plane) : Plane := cutP (r ^ 2) u • Fp D u
lemma Fc_contDiff (h : ECentre D r) : ContDiff ℝ ∞ (Fc D r) := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  have hs : 0 < r ^ 2 := by have := h.rpos; positivity
  by_cases hu : u ∈ Metric.ball (0 : Plane) r
  · exact (cutP_contDiff _).contDiffAt.smul (Fp_contDiffAt h hu)
  · have hc : planeNormSq u ≥ r ^ 2 := by
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at hu
      have := norm_sq_le_planeNormSq u
      nlinarith [h.rpos]
    have hopen : IsOpen {v : Plane | r ^ 2 / 2 < planeNormSq v} :=
      isOpen_lt continuous_const planeNormSq_contDiff.continuous
    have hev : Fc D r =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds (show r ^ 2 / 2 < planeNormSq u by linarith)] with v hv
      have : cutP (r ^ 2) v = 0 := by
        by_contra hne; have := cutP_supp hs hne; linarith [show r ^ 2 / 2 < planeNormSq v from hv]
      simp [Fc, this]
    exact contDiffAt_const.congr_of_eventuallyEq hev
lemma Fc_eq_near (h : ECentre D r) : Fc D r =ᶠ[𝓝 0] Fp D := by
  have hs : 0 < r ^ 2 := by have := h.rpos; positivity
  have hopen : IsOpen {v : Plane | planeNormSq v < r ^ 2 / 4} :=
    isOpen_lt planeNormSq_contDiff.continuous continuous_const
  filter_upwards [hopen.mem_nhds (show planeNormSq (0 : Plane) < r ^ 2 / 4 by
    simp [planeNormSq]; positivity)] with v hv
  simp [Fc, cutP_one hs (le_of_lt hv)]
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
variable {D : Plane → Phase} {r : ℝ}
lemma Fp_fderiv (h : ECentre D r) : fderiv ℝ (Fp D) 0 = πL.comp (fderiv ℝ (Dt D) 0) := by
  have hd : DifferentiableAt ℝ (Dt D) 0 :=
    (Dt_contDiffAt h (Metric.mem_ball_self h.rpos)).differentiableAt (by simp)
  exact (πL.hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv
theorem GChart.exists' (h : ECentre D r) : Nonempty (GChart D r) := by
  have hFc := Fc_contDiff h
  have hs : 0 < r ^ 2 := by have := h.rpos; positivity
  obtain ⟨U₀, hU₀, hCU₀, -, hU₀img, σ, hσ, hσs⟩ :=
    Embed.embedding_near_compact hFc isCompact_singleton (injOn_singleton _ _)
      (fun c hc => by
        rw [mem_singleton_iff] at hc; subst hc
        rw [(Fc_eq_near h).fderiv_eq, Fp_fderiv h]
        exact ⟨(LinearEquiv.ofInjectiveEndo _ (πDt_injective h)).toContinuousLinearEquiv,
          by ext v; rfl⟩)
  have hU₀i : InjOn (Fc D r) U₀ := by
    obtain ⟨-, -, -, hi, -⟩ := Embed.embedding_near_compact hFc isCompact_singleton
      (injOn_singleton _ _) (fun c hc => by
        rw [mem_singleton_iff] at hc; subst hc
        rw [(Fc_eq_near h).fderiv_eq, Fp_fderiv h]
        exact ⟨(LinearEquiv.ofInjectiveEndo _ (πDt_injective h)).toContinuousLinearEquiv,
          by ext v; rfl⟩)
    intro a ha b hb hab
    rw [← hσ a ha, ← hσ b hb, hab]
  set Sm := {v : Plane | planeNormSq v < r ^ 2 / 4}
  have hSm : IsOpen Sm := isOpen_lt planeNormSq_contDiff.continuous continuous_const
  set U := (U₀ ∩ Sm) ∩ Metric.ball 0 1
  have hUo : IsOpen U := (hU₀.inter hSm).inter Metric.isOpen_ball
  have hUsub : U ⊆ U₀ := fun q hq => hq.1.1
  have hFcFp : ∀ u ∈ U, Fc D r u = Fp D u := fun u hu => by
    simp [Fc, cutP_one hs (le_of_lt hu.1.2)]
  have h0U : (0 : Plane) ∈ U :=
    ⟨⟨hCU₀ rfl, by show planeNormSq (0 : Plane) < r ^ 2 / 4; simp [planeNormSq]; positivity⟩,
      Metric.mem_ball_self one_pos⟩
  have hsubr : U ⊆ Metric.ball 0 r := fun u hu => by
    have h1 := norm_sq_le_planeNormSq u
    have h2 : planeNormSq u < r ^ 2 / 4 := hu.1.2
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg u, h.rpos]
  refine ⟨⟨U, σ, hUo, h0U, fun u hu => hu.2, hsubr, ?_, ?_, ?_, ?_⟩⟩
  · intro a ha b hb hab
    rw [← hFcFp a ha, ← hFcFp b hb] at hab
    exact hU₀i (hUsub ha) (hUsub hb) hab
  · have : Fp D '' U = Fc D r '' U := image_congr fun q hq => (hFcFp q hq).symm
    rw [this, isOpen_iff_mem_nhds]
    rintro _ ⟨q, hq, rfl⟩
    have h1 : Fc D r '' U₀ ∈ 𝓝 (Fc D r q) := hU₀img.mem_nhds ⟨q, hUsub hq, rfl⟩
    have hgc : ContinuousAt σ (Fc D r q) := (hσs _ ⟨q, hUsub hq, rfl⟩).continuousAt
    have h2 : σ ⁻¹' U ∈ 𝓝 (Fc D r q) :=
      hgc.preimage_mem_nhds (by rw [hσ q (hUsub hq)]; exact hUo.mem_nhds hq)
    filter_upwards [h1, h2] with y hy1 hy2
    obtain ⟨x, hx, rfl⟩ := hy1
    rw [mem_preimage, hσ x hx] at hy2
    exact ⟨x, hy2, rfl⟩
  · intro u hu; rw [← hFcFp u hu]; exact hσ u (hUsub hu)
  · rintro _ ⟨q, hq, rfl⟩; rw [← hFcFp q hq]; exact hσs _ ⟨q, hUsub hq, rfl⟩
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
variable {D : Plane → Phase} {r : ℝ} (h : ECentre D r) (C : GChart D r)
def GChart.V (C : GChart D r) : Set Plane := Fp D '' C.U
def grf (C : GChart D r) (a : Plane) : Phase := Dt D (C.σ a)
def Gf (C : GChart D r) (a : Plane) : ℝ := grf C a 3
def Y1f (C : GChart D r) (a : Plane) : ℝ := grf C a 1
include h in
lemma Fp_zero : Fp D 0 = 0 := by
  ext i; fin_cases i <;> simp [Fp, Dt_zero h, πL_apply, p0pt]
include h in
lemma GChart.V_zero : (0 : Plane) ∈ C.V := ⟨0, C.zero, Fp_zero h⟩
include h in
lemma GChart.σ_zero : C.σ 0 = 0 := by
  have := C.left 0 C.zero; rwa [Fp_zero h] at this
lemma GChart.σ_mem {a : Plane} (ha : a ∈ C.V) : C.σ a ∈ C.U := by
  obtain ⟨u, hu, rfl⟩ := ha; rw [C.left u hu]; exact hu
lemma GChart.F_σ {a : Plane} (ha : a ∈ C.V) : Fp D (C.σ a) = a := by
  obtain ⟨u, hu, rfl⟩ := ha; rw [C.left u hu]
lemma fderiv_comp_apply_pi {f : Plane → Phase} {a : Plane} (hf : DifferentiableAt ℝ f a)
    (i : Fin 4) (w : Plane) : fderiv ℝ f a w i = fderiv ℝ (fun a => f a i) a w := by
  have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp a
    hf.hasFDerivAt).fderiv
  rw [show (fun a => f a i) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) ∘ f
    from rfl, this]
  rfl
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Planar
open scoped ContDiff NNReal
namespace DiskDyn
noncomputable section
lemma ip_add_left (a b c : ℂ) : ip (a + b) c = ip a c + ip b c := by simp only [ip]; simp; ring
lemma ip_le (a b : ℂ) : |ip a b| ≤ ‖a‖ * ‖b‖ := by
  have : ip a b = (a * (starRingEnd ℂ) b).re := by simp [ip, Complex.mul_re]
  rw [this]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
lemma ip_real_smul (κ : ℝ) (y : ℂ) : ip ((κ : ℂ) * y) y = κ * ‖y‖ ^ 2 := by
  rw [← ip_self]; simp [ip]; ring
variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)
lemma Yc_zero : Yc D.disk 0 = 0 := by
  have h0 : (0 : Plane) ∈ openUnitDisk := by simp [openUnitDisk, planeNormSq]
  have := (D.characteristic_zero 0 h0).2 rfl
  simp [Yc, this]
lemma ip_Yc (w : ℂ) : ip (Yc D.disk w) w =
    phaseRadialContact (D.disk (eC w)) (fderiv ℝ D.disk (eC w) (circleTangent (eC w))) := by
  rw [circleTangent_eq, map_add, map_smul, map_smul, ← SphereFlow.lamL_apply, map_add, map_smul,
    map_smul, SphereFlow.lamL_apply, SphereFlow.lamL_apply]
  simp only [ip, Yc, eC_symm_re, eC_symm_im, diskCharacteristic, eC_apply0, eC_apply1, smul_eq_mul]
  simp; ring
lemma ip_Yc_pos {w : ℂ} (hw : ‖w‖ = 1) : 0 < ip (Yc D.disk w) w := by
  rw [ip_Yc]; exact D.positive_boundary _ (mem_unitCircle_eC.2 hw)
lemma Yc_hasFDerivAt : ∃ κ : ℝ, 0 < κ ∧
    HasFDerivAt (Yc D.disk) (κ • ContinuousLinearMap.id ℝ ℂ) 0 := by
  obtain ⟨κ, hκ, hD⟩ := D.elliptic
  have h0 : (0 : Plane) ∈ closedUnitDisk := by simp [closedUnitDisk, planeNormSq]
  have hdiff : DifferentiableAt ℝ (diskCharacteristic D.disk) 0 :=
    (SphereFlow.diskChar_contDiffAt (D.smooth 0 h0)).differentiableAt (by simp)
  have hY : fderiv ℝ (diskCharacteristic D.disk) 0 = κ • ContinuousLinearMap.id ℝ Plane := by
    ext1 v; rw [hD v]; rfl
  have h1 := hdiff.hasFDerivAt
  rw [hY] at h1
  have h2 : HasFDerivAt (diskCharacteristic D.disk) (κ • ContinuousLinearMap.id ℝ Plane) (eC 0) := by
    rw [map_zero]; exact h1
  have h3 := eC.symm.hasFDerivAt.comp (0 : ℂ) (h2.comp (0 : ℂ) eC.hasFDerivAt)
  have e : (eC.symm : Plane →L[ℝ] ℂ).comp ((κ • ContinuousLinearMap.id ℝ Plane).comp
      (eC : ℂ →L[ℝ] Plane)) = κ • ContinuousLinearMap.id ℝ ℂ := by
    ext1 v; simp
  exact ⟨κ, hκ, h3.congr_fderiv e⟩
lemma Yc_src : ∃ r₀ c : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ 0 < c ∧
    ∀ y : ℂ, ‖y‖ ≤ r₀ → c * ‖y‖ ^ 2 ≤ ip (Yc D.disk y) y := by
  obtain ⟨κ, hκ, hF⟩ := Yc_hasFDerivAt D
  have ho := hF.isLittleO
  have hev := ho.def (half_pos hκ)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (ε / 2) (1 / 2), κ / 2, lt_min (half_pos hε) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), half_pos hκ, fun y hy => ?_⟩
  have hyε : dist y 0 < ε := by
    rw [dist_zero_right]; linarith [min_le_left (ε / 2) (1 / 2)]
  have hb := hball hyε
  simp only [Yc_zero, sub_zero, smul_apply, ContinuousLinearMap.id_apply] at hb
  have e : Yc D.disk y = ((κ : ℂ) * y) + (Yc D.disk y - κ • y) := by
    rw [Complex.real_smul]; ring
  rw [e, ip_add_left, ip_real_smul]
  have := (abs_le.1 (ip_le (Yc D.disk y - κ • y) y)).1
  have h2 : ‖Yc D.disk y - κ • y‖ * ‖y‖ ≤ κ / 2 * ‖y‖ * ‖y‖ :=
    mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  nlinarith
end
end DiskDyn
end
section
open BirkhoffGlobalSection Set Filter Topology Planar
open scoped ContDiff NNReal
namespace Planar.LField
variable (V : LField)
lemma Fl_fixed {p : ℂ} (h : V.X p = 0) (t : ℝ) : V.Fl t p = p := by
  have hf : ∀ t, HasDerivAt (fun _ : ℝ => p) ((fun _ => V.X) t ((fun _ : ℝ => p) t)) t :=
    fun t => by simpa [h] using hasDerivAt_const t p
  exact (GlobalFlow.eq_flow V.cont V.lipt hf t).symm
lemma Fl_ne_of_fixed {p y : ℂ} (h : V.X p = 0) (hy : y ≠ p) (t : ℝ) : V.Fl t y ≠ p := by
  intro e
  apply hy
  have := V.Fl_add t (-t) y
  rw [add_neg_cancel, V.Fl_zero, e, V.Fl_fixed h] at this
  exact this
end Planar.LField
namespace DiskDyn
noncomputable section
variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)
end
end DiskDyn
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
def graphS (Y G : Plane → ℝ) (a : Plane) : Phase := ![a 0, Y a, a 1, G a]
lemma graphS_fderiv {Y G : Plane → ℝ} {a : Plane} (hY : DifferentiableAt ℝ Y a)
    (hG : DifferentiableAt ℝ G a) (w : Plane) :
    fderiv ℝ (graphS Y G) a w = ![w 0, fderiv ℝ Y a w, w 1, fderiv ℝ G a w] := by
  have hp0 : HasFDerivAt (fun a : Plane => a 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) a :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun a : Plane => a 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) a :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  have hd : DifferentiableAt ℝ (graphS Y G) a := by
    refine differentiableAt_pi.2 fun i => ?_
    fin_cases i
    · exact hp0.differentiableAt
    · exact hY
    · exact hp1.differentiableAt
    · exact hG
  ext i; fin_cases i
  · show fderiv ℝ (graphS Y G) a w 0 = w 0
    rw [fderiv_comp_apply_pi hd]
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L w) hp0.fderiv
  · show fderiv ℝ (graphS Y G) a w 1 = fderiv ℝ Y a w
    rw [fderiv_comp_apply_pi hd]; rfl
  · show fderiv ℝ (graphS Y G) a w 2 = w 1
    rw [fderiv_comp_apply_pi hd]
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L w) hp1.fderiv
  · show fderiv ℝ (graphS Y G) a w 3 = fderiv ℝ G a w
    rw [fderiv_comp_apply_pi hd]; rfl
lemma diskChar_graph {Y G : Plane → ℝ} {a : Plane} (hY : DifferentiableAt ℝ Y a)
    (hG : DifferentiableAt ℝ G a) :
    diskCharacteristic (graphS Y G) a =
      ![-(a 0 + Y a * fderiv ℝ G a e1 - G a * fderiv ℝ Y a e1) / 2,
        (-a 1 + Y a * fderiv ℝ G a e0 - G a * fderiv ℝ Y a e0) / 2] := by
  ext i; fin_cases i
  · show phaseRadialContact (graphS Y G a) (fderiv ℝ (graphS Y G) a e1) = _
    rw [graphS_fderiv hY hG]
    simp [graphS, phaseRadialContact, phaseSymplecticForm, planeCoordinateVector]
  · show -phaseRadialContact (graphS Y G a) (fderiv ℝ (graphS Y G) a e0) = _
    rw [graphS_fderiv hY hG]
    simp [graphS, phaseRadialContact, phaseSymplecticForm, planeCoordinateVector]; ring
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
local notation "sT" => Real.smoothTransition
def stepε (ε : ℝ) (a : Plane) : ℝ := sT (planeNormSq a / ε ^ 2 - 1)
def Gε (ε : ℝ) (G : Plane → ℝ) (a : Plane) : ℝ := stepε ε a * G a
def Yε (ε : ℝ) (G : Plane → ℝ) (a : Plane) : ℝ := Real.sqrt (1 - planeNormSq a - Gε ε G a ^ 2)
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "sT" => Real.smoothTransition
lemma planeNormSq_le (a : Plane) : planeNormSq a ≤ 2 * ‖a‖ ^ 2 := by
  have h0 : |a 0| ≤ ‖a‖ := by simpa using norm_le_pi_norm a 0
  have h1 : |a 1| ≤ ‖a‖ := by simpa using norm_le_pi_norm a 1
  have := abs_nonneg (a 0); have := abs_nonneg (a 1)
  simp only [planeNormSq]
  nlinarith [sq_abs (a 0), sq_abs (a 1)]
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
lemma ball_half_sub {u : Plane} (hu : u ∈ ball (0 : Plane) (1/2)) : planeNormSq u < 1 / 2 := by
  have h := planeNormSq_le u
  rw [mem_ball, dist_zero_right] at hu
  nlinarith [norm_nonneg u]
lemma PositiveEllipticRationalDisk.ecentre {K : Set Phase} (DK : PositiveEllipticRationalDisk K) :
    ECentre DK.disk (1/2) where
  rpos := by norm_num
  smooth u hu := DK.smooth u (show planeNormSq u ≤ 1 by linarith [ball_half_sub hu])
  sphere u hu := DK.sphere u (show planeNormSq u ≤ 1 by linarith [ball_half_sub hu])
  imm := DK.immersion 0 (show planeNormSq (0 : Plane) ≤ 1 by simp [planeNormSq])
  zero := (DK.characteristic_zero 0 (show planeNormSq (0 : Plane) < 1 by simp [planeNormSq])).2 rfl
variable {D : Plane → Phase} {r : ℝ} (h : ECentre D r) (C : GChart D r)
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
lemma closedUnitDisk_isCompact : IsCompact closedUnitDisk := by
  have hc : IsClosed closedUnitDisk :=
    isClosed_le planeNormSq_contDiff.continuous continuous_const
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun u hu => ?_⟩
  have h1 : planeNormSq u ≤ 1 := hu
  have h2 := norm_sq_le_planeNormSq u
  rw [mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg u]
variable {K : Set Phase} (DK : PositiveEllipticRationalDisk K)
lemma disk_continuousOn : ContinuousOn DK.disk closedUnitDisk := fun u hu =>
  (DK.smooth u hu).continuousAt.continuousWithinAt
lemma zero_mem_closedUnitDisk : (0 : Plane) ∈ closedUnitDisk := by
  show planeNormSq (0 : Plane) ≤ 1; simp [planeNormSq]
lemma zero_not_circle : (0 : Plane) ∉ unitCircle := by
  show ¬ planeNormSq (0 : Plane) = 1; simp [planeNormSq]
lemma nrm_continuous : Continuous nrm := nrm_contDiff.continuous
lemma sep_center {U : Set Phase} {Ud : Set Plane} (hUd : IsOpen Ud) (h0 : (0 : Plane) ∈ Ud) :
    ∃ m : ℝ, 0 < m ∧ ∀ v ∈ closedUnitDisk, v ∉ Ud → m ≤ nrm (DK.disk v - DK.disk 0) := by
  have hs : IsCompact (closedUnitDisk ∩ Udᶜ) := closedUnitDisk_isCompact.inter_right hUd.isClosed_compl
  have hf : ContinuousOn (fun v => nrm (DK.disk v - DK.disk 0)) (closedUnitDisk ∩ Udᶜ) :=
    nrm_continuous.comp_continuousOn
      (((disk_continuousOn DK).sub continuousOn_const).mono inter_subset_left)
  obtain ⟨m, hm, hmb⟩ := hs.exists_forall_le' hf (a := 0) (fun v hv => by
    rcases (nrm_nonneg (DK.disk v - DK.disk 0)).lt_or_eq with h | h
    · exact h
    · exfalso
      have := nrm_eq_zero h.symm
      have hv0 : v = 0 := DK.injective hv.1 zero_mem_closedUnitDisk (sub_eq_zero.1 this)
      exact hv.2 (hv0 ▸ h0))
  exact ⟨m, hm, fun v hv hvU => hmb v ⟨hv, hvU⟩⟩
lemma sep_antipode : ∃ m : ℝ, 0 < m ∧ ∀ v ∈ closedUnitDisk, m ≤ nrm (DK.disk v + DK.disk 0) := by
  have hf : ContinuousOn (fun v => nrm (DK.disk v + DK.disk 0)) closedUnitDisk :=
    nrm_continuous.comp_continuousOn ((disk_continuousOn DK).add continuousOn_const)
  obtain ⟨m, hm, hmb⟩ := closedUnitDisk_isCompact.exists_forall_le' hf (a := 0) (fun v hv => by
    rcases (nrm_nonneg (DK.disk v + DK.disk 0)).lt_or_eq with h | h
    · exact h
    · exfalso
      have := nrm_eq_zero h.symm
      have heq : DK.disk v = -DK.disk 0 := eq_neg_of_add_eq_zero_left this
      exact zero_not_circle ((DK.antipodal_fibers v hv 0 zero_mem_closedUnitDisk).1 heq).2.1)
  exact ⟨m, hm, hmb⟩
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
variable {K : Set Phase} (DK : PositiveEllipticRationalDisk K)
structure ModData where
  C : GChart DK.disk (1/2)
  ρs : ℝ
  ε : ℝ
  ρpos : 0 < ρs
  εpos : 0 < ε
  ballV : closedBall (0 : Plane) ρs ⊆ C.V
  Ypos : ∀ a ∈ closedBall (0 : Plane) ρs, 0 < Y1f C a
  εsmall : 2 * ε ^ 2 < ρs ^ 2
  trans : ∀ e : ℝ, ∀ a : Plane, 0 < ‖a‖ → ‖a‖ ≤ ρs →
    0 < 1 - planeNormSq a - Gε e (Gf C) a ^ 2 ∧
    a 0 * diskCharacteristic (graphS (Yε e (Gf C)) (Gε e (Gf C))) a 0 +
      a 1 * diskCharacteristic (graphS (Yε e (Gf C)) (Gε e (Gf C))) a 1 < 0
  near : ∀ a : Plane, planeNormSq a ≤ 2 * ε ^ 2 →
    2 * planeNormSq a + 2 * Gf C a ^ 2 <
      min (min (Classical.choose (sep_center DK (U := ∅) C.isOpen C.zero))
        (Classical.choose (sep_antipode DK))) (1 / 16)
  κ : ℝ
  κpos : 0 < κ
  hκ : fderiv ℝ (diskCharacteristic DK.disk) 0 = κ • ContinuousLinearMap.id ℝ Plane
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
variable {K : Set Phase} {DK : PositiveEllipticRationalDisk K} (md : ModData DK)
namespace ModData
lemma nrm_Lu_sub (p x y : Phase) (hp : nrm p = 1) : nrm (Lu p x - Lu p y) = nrm (x - y) := by
  rw [← map_sub, Lu_apply, LuFun_nrm, hp, one_mul]
end ModData
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
lemma map_adjv (M : Plane →L[ℝ] Plane) (x : Plane) : M (adjv M x) = detP M • x := by
  rw [map_plane M (adjv M x)]
  ext i; fin_cases i <;> simp [adjv, detP, mat] <;> ring
lemma adjv_injective {M : Plane →L[ℝ] Plane} (h : detP M ≠ 0) {x : Plane} (hx : adjv M x = 0) :
    x = 0 := by
  have := map_adjv M x
  rw [hx, map_zero] at this
  have h2 : detP M • x = 0 := this.symm
  exact (smul_eq_zero.1 h2).resolve_left h
lemma diskChar_congr {f g : Plane → Phase} {u : Plane} (h : f =ᶠ[𝓝 u] g) :
    diskCharacteristic f u = diskCharacteristic g u := by
  simp [diskCharacteristic, h.eq_of_nhds, h.fderiv_eq]
variable {K : Set Phase} {DK : PositiveEllipticRationalDisk K} (md : ModData DK)
namespace ModData
end ModData
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
lemma model_eq_graph : model = graphS (fun a => Real.sqrt (1 - planeNormSq a)) (fun _ => 0) := rfl
lemma model_differentiableAt {a : Plane} (ha : planeNormSq a < 1) :
    DifferentiableAt ℝ (fun a => Real.sqrt (1 - planeNormSq a)) a :=
  ((differentiableAt_const _).sub ((planeNormSq_contDiff.differentiable (by simp)) a)).sqrt
    (by show (1 : ℝ) - planeNormSq a ≠ 0; linarith)
lemma diskChar_model {a : Plane} (ha : planeNormSq a < 1) :
    diskCharacteristic model a = (-(1/2 : ℝ)) • a := by
  rw [model_eq_graph, diskChar_graph (model_differentiableAt ha) (differentiableAt_const _)]
  ext i; fin_cases i <;> simp <;> ring
lemma model_contDiffAt {a : Plane} (ha : planeNormSq a < 1) : ContDiffAt ℝ ∞ model a := by
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffAt
  · exact (contDiffAt_const.sub planeNormSq_contDiff.contDiffAt).sqrt (by simp; linarith)
  · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).contDiffAt
  · exact contDiffAt_const
variable {K : Set Phase} {DK : PositiveEllipticRationalDisk K} (md : ModData DK)
namespace ModData
end ModData
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology Planar
open scoped ContDiff NNReal
namespace Planar.LField
lemma ofSmooth_Fl_eq (Y : ℂ → ℂ) (hY : ContDiff ℝ ∞ Y) (hs : HasCompactSupport Y) (t : ℝ) (z : ℂ) :
    (ofSmooth Y hY hs).Fl t z = SmoothFlow.flowC (fun _ => Y) t z := by
  have e : SmoothFlow.Xc (fun _ : ℝ => Y) = fun _ => Y := rfl
  show GlobalFlow.flow (fun _ => Y) t z = GlobalFlow.flow (SmoothFlow.Xc (fun _ : ℝ => Y)) t z
  rw [e]
theorem ofSmooth_Fl_contDiff (Y : ℂ → ℂ) (hY : ContDiff ℝ ∞ Y) (hs : HasCompactSupport Y) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => (ofSmooth Y hY hs).Fl p.1 p.2 := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ y : ℂ, R ≤ ‖y‖ → Y y = 0 := by
    obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
    refine ⟨R + 1, fun y hy => ?_⟩
    by_contra hne
    have := hR (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  have hC : SmoothFlow.CField (fun _ : ℝ => Y) R :=
    ⟨hY.comp contDiff_snd, fun _ y hy => hR y hy⟩
  have e : (fun p : ℝ × ℂ => (ofSmooth Y hY hs).Fl p.1 p.2) =
      fun p : ℝ × ℂ => SmoothFlow.flowC (fun _ => Y) p.1 p.2 :=
    funext fun p => ofSmooth_Fl_eq Y hY hs p.1 p.2
  rw [e]
  exact SmoothFlow.flowC_joint hC
end Planar.LField
namespace DiskDyn
noncomputable section
variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)
lemma Yc_contDiffAt_open {w : ℂ} (hw : ‖w‖ < 1) : ContDiffAt ℝ ∞ (Yc D.disk) w :=
  Yc_contDiffAt (D.smooth _ (mem_closedUnitDisk_eC.2 hw.le))
lemma ipYc_continuousOn : ContinuousOn (fun y => ip (Yc D.disk y) y) (Metric.closedBall 0 1) :=
  fun y hy => by
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have h := (Yc_contDiffAt (D.smooth _ (mem_closedUnitDisk_eC.2 hy))).continuousAt
    exact (ip_continuous.continuousAt.comp (h.prodMk continuousAt_id)).continuousWithinAt
lemma out_collar : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧
    ∀ y : ℂ, ρ₁ ≤ ‖y‖ → ‖y‖ ≤ 1 → 0 < ip (Yc D.disk y) y := by
  set g := fun y : ℂ => ip (Yc D.disk y) y
  have hcpt : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨y₀, hy₀, hmin⟩ := hcpt.exists_isMinOn hne
    ((ipYc_continuousOn D).mono Metric.sphere_subset_closedBall)
  have hm : 0 < g y₀ := ip_Yc_pos D (by simpa using hy₀)
  have huc := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
    (ipYc_continuousOn D)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hηc⟩ := huc (g y₀ / 2) (half_pos hm)
  refine ⟨max (1 / 2) (1 - η / 2), lt_max_of_lt_left (by norm_num),
    max_lt (by norm_num) (by linarith), fun y hy1 hy2 => ?_⟩
  have hy0 : y ≠ 0 := fun h => by
    rw [h, norm_zero] at hy1; linarith [le_max_left (1 / 2 : ℝ) (1 - η / 2)]
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy0
  set y' := ((‖y‖)⁻¹ : ℝ) • y
  have hy' : ‖y'‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hny.ne']
  have hd : dist y y' < η := by
    rw [dist_eq_norm]
    have : y - y' = ((1 - (‖y‖)⁻¹ : ℝ)) • y := by simp only [y', sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonpos, neg_sub, sub_mul, inv_mul_cancel₀ hny.ne']
    · have := le_max_right (1 / 2 : ℝ) (1 - η / 2); linarith
    · rw [sub_nonpos]; exact one_le_inv₀ hny |>.2 hy2
  have h1 := hηc y (by rw [Metric.mem_closedBall, dist_zero_right]; exact hy2) y'
    (by rw [Metric.mem_closedBall, dist_zero_right, hy']) hd
  have h2 : g y₀ ≤ g y' := hmin (by simpa using hy')
  rw [Real.dist_eq] at h1
  have := (abs_lt.1 h1).1
  show 0 < g y
  linarith
lemma noper_of {V : LField} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hnp : NoPeriodic D.disk)
    (hag : ∀ w : ℂ, ‖w‖ ≤ ρ → V.X w = Yc D.disk w)
    (hout : ∀ y : ℂ, ‖y‖ = ρ → 0 < ip (V.X y) y) :
    ∀ y : ℂ, 0 < ‖y‖ → ‖y‖ < ρ → ∀ P > 0, V.Fl P y ≠ y := by
  intro y hy0 hy1 P hP hper
  have hX0 : V.X 0 = 0 := by rw [hag 0 (by simp; linarith)]; exact Yc_zero D
  have hin : ∀ t, ‖V.Fl t y‖ < ρ := by
    intro t
    by_contra hge
    push Not at hge
    obtain ⟨n, hn⟩ := exists_nat_gt (t / P)
    have hnP : t < 0 + n * P := by
      rw [zero_add]; rwa [div_lt_iff₀ hP] at hn
    have := V.stay_out hρ hout hge hnP
    rw [V.Fl_periodic_int hper 0 n, V.Fl_zero] at this
    linarith
  refine hnp (fun t => eC (V.Fl t y)) P hP (fun t => by rw [V.Fl_periodic hper t])
    (fun t => mem_openUnitDisk_eC.2 (lt_trans (hin t) hρ1))
    (fun t h => V.Fl_ne_of_fixed (p := 0) (y := y) hX0
      (fun e => by rw [e, norm_zero] at hy0; linarith) t
      (by simpa using congrArg eC.symm h)) (fun t => ?_)
  have hd := eC.hasFDerivAt.comp_hasDerivAt t (V.Fl_deriv y t)
  rw [hag _ (hin t).le] at hd
  have e : (eC : ℂ →L[ℝ] Plane) (Yc D.disk (V.Fl t y)) =
      diskCharacteristic D.disk (eC (V.Fl t y)) := by simp [Yc]
  rw [e] at hd
  exact hd
end
end DiskDyn
end
section
open Set Filter Topology Planar
open scoped ContDiff NNReal
namespace Planar
noncomputable section
lemma implicit_time {F : ℝ × ℂ → ℝ} (hF : ContDiff ℝ ∞ F) {t₀ : ℝ} {w₀ : ℂ}
    (hd : fderiv ℝ F (t₀, w₀) (1, 0) ≠ 0) :
    ∃ τ : ℂ → ℝ, ContDiffAt ℝ ∞ τ w₀ ∧ τ w₀ = t₀ ∧ ∀ᶠ w in 𝓝 w₀, F (τ w, w) = F (t₀, w₀) := by
  set Φ : ℝ × ℂ → ℝ × ℂ := fun p => (F p, p.2)
  have hΦ : ContDiff ℝ ∞ Φ := hF.prodMk contDiff_snd
  set p₀ : ℝ × ℂ := (t₀, w₀)
  have hFd : HasFDerivAt F (fderiv ℝ F p₀) p₀ := (hF.differentiable (by simp) p₀).hasFDerivAt
  set L : ℝ × ℂ →L[ℝ] ℝ × ℂ := (fderiv ℝ F p₀).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hΦd : HasFDerivAt Φ L p₀ := hFd.prodMk hasFDerivAt_snd
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 ?_
    rintro ⟨a, b⟩ h
    simp only [L, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    have : (a, (0 : ℂ)) = a • ((1 : ℝ), (0 : ℂ)) := by simp
    rw [this, map_smul, smul_eq_mul] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · simp [h]
    · exact absurd h hd
  set e : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
    (LinearEquiv.ofInjectiveEndo (L : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) hinj).toContinuousLinearEquiv
  have he : HasFDerivAt Φ (e : ℝ × ℂ →L[ℝ] ℝ × ℂ) p₀ := by
    have : (e : ℝ × ℂ →L[ℝ] ℝ × ℂ) = L := ContinuousLinearMap.ext fun v => rfl
    rw [this]; exact hΦd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set P := hΦ.contDiffAt.toOpenPartialHomeomorph Φ he hn
  have hPcoe : (P : ℝ × ℂ → ℝ × ℂ) = Φ := hΦ.contDiffAt.toOpenPartialHomeomorph_coe he hn
  have hp₀ : p₀ ∈ P.source := hΦ.contDiffAt.mem_toOpenPartialHomeomorph_source he hn
  have hsm : ContDiffAt ℝ ∞ P.symm (Φ p₀) := hΦ.contDiffAt.to_localInverse he hn
  set τ : ℂ → ℝ := fun w => (P.symm (F p₀, w)).1
  have hpath : ContDiffAt ℝ ∞ (fun w : ℂ => ((F p₀, w) : ℝ × ℂ)) w₀ :=
    (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨τ, ?_, ?_, ?_⟩
  · have : ContDiffAt ℝ ∞ P.symm ((fun w : ℂ => ((F p₀, w) : ℝ × ℂ)) w₀) := hsm
    exact contDiffAt_fst.comp w₀ (this.comp w₀ hpath)
  · show (P.symm (F p₀, w₀)).1 = t₀
    have : (F p₀, w₀) = P p₀ := by rw [hPcoe]
    rw [this, P.left_inv hp₀]
  · have htgt : P.target ∈ 𝓝 (F p₀, w₀) := by
      have : (F p₀, w₀) = P p₀ := by rw [hPcoe]
      rw [this]; exact P.open_target.mem_nhds (P.map_source hp₀)
    have hev := hpath.continuousAt.preimage_mem_nhds htgt
    filter_upwards [hev] with w hw
    have h1 := P.right_inv hw
    rw [hPcoe] at h1
    have h2 : (P.symm (F p₀, w)).2 = w := congrArg Prod.snd h1
    have h3 : F (P.symm (F p₀, w)) = F p₀ := congrArg Prod.fst h1
    have : ((τ w, w) : ℝ × ℂ) = P.symm (F p₀, w) := by
      ext
      · rfl
      · exact h2.symm
    rw [this, h3]
namespace LField
variable {V : LField} (S : V.SourceDisk)
lemma SourceDisk.cross_unique {w : ℂ} {t s : ℝ} (ht : ‖V.Fl t w‖ = S.R) (hs : ‖V.Fl s w‖ = S.R) :
    t = s := by
  rcases lt_trichotomy t s with h | h | h
  · have := V.stay_out S.hR S.out ht.ge h; linarith
  · exact h
  · have := V.stay_out S.hR S.out hs.ge h; linarith
lemma SourceDisk.cross_exists {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ S.R) :
    ∃ t ≥ 0, ‖V.Fl t w‖ = S.R := by
  obtain ⟨t₁, ht₁, ht₁R⟩ := S.exit hw0
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc ht₁
    ((continuous_norm.comp (V.Fl_continuous_t w)).continuousOn)
    (show S.R ∈ Icc ‖V.Fl 0 w‖ ‖V.Fl t₁ w‖ from ⟨by rw [V.Fl_zero]; exact hw, ht₁R⟩)
  exact ⟨t, ht.1, hteq⟩
lemma SourceDisk.exitTime_spec {w : ℂ} (h : ∃ t, ‖V.Fl t w‖ = S.R) :
    ‖V.Fl (S.exitTime w) w‖ = S.R := by
  rw [SourceDisk.exitTime, dif_pos h]; exact h.choose_spec
lemma SourceDisk.exitTime_eq {w : ℂ} {t : ℝ} (ht : ‖V.Fl t w‖ = S.R) : S.exitTime w = t :=
  S.cross_unique (S.exitTime_spec ⟨t, ht⟩) ht
lemma SourceDisk.exitTime_nonneg {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ S.R) : 0 ≤ S.exitTime w := by
  obtain ⟨t, ht, hte⟩ := S.cross_exists hw0 hw
  rw [S.exitTime_eq hte]; exact ht
lemma SourceDisk.norm_exitPt {w : ℂ} (h : ∃ t, ‖V.Fl t w‖ = S.R) : ‖S.exitPt w‖ = S.R :=
  S.exitTime_spec h
theorem SourceDisk.exitTime_contDiffAt (hFl : ContDiff ℝ ∞ fun p : ℝ × ℂ => V.Fl p.1 p.2)
    {w₀ : ℂ} (h : ∃ t, ‖V.Fl t w₀‖ = S.R) : ContDiffAt ℝ ∞ S.exitTime w₀ := by
  set F : ℝ × ℂ → ℝ := fun p => ‖V.Fl p.1 p.2‖ ^ 2
  have hF : ContDiff ℝ ∞ F := (contDiff_norm_sq ℝ).comp hFl
  set t₀ := S.exitTime w₀
  have ht₀ : ‖V.Fl t₀ w₀‖ = S.R := S.exitTime_spec h
  have hd : fderiv ℝ F (t₀, w₀) (1, 0) ≠ 0 := by
    have hpath : HasDerivAt (fun t : ℝ => ((t, w₀) : ℝ × ℂ)) ((1 : ℝ), (0 : ℂ)) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ w₀)
    have h1 := ((hF.differentiable (by simp) (t₀, w₀)).hasFDerivAt).comp_hasDerivAt t₀ hpath
    have h2 := V.nsq_deriv w₀ t₀
    have := h1.unique h2
    rw [this]
    have := S.out _ ht₀
    positivity
  obtain ⟨τ, hτ, hτ0, hev⟩ := implicit_time hF hd
  refine hτ.congr_of_eventuallyEq ?_
  filter_upwards [hev] with w hw
  have : ‖V.Fl (τ w) w‖ = S.R := by
    have h0 : F (t₀, w₀) = S.R ^ 2 := by simp only [F]; rw [ht₀]
    rw [h0] at hw
    have := S.hR
    have hn := norm_nonneg (V.Fl (τ w) w)
    simp only [F] at hw
    nlinarith [sq_nonneg (‖V.Fl (τ w) w‖ - S.R), sq_nonneg (‖V.Fl (τ w) w‖ + S.R)]
  exact S.exitTime_eq this
theorem SourceDisk.exitPt_contDiffAt (hFl : ContDiff ℝ ∞ fun p : ℝ × ℂ => V.Fl p.1 p.2)
    {w₀ : ℂ} (h : ∃ t, ‖V.Fl t w₀‖ = S.R) : ContDiffAt ℝ ∞ S.exitPt w₀ :=
  hFl.contDiffAt.comp w₀ ((S.exitTime_contDiffAt hFl h).prodMk contDiffAt_id)
end LField
end
end Planar
end
section
open BirkhoffGlobalSection Set Filter Topology Planar SphereFlow
open scoped ContDiff NNReal
namespace DiskDyn
noncomputable section
lemma center_char {D : Plane → Phase} {p : Phase} (hp : nrm p = 1) {W : Set Plane}
    (hW : IsOpen W) {φ : Plane → Plane} (hφ : ∀ u ∈ W, ContDiffAt ℝ ∞ φ u)
    (hD : ∀ u ∈ W, D u = Lu p (model (φ u))) (hφ1 : ∀ u ∈ W, planeNormSq (φ u) < 1)
    {u : Plane} (hu : u ∈ W) :
    fderiv ℝ φ u (diskCharacteristic D u) = (-(1/2) * detP (fderiv ℝ φ u)) • φ u := by
  have hev : D =ᶠ[𝓝 u] fun v => Lu p (model (φ v)) := by
    filter_upwards [hW.mem_nhds hu] with v hv using hD v hv
  have hφd : DifferentiableAt ℝ φ u := (hφ u hu).differentiableAt (by simp)
  have hmd : DifferentiableAt ℝ model (φ u) :=
    (model_contDiffAt (hφ1 u hu)).differentiableAt (by simp)
  have hcomp : DifferentiableAt ℝ (fun v => model (φ v)) u := hmd.comp u hφd
  rw [diskChar_congr hev, diskChar_Lu hp hcomp]
  have : diskCharacteristic (fun v => model (φ v)) u =
      adjv (fderiv ℝ φ u) (diskCharacteristic model (φ u)) := diskChar_comp hmd hφd
  rw [this, diskChar_model (hφ1 u hu), map_adjv, smul_smul]
  ring_nf
lemma ray_of_linear {z : ℝ → ℂ} {c : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : Continuous c)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z ((c t : ℂ) * z t) t) :
    z b = (Real.exp (∫ s in a..b, c s) : ℂ) * z a := by
  set C : ℝ → ℝ := fun t => ∫ s in a..t, c s
  have hC' : ∀ t, HasDerivAt C (c t) t := fun t => (hc.integral_hasStrictDerivAt a t).hasDerivAt
  have hC : ∀ t ∈ Icc a b, HasDerivWithinAt C (c t) (Icc a b) t := fun t _ =>
    (hC' t).hasDerivWithinAt
  set g : ℝ → ℂ := fun t => (Real.exp (-C t) : ℂ) * z t
  have hg : ∀ t ∈ Ico a b, HasDerivWithinAt g 0 (Ici t) t := by
    intro t ht
    have htI : t ∈ Icc a b := Ico_subset_Icc_self ht
    have h1 : HasDerivWithinAt (fun t => Real.exp (-C t)) (Real.exp (-C t) * (-c t)) (Icc a b) t :=
      ((hC t htI).neg).exp
    have h1c : HasDerivWithinAt (fun t => (Real.exp (-C t) : ℂ))
        ((Real.exp (-C t) * (-c t) : ℝ) : ℂ) (Icc a b) t := h1.ofReal_comp
    have h2 := h1c.mul (hz t htI).hasDerivWithinAt
    have h3 : HasDerivWithinAt g 0 (Icc a b) t :=
      h2.congr_deriv (by push_cast; ring)
    exact h3.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩)
  have hCc : ContinuousOn C (Icc a b) := fun t ht => (hC t ht).continuousWithinAt
  have hgc : ContinuousOn g (Icc a b) := fun t ht =>
    ((Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
      hCc.neg)) t ht).mul (hz t ht).continuousAt.continuousWithinAt
  have := constant_of_has_deriv_right_zero hgc hg b ⟨hab, le_rfl⟩
  simp only [g, C, intervalIntegral.integral_same, neg_zero, Real.exp_zero, Complex.ofReal_one,
    one_mul] at this
  have hne : (Real.exp (-∫ s in a..b, c s) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  calc z b = (Real.exp (∫ s in a..b, c s) : ℂ) * ((Real.exp (-∫ s in a..b, c s) : ℂ) * z b) := by
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          Complex.ofReal_one, one_mul]
    _ = _ := by rw [this]
end
end DiskDyn
end
section
open BirkhoffGlobalSection Set Filter Topology Planar SphereFlow
open scoped ContDiff NNReal
namespace DiskDyn
noncomputable section
variable {K : Set Phase}
namespace CenterChart
variable {D : PositiveEllipticRationalDisk K} (cc : CenterChart D)
lemma nrm_p : nrm (D.disk 0) = 1 := by
  have h0 : (0 : Plane) ∈ closedUnitDisk := by simp [closedUnitDisk, planeNormSq]
  exact (mem_sphere_iff _).1 (D.sphere 0 h0)
lemma detP_continuous : Continuous (detP : (Plane →L[ℝ] Plane) → ℝ) := by
  unfold detP mat; fun_prop
lemma fderiv_continuousAt {u : Plane} (hu : u ∈ cc.W) : ContinuousAt (fderiv ℝ cc.φ) u :=
  ((cc.smooth u hu).fderiv_right (m := 0) (by simp)).continuousAt
lemma Wn_open : IsOpen cc.Wn := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨hu, hd⟩
  have h1 := cc.Wopen.mem_nhds hu
  have h2 := ((detP_continuous.continuousAt).comp (cc.fderiv_continuousAt hu)).eventually
    (gt_mem_nhds hd)
  filter_upwards [h1, h2] with v hv1 hv2 using ⟨hv1, hv2⟩
lemma zero_mem_Wn : (0 : Plane) ∈ cc.Wn := ⟨cc.zero_mem, cc.det0⟩
lemma ψ_zero : cc.ψ 0 = 0 := by simp [ψ, cc.φ0]
lemma ψ_hasFDerivAt {w : ℂ} (hw : eC w ∈ cc.W) :
    HasFDerivAt cc.ψ ((eC.symm : Plane →L[ℝ] ℂ).comp ((fderiv ℝ cc.φ (eC w)).comp
      (eC : ℂ →L[ℝ] Plane))) w := by
  have hφ : HasFDerivAt cc.φ (fderiv ℝ cc.φ (eC w)) (eC w) :=
    ((cc.smooth _ hw).differentiableAt (by simp)).hasFDerivAt
  exact eC.symm.hasFDerivAt.comp w (hφ.comp w eC.hasFDerivAt)
lemma ψ_char {w : ℂ} (hw : eC w ∈ cc.W) :
    (eC.symm : Plane →L[ℝ] ℂ) ((fderiv ℝ cc.φ (eC w)) (eC (Yc D.disk w))) =
      ((-(1/2) * detP (fderiv ℝ cc.φ (eC w)) : ℝ) : ℂ) * cc.ψ w := by
  have h := center_char (CenterChart.nrm_p (D := D)) cc.Wopen cc.smooth cc.eq cc.lt1 hw
  simp only [Yc, ContinuousLinearEquiv.apply_symm_apply]
  rw [h, map_smul, Complex.real_smul]
  rfl
theorem ray_flow {V : LField} {w : ℂ} {a b : ℝ} (hab : a ≤ b)
    (hin : ∀ s ∈ Icc a b, eC (V.Fl s w) ∈ cc.Wn)
    (hX : ∀ s ∈ Icc a b, V.X (V.Fl s w) = Yc D.disk (V.Fl s w)) :
    ∃ l : ℝ, 1 ≤ l ∧ cc.ψ (V.Fl b w) = (l : ℂ) * cc.ψ (V.Fl a w) := by
  set c : ℝ → ℝ := fun t => -(1/2) * detP (fderiv ℝ cc.φ (eC (V.Fl t w)))
  have hcc : ContinuousOn c (Icc a b) := fun t ht => by
    have h1 : ContinuousAt (fun t => fderiv ℝ cc.φ (eC (V.Fl t w))) t :=
      ContinuousAt.comp (g := fderiv ℝ cc.φ) (cc.fderiv_continuousAt (hin t ht).1)
        (eC.continuous.comp (V.Fl_continuous_t w)).continuousAt
    exact (continuous_const.continuousAt.mul (detP_continuous.continuousAt.comp h1)).continuousWithinAt
  set c' : ℝ → ℝ := fun t => c (projIcc a b hab t)
  have hc' : Continuous c' :=
    hcc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun t => (projIcc a b hab t).2)
  have hcc' : ∀ t ∈ Icc a b, c' t = c t := fun t ht => by
    simp only [c', projIcc_of_mem hab ht]
  have hpos : ∀ t ∈ Icc a b, 0 < c t := fun t ht => by
    have := (hin t ht).2; simp only [c]; linarith
  have hz : ∀ t ∈ Icc a b, HasDerivAt (fun t => cc.ψ (V.Fl t w))
      ((c' t : ℂ) * cc.ψ (V.Fl t w)) t := by
    intro t ht
    have hd := (cc.ψ_hasFDerivAt (hin t ht).1).comp_hasDerivAt t (V.Fl_deriv w t)
    rw [hcc' t ht]
    have e : ((c t : ℂ) * cc.ψ (V.Fl t w)) = ((eC.symm : Plane →L[ℝ] ℂ).comp
        ((fderiv ℝ cc.φ (eC (V.Fl t w))).comp (eC : ℂ →L[ℝ] Plane))) (V.X (V.Fl t w)) := by
      simp only [ContinuousLinearMap.comp_apply]
      rw [hX t ht]
      exact (cc.ψ_char (hin t ht).1).symm
    rw [e]; exact hd
  have := ray_of_linear hab hc' hz
  refine ⟨Real.exp (∫ s in a..b, c' s), ?_, this⟩
  rw [← Real.exp_zero]
  refine Real.exp_le_exp.2 (intervalIntegral.integral_nonneg hab fun t ht => ?_)
  rw [hcc' t ht]; exact (hpos t ht).le
end CenterChart
end
end DiskDyn
end
section
open BirkhoffGlobalSection Set Filter Topology Planar SphereFlow
open scoped ContDiff NNReal
namespace Planar.LField
variable {V : LField}
def SourceDisk.inner (S : V.SourceDisk) (R' r : ℝ) (hr : 0 < r) (hrR : r < R') (hR' : R' ≤ S.r₀)
    (hnz : ∀ y, r ≤ ‖y‖ → ‖y‖ ≤ R' → V.X y ≠ 0) : V.SourceDisk where
  R := R'
  r₀ := r
  c := S.c
  hr₀ := hr
  hr₀1 := hrR
  hc := S.hc
  src y hy := S.src y (hy.trans (hrR.le.trans hR'))
  out y hy := by
    have := S.src y (by rw [hy]; exact hR')
    rw [hy] at this
    have := mul_pos S.hc (pow_pos (lt_trans hr hrR) 2)
    linarith
  nz := hnz
  noper y hy0 hy1 P hP := S.noper y hy0 (lt_of_lt_of_le hy1 (hR'.trans S.hr₀1.le)) P hP
end Planar.LField
end
section
open BirkhoffGlobalSection Set Filter Topology Planar SphereFlow
open scoped ContDiff NNReal
namespace DiskDyn
noncomputable section
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K}
namespace CenterChart
variable (cc : CenterChart D)
lemma ψ_contDiffAt {w : ℂ} (hw : eC w ∈ cc.W) : ContDiffAt ℝ ∞ cc.ψ w :=
  eC.symm.contDiff.contDiffAt.comp w ((cc.smooth _ hw).comp w eC.contDiff.contDiffAt)
lemma fderiv_ψ_zero : fderiv ℝ cc.ψ 0 = (eC.symm : Plane →L[ℝ] ℂ).comp
    ((fderiv ℝ cc.φ 0).comp (eC : ℂ →L[ℝ] Plane)) := by
  have := cc.ψ_hasFDerivAt (w := 0) (by simp; exact cc.zero_mem)
  rw [map_zero] at this
  exact this.fderiv
lemma fderiv_ψ_injective : Function.Injective (fderiv ℝ cc.ψ 0) := by
  rw [fderiv_ψ_zero, injective_iff_map_eq_zero]
  intro v hv
  simp only [ContinuousLinearMap.comp_apply] at hv
  have h1 : (fderiv ℝ cc.φ 0) (eC v) = 0 := by
    have := congrArg eC hv; simpa using this
  have h2 := adjv_map (fderiv ℝ cc.φ 0) (eC v)
  rw [h1, show adjv (fderiv ℝ cc.φ 0) 0 = 0 by ext i; fin_cases i <;> simp [adjv]] at h2
  have h3 : eC v = 0 := by
    have := smul_eq_zero.1 h2.symm
    rcases this with h | h
    · exact absurd h cc.det0.ne
    · exact h
  simpa using congrArg eC.symm h3
theorem LocalInv.exists' : Nonempty cc.LocalInv := by
  obtain ⟨rW, hrW, hball⟩ := Metric.isOpen_iff.1 (cc.Wn_open.preimage eC.continuous) 0
    (by simp; exact cc.zero_mem_Wn)
  set χ : ContDiffBump (0 : ℂ) := ⟨rW / 4, rW / 2, by positivity, by linarith⟩
  set ψ' : ℂ → ℂ := fun w => χ w • cc.ψ w
  have hψ' : ContDiff ℝ ∞ ψ' := by
    refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : ‖w‖ < rW
    · have : eC w ∈ cc.W := (hball (by rw [Metric.mem_ball, dist_zero_right]; exact hw)).1
      exact (χ.contDiff.contDiffAt).smul (cc.ψ_contDiffAt this)
    · push Not at hw
      have hnb : {y : ℂ | rW / 2 < ‖y‖} ∈ 𝓝 w :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (by show rW / 2 < ‖w‖; linarith)
      refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hnb] with y hy
      have : χ y = 0 := by
        rw [← Function.notMem_support, χ.support_eq, Metric.mem_ball, dist_zero_right]
        exact not_lt.2 (le_of_lt hy)
      simp only [ψ', this, zero_smul]
  have heq : ∀ w : ℂ, ‖w‖ ≤ rW / 4 → ψ' w = cc.ψ w := fun w hw => by
    show χ w • cc.ψ w = _
    rw [χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hw), one_smul]
  have hev : ψ' =ᶠ[𝓝 0] cc.ψ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0:ℝ) < rW / 4)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact heq w hw.le
  have hd0 : fderiv ℝ ψ' 0 = fderiv ℝ cc.ψ 0 := hev.fderiv_eq
  have hinj0 : Function.Injective (fderiv ℝ ψ' 0) := by rw [hd0]; exact cc.fderiv_ψ_injective
  obtain ⟨U, hU, hU0, hUinj, hUimg, g, hg, hgs⟩ := Embed.embedding_near_compact hψ'
    isCompact_singleton (injOn_singleton _ _) (fun c hc => by
      rw [mem_singleton_iff.1 hc]
      exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj0).toContinuousLinearEquiv, by ext1 v; rfl⟩)
  have h0U : (0 : ℂ) ∈ U := hU0 rfl
  have hψ'0 : ψ' 0 = 0 := by rw [heq 0 (by simp; positivity)]; exact cc.ψ_zero
  have hg0 : g 0 = 0 := by have := hg 0 h0U; rwa [hψ'0] at this
  have himg : ψ' '' U ∈ 𝓝 (0 : ℂ) := by rw [← hψ'0]; exact hUimg.mem_nhds ⟨0, h0U, rfl⟩
  have hgc : ContinuousAt g 0 := by
    have := (hgs 0 (by rw [← hψ'0]; exact ⟨0, h0U, rfl⟩)).continuousAt; exact this
  obtain ⟨s₁, hs₁, hs₁b⟩ := Metric.mem_nhds_iff.1 himg
  obtain ⟨s₂, hs₂, hs₂b⟩ := Metric.continuousAt_iff.1 hgc (rW / 4) (by positivity)
  set s := min s₁ s₂
  have hs : 0 < s := lt_min hs₁ hs₂
  have hgb : ∀ a : ℂ, ‖a‖ < s → ‖g a‖ < rW / 4 := fun a ha => by
    have := hs₂b (by rw [dist_zero_right]; exact lt_of_lt_of_le ha (min_le_right _ _))
    rwa [hg0, dist_zero_right] at this
  have hmem : ∀ a : ℂ, ‖a‖ < s → a ∈ ψ' '' U := fun a ha => by
    have : a ∈ Metric.ball (0 : ℂ) s₁ := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le ha (min_le_left _ _)
    exact hs₁b this
  have hrt : ∀ a : ℂ, ‖a‖ < s → ψ' (g a) = a := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := hmem a ha
    rw [hg x hx]
  refine ⟨⟨s, hs, g, hg0, fun a ha => hgs a (hmem a ha),
    fun a ha => hball (by rw [Metric.mem_ball, dist_zero_right]; linarith [hgb a ha]),
    fun a ha => by rw [← heq _ (hgb a ha).le]; exact hrt a ha, ?_⟩⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 h0U
  refine ⟨min r (rW / 4), lt_min hr (by positivity), fun w hw hψw => ?_⟩
  have hwU : w ∈ U := by
    have : w ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hw (min_le_left _ _)
    exact hrU this
  have : ψ' w = cc.ψ w := heq w (lt_of_lt_of_le hw (min_le_right _ _)).le
  rw [← this]; exact hg w hwU
end CenterChart
end
end DiskDyn
end
section
open BirkhoffGlobalSection Set Filter Topology Planar SphereFlow
open scoped ContDiff NNReal
namespace Planar.LField
variable {V : LField}
lemma decay_back {r₀ c : ℝ} (hc : 0 < c) (hsrc : ∀ y, ‖y‖ ≤ r₀ → c * ‖y‖ ^ 2 ≤ ip (V.X y) y)
    {w : ℂ} (hin : ∀ t ≤ 0, ‖V.Fl t w‖ ≤ r₀) {t : ℝ} (ht : 0 ≤ t) :
    ‖V.Fl (-t) w‖ ^ 2 ≤ ‖w‖ ^ 2 * Real.exp (-(2 * c) * t) := by
  set g := fun s => ‖V.Fl s w‖ ^ 2
  set h := fun s => g s * Real.exp (-(2 * c) * s)
  have hderiv : ∀ s, HasDerivAt h (2 * ip (V.X (V.Fl s w)) (V.Fl s w) * Real.exp (-(2 * c) * s) +
      g s * (Real.exp (-(2 * c) * s) * (-(2 * c)))) s := fun s => by
    have h2 := ((hasDerivAt_id s).const_mul (-(2 * c))).exp
    simp only [mul_one, id] at h2
    exact (V.nsq_deriv w s).mul h2
  have hmono : MonotoneOn h (Iic 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0)
      (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ => (hderiv s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Iic] at hs
    rw [(hderiv s).deriv]
    have := hsrc _ (hin s (le_of_lt hs))
    have he := Real.exp_pos (-(2 * c) * s)
    simp only [g]
    nlinarith
  have hm := hmono (mem_Iic.2 (by linarith : -t ≤ 0)) (mem_Iic.2 le_rfl) (by linarith)
  simp only [h, g, mul_zero, Real.exp_zero, mul_one, V.Fl_zero] at hm
  have he : Real.exp (-(2 * c) * -t) * Real.exp (-(2 * c) * t) = 1 := by
    rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_right hm (Real.exp_pos (-(2 * c) * t)).le
  rw [mul_assoc, he, mul_one] at this
  exact this
lemma tendsto_back {r₀ c : ℝ} (hc : 0 < c) (hsrc : ∀ y, ‖y‖ ≤ r₀ → c * ‖y‖ ^ 2 ≤ ip (V.X y) y)
    {w : ℂ} (hin : ∀ t ≤ 0, ‖V.Fl t w‖ ≤ r₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ 0, ∀ t ≥ T, ‖V.Fl (-t) w‖ < ε := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ‖w‖ ^ 2 * Real.exp (-(2 * c) * T) < ε ^ 2 := by
    have : Tendsto (fun T : ℝ => ‖w‖ ^ 2 * Real.exp (-(2 * c) * T)) atTop (𝓝 (‖w‖ ^ 2 * 0)) := by
      refine tendsto_const_nhds.mul ?_
      exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds (by positivity))).exists
  refine ⟨max T 0, le_max_right _ _, fun t ht => ?_⟩
  have h1 := decay_back hc hsrc hin (le_trans (le_max_right T 0) ht)
  have h2 : ‖w‖ ^ 2 * Real.exp (-(2 * c) * t) ≤ ‖w‖ ^ 2 * Real.exp (-(2 * c) * T) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith [le_trans (le_max_left T 0) ht])) (sq_nonneg _)
  have h3 : ‖V.Fl (-t) w‖ ^ 2 < ε ^ 2 := by linarith
  nlinarith [norm_nonneg (V.Fl (-t) w)]
end Planar.LField
namespace DiskDyn
noncomputable section
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K}
namespace CenterChart
variable (cc : CenterChart D)
lemma ψ_ne_zero {w : ℂ} (hw : eC w ∈ cc.W) (hw0 : w ≠ 0) : cc.ψ w ≠ 0 := by
  intro h
  have h1 : cc.φ (eC w) = 0 := by simpa [ψ] using congrArg eC h
  have := cc.inj hw cc.zero_mem (by rw [h1, cc.φ0])
  exact hw0 (by simpa using congrArg eC.symm this)
lemma ψ_lower {r R : ℝ} (hr : 0 < r) (hsub : ∀ w : ℂ, ‖w‖ ≤ R → eC w ∈ cc.W) :
    ∃ m > 0, ∀ w : ℂ, r ≤ ‖w‖ → ‖w‖ ≤ R → m ≤ ‖cc.ψ w‖ := by
  set A := {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R}
  have hA : IsCompact A := Planar.LField.isCompact_annulus r R
  by_cases hne : A.Nonempty
  · have hc : ContinuousOn (fun w => ‖cc.ψ w‖) A := fun w hw =>
      (continuous_norm.continuousAt.comp (cc.ψ_contDiffAt (hsub w hw.2)).continuousAt).continuousWithinAt
    obtain ⟨w₀, hw₀, hmin⟩ := hA.exists_isMinOn hne hc
    have hw₀0 : w₀ ≠ 0 := fun h => by
      have h1 := hw₀.1; rw [h, norm_zero] at h1; linarith
    refine ⟨‖cc.ψ w₀‖, norm_pos_iff.2 (cc.ψ_ne_zero (hsub w₀ hw₀.2) hw₀0), fun w h1 h2 => ?_⟩
    exact hmin ⟨h1, h2⟩
  · exact ⟨1, one_pos, fun w h1 h2 => absurd ⟨w, h1, h2⟩ hne⟩
end CenterChart
end
end DiskDyn
end
section
open BirkhoffGlobalSection Set Filter Topology Planar SphereFlow
open scoped ContDiff NNReal
namespace DiskDyn
noncomputable section
variable {K : Set Phase}
namespace LeafData
variable {D : PositiveEllipticRationalDisk K} (L : LeafData D)
lemma r₀_lt_ρ₁ : L.sdf.S.r₀ < L.sdf.ρ₁ := by have := L.sdf.S.hr₀1; rwa [L.sdf.SR] at this
def Si : L.V.SourceDisk :=
  L.sdf.S.inner L.r₁ (L.r₁ / 2) (by linarith [L.hr₁]) (by linarith [L.hr₁]) L.hr₁S
    (fun y hy1 hy2 => L.Y_ne (by linarith [L.hr₁]) (by linarith [L.hr₁S, L.r₀_lt_ρ₁]))
lemma SB_R : L.SB.R = L.sdf.ρ₁ := L.sdf.SR
lemma Si_R : L.Si.R = L.r₁ := rfl
lemma norm_s₀e (θ : ℝ) : ‖(L.s₀ : ℂ) * Complex.exp (θ * Complex.I)‖ = L.s₀ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos L.hs₀]
lemma norm_st (θ : ℝ) : ‖L.st θ‖ < L.rl := L.hs₀g _ (by rw [L.norm_s₀e])
lemma ψ_st (θ : ℝ) : L.cc.ψ (L.st θ) = (L.s₀ : ℂ) * Complex.exp (θ * Complex.I) :=
  L.li.right _ (by rw [L.norm_s₀e]; exact L.hs₀s)
lemma st_ne (θ : ℝ) : L.st θ ≠ 0 := by
  intro h
  have := L.ψ_st θ
  rw [h, L.cc.ψ_zero] at this
  have h2 := congrArg norm this
  rw [norm_zero, L.norm_s₀e] at h2
  linarith [L.hs₀]
end LeafData
end
end DiskDyn
end
section
open BirkhoffGlobalSection Set Filter Topology Planar SphereFlow
open scoped ContDiff NNReal
namespace Planar.LField
variable {V : LField} (S : V.SourceDisk)
lemma SourceDisk.exitTime_flow {w : ℂ} (h : ∃ t, ‖V.Fl t w‖ = S.R) (s : ℝ) :
    S.exitTime (V.Fl s w) = S.exitTime w - s := by
  apply S.exitTime_eq
  rw [← V.Fl_add, show s + (S.exitTime w - s) = S.exitTime w by ring]
  exact S.exitTime_spec h
lemma SourceDisk.exitPt_flow {w : ℂ} (h : ∃ t, ‖V.Fl t w‖ = S.R) (s : ℝ) :
    S.exitPt (V.Fl s w) = S.exitPt w := by
  rw [SourceDisk.exitPt, S.exitTime_flow h, ← V.Fl_add]; congr 1; ring
lemma SourceDisk.le_before {w : ℂ} (hw : ‖w‖ ≤ S.R) (h : ∃ t, ‖V.Fl t w‖ = S.R)
    (h0 : 0 ≤ S.exitTime w) {s : ℝ} (hs : s ∈ Icc 0 (S.exitTime w)) : ‖V.Fl s w‖ ≤ S.R := by
  by_contra hc
  push Not at hc
  obtain ⟨s', hs', hs'eq⟩ := intermediate_value_Icc hs.1
    ((continuous_norm.comp (V.Fl_continuous_t w)).continuousOn)
    (show S.R ∈ Icc ‖V.Fl 0 w‖ ‖V.Fl s w‖ from ⟨by rw [V.Fl_zero]; exact hw, hc.le⟩)
  have := S.exitTime_eq hs'eq
  rcases eq_or_lt_of_le hs.2 with e | hlt
  · rw [e, S.exitTime_spec h] at hc; exact lt_irrefl _ hc
  · linarith [hs'.2]
end Planar.LField
namespace DiskDyn
noncomputable section
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K}
namespace LeafData
variable (L : LeafData D)
lemma Y_eq {w : ℂ} (hw : ‖w‖ ≤ L.r₁) : L.V.X w = Yc D.disk w :=
  L.sdf.agree w (by linarith [L.hr₁S, L.r₀_lt_ρ₁, L.sdf.hρ₁₂])
lemma outer_cross {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ L.sdf.ρ₁) :
    ∃ t, ‖L.V.Fl t w‖ = L.SB.R := by
  obtain ⟨t, -, ht⟩ := L.SB.cross_exists hw0 (by rw [L.SB_R]; exact hw)
  exact ⟨t, ht⟩
lemma ray_inner {w : ℂ} {a b : ℝ} (hab : a ≤ b) (hin : ∀ s ∈ Icc a b, ‖L.V.Fl s w‖ ≤ L.r₁) :
    ∃ l : ℝ, 1 ≤ l ∧ L.cc.ψ (L.V.Fl b w) = (l : ℂ) * L.cc.ψ (L.V.Fl a w) :=
  L.cc.ray_flow hab (fun s hs => L.hr₁W _ (hin s hs)) (fun s hs => L.Y_eq (hin s hs))
lemma stays_inner {w : ℂ} {t : ℝ} (ht : 0 ≤ t) (hw : ‖w‖ < L.r₁) (hwt : ‖L.V.Fl t w‖ < L.r₁) :
    ∀ s ∈ Icc 0 t, ‖L.V.Fl s w‖ ≤ L.r₁ := by
  intro s hs
  by_contra hc
  push Not at hc
  rcases eq_or_lt_of_le hs.2 with e | hlt
  · rw [e] at hc; linarith
  · have := L.V.stay_out (ρ := L.r₁) L.hr₁ L.Si.out hc.le hlt
    linarith
lemma st_same {θ θ' t : ℝ} (h : L.V.Fl t (L.st θ) = L.st θ') :
    Complex.exp (θ * Complex.I) = Complex.exp (θ' * Complex.I) := by
  have hn : ∀ φ, ‖L.st φ‖ < L.r₁ := fun φ => by linarith [L.norm_st φ, L.hrl₁, L.hr₁]
  have key : ∀ {α β τ : ℝ}, 0 ≤ τ → L.V.Fl τ (L.st α) = L.st β →
      Complex.exp (α * Complex.I) = Complex.exp (β * Complex.I) := by
    intro α β τ hτ hαβ
    obtain ⟨l, hl, he⟩ := L.ray_inner hτ (L.stays_inner hτ (hn α) (by rw [hαβ]; exact hn β))
    rw [hαβ, L.V.Fl_zero, L.ψ_st, L.ψ_st] at he
    have hn1 := congrArg norm he
    rw [L.norm_s₀e, norm_mul, L.norm_s₀e, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)] at hn1
    have hl1 : l = 1 := by
      have := L.hs₀
      have : L.s₀ * (l - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    rw [hl1, Complex.ofReal_one, one_mul] at he
    have hs0 : (L.s₀ : ℂ) ≠ 0 := by exact_mod_cast L.hs₀.ne'
    exact (mul_left_cancel₀ hs0 he).symm
  rcases le_total 0 t with ht | ht
  · exact key ht h
  · have h' : L.V.Fl (-t) (L.st θ') = L.st θ := by
      rw [← h, ← L.V.Fl_add, add_neg_cancel, L.V.Fl_zero]
    exact (key (by linarith) h').symm
end LeafData
end
end DiskDyn
end
section
open BirkhoffGlobalSection Set Filter Topology Planar SphereFlow Real
open scoped ContDiff NNReal
namespace DiskDyn
noncomputable section
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K}
namespace LeafData
variable (L : LeafData D)
lemma st_norm_le (θ : ℝ) : ‖L.st θ‖ ≤ L.sdf.ρ₁ := by
  have := L.norm_st θ
  linarith [L.hrl₁, L.hr₁S, L.r₀_lt_ρ₁, L.hr₁]
lemma norm_E (θ : ℝ) : ‖L.E θ‖ = L.sdf.ρ₁ := by
  rw [← L.SB_R]; exact L.SB.norm_exitPt (L.outer_cross (L.st_ne θ) (L.st_norm_le θ))
lemma E_periodic (θ : ℝ) : L.E (θ + 2 * π) = L.E θ := by
  simp only [E, st]
  congr 3
  push_cast
  rw [add_mul, Complex.exp_add, show (2 * (π : ℂ)) * Complex.I = 2 * π * Complex.I by ring,
    Complex.exp_two_pi_mul_I, mul_one]
lemma E_inj {θ θ' : ℝ} (h : L.E θ = L.E θ') :
    Complex.exp (θ * Complex.I) = Complex.exp (θ' * Complex.I) := by
  have h1 := L.outer_cross (L.st_ne θ) (L.st_norm_le θ)
  have h2 := L.outer_cross (L.st_ne θ') (L.st_norm_le θ')
  set τ := L.SB.exitTime (L.st θ)
  set τ' := L.SB.exitTime (L.st θ')
  have he : L.V.Fl τ (L.st θ) = L.V.Fl τ' (L.st θ') := h
  refine L.st_same (t := τ + -τ') ?_
  rw [L.V.Fl_add, he, ← L.V.Fl_add, add_neg_cancel, L.V.Fl_zero]
lemma E_contDiff : ContDiff ℝ ∞ L.E := by
  refine contDiff_iff_contDiffAt.2 fun θ => ?_
  have hFl := LField.ofSmooth_Fl_contDiff L.sdf.Y L.sdf.smooth L.sdf.supp
  have hexit : ContDiffAt ℝ ∞ L.SB.exitPt (L.st θ) :=
    L.SB.exitPt_contDiffAt hFl (L.outer_cross (L.st_ne θ) (L.st_norm_le θ))
  have harg : ContDiffAt ℝ ∞ (fun θ : ℝ => (L.s₀ : ℂ) * Complex.exp (θ * Complex.I)) θ := by
    have : ContDiff ℝ ∞ (fun θ : ℝ => (L.s₀ : ℂ) * Complex.exp (θ * Complex.I)) := by
      have hexp : ContDiff ℝ ∞ (fun z : ℂ => Complex.exp z) :=
        Complex.contDiff_exp
      have hlin : ContDiff ℝ ∞ (fun θ : ℝ => (θ : ℂ) * Complex.I) :=
        (Complex.ofRealCLM.contDiff).mul contDiff_const
      exact contDiff_const.mul (hexp.comp hlin)
    exact this.contDiffAt
  have hg : ContDiffAt ℝ ∞ L.li.g ((L.s₀ : ℂ) * Complex.exp (θ * Complex.I)) :=
    L.li.smooth _ (by rw [L.norm_s₀e]; exact L.hs₀s)
  exact hexit.comp θ (hg.comp θ harg)
end LeafData
end
end DiskDyn
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)
lemma radial_tangent {e : Plane} (he : e ∈ unitCircle) :
    phaseDot (D.disk e) (fderiv ℝ D.disk e e) = 0 := by
  have hd : DifferentiableAt ℝ D.disk e := (D.smooth e (unitCircle_sub he)).differentiableAt (by simp)
  set f : ℝ → ℝ := fun r => nrm (D.disk (r • e))
  have hline : HasDerivAt (fun r : ℝ => r • e) e 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const e
  have hd' : HasFDerivAt D.disk (fderiv ℝ D.disk e) ((1:ℝ) • e) := by
    rw [one_smul]; exact hd.hasFDerivAt
  have hD : HasDerivAt (fun r : ℝ => D.disk (r • e)) (fderiv ℝ D.disk e e) 1 :=
    hd'.comp_hasDerivAt (1 : ℝ) hline
  have hnrm : HasDerivAt f (2 * phaseDot (D.disk e) (fderiv ℝ D.disk e e)) 1 := by
    have := (nrm_hasDerivAt_comp hD)
    simpa [f] using this
  have hconst : ∀ r ∈ Icc (0:ℝ) 1, f r = 1 := fun r hr => by
    have hmem : r • e ∈ closedUnitDisk := by
      have h1 : planeNormSq e = 1 := he
      simp only [closedUnitDisk, mem_setOf_eq, planeNormSq, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      have : (r * e 0) ^ 2 + (r * e 1) ^ 2 = r ^ 2 * (e 0 ^ 2 + e 1 ^ 2) := by ring
      rw [this, h1]; nlinarith [hr.1, hr.2]
    exact (mem_sphere_iff _).1 (D.sphere _ hmem)
  have h0 : HasDerivWithinAt f 0 (Icc 0 1) 1 :=
    (hasDerivWithinAt_const (1 : ℝ) (Icc 0 1) (1 : ℝ)).congr (fun r hr => hconst r hr)
      (hconst 1 ⟨zero_le_one, le_rfl⟩)
  have huniq := (uniqueDiffOn_Icc zero_lt_one) 1 ⟨zero_le_one, le_rfl⟩
  have := huniq.eq_deriv _ hnrm.hasDerivWithinAt h0
  linarith
lemma tube_core {e : Plane} (he : e ∈ unitCircle) : qOf e ∈ (tube D).U :=
  (tube D).core ⟨e, he, rfl⟩
lemma dg_dTm {e : Plane} (he : e ∈ unitCircle) (q : Phase) :
    fderiv ℝ (tube D).g (D.disk e) (fderiv ℝ (Tm D.disk) (qOf e) q) = q := by
  have hTm : DifferentiableAt ℝ (Tm D.disk) (qOf e) := Tm_differentiableAt (tknot D) he
  have hg : DifferentiableAt ℝ (tube D).g (Tm D.disk (qOf e)) :=
    ((tube D).smooth _ ⟨_, tube_core D he, rfl⟩).differentiableAt (by simp)
  have hev : (tube D).g ∘ Tm D.disk =ᶠ[𝓝 (qOf e)] id := by
    filter_upwards [(tube D).isOpen.mem_nhds (tube_core D he)] with q' hq'
    exact (tube D).left q' hq'
  have hc := (hg.hasFDerivAt.comp (qOf e) hTm.hasFDerivAt)
  have hid := hc.congr_of_eventuallyEq hev.symm
  have := hid.unique (hasFDerivAt_id (qOf e))
  have h2 := congrArg (fun L => L q) this
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
  rw [Tm_qOf (tknot D) he] at h2
  exact h2
lemma dTm_surj {e : Plane} (he : e ∈ unitCircle) (X : Phase) :
    ∃ q, fderiv ℝ (Tm D.disk) (qOf e) q = X := by
  have hinj := Tm_d_injective (tknot D) he
  have hsurj := LinearMap.surjective_of_injective (f := (fderiv ℝ (Tm D.disk) (qOf e) :
    Phase →ₗ[ℝ] Phase)) hinj
  exact hsurj X
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Embed
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
end Embed
namespace Rounding
noncomputable section
variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)
lemma Q_differentiableAt {e : Plane} (he : e ∈ unitCircle) : DifferentiableAt ℝ (Q D) e := by
  have hg : DifferentiableAt ℝ (tube D).g (D.disk e) := by
    have := (tube D).smooth (D.disk e) (by rw [← Tm_qOf (tknot D) he]; exact ⟨_, tube_core D he, rfl⟩)
    exact this.differentiableAt (by simp)
  exact hg.comp e ((D.smooth e (unitCircle_sub he)).differentiableAt (by simp))
lemma dQ_eq {e : Plane} (he : e ∈ unitCircle) (v : Plane) :
    fderiv ℝ (Q D) e v = fderiv ℝ (tube D).g (D.disk e) (fderiv ℝ D.disk e v) := by
  have hg : DifferentiableAt ℝ (tube D).g (D.disk e) := by
    have := (tube D).smooth (D.disk e) (by rw [← Tm_qOf (tknot D) he]; exact ⟨_, tube_core D he, rfl⟩)
    exact this.differentiableAt (by simp)
  have hD := (D.smooth e (unitCircle_sub he)).differentiableAt (by simp)
  rw [show Q D = (tube D).g ∘ D.disk from rfl, fderiv_comp e hg hD]; rfl
lemma radial_comp_zero {e : Plane} (he : e ∈ unitCircle) :
    fderiv ℝ (Q D) e e 0 * e 0 + fderiv ℝ (Q D) e e 1 * e 1 = 0 := by
  rw [dQ_eq D he]
  set X := fderiv ℝ D.disk e e
  obtain ⟨Y, hY⟩ := dTm_surj D he X
  have hgY : fderiv ℝ (tube D).g (D.disk e) X = Y := by rw [← hY, dg_dTm D he]
  rw [hgY]
  have hdec := param_decomp he Y
  set a := Y 0 * e 0 + Y 1 * e 1
  set b := -Y 0 * e 1 + Y 1 * e 0
  have hX : X = a • D.disk e + b • γd D.disk e + Y 2 • Km (D.disk e) + Y 3 • Lm (D.disk e) := by
    rw [← hY]
    conv_lhs => rw [hdec]
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      Tm_d_radial (tknot D) he, Tm_d_T (tknot D) he, Tm_d_A (tknot D) he, Tm_d_B (tknot D) he]
  have hrad := radial_tangent D he
  have hperp := γd_perp (tknot D) he
  have hn1 : phaseDot (D.disk e) (D.disk e) = 1 :=
    (mem_sphere_iff _).1 (D.sphere e (unitCircle_sub he))
  have hK := Km_perp (D.disk e)
  have hL := Lm_perp (D.disk e)
  have : phaseDot (D.disk e) X = a * phaseDot (D.disk e) (D.disk e) +
      b * phaseDot (D.disk e) (γd D.disk e) + Y 2 * phaseDot (D.disk e) (Km (D.disk e)) +
      Y 3 * phaseDot (D.disk e) (Lm (D.disk e)) := by
    rw [hX]; simp only [phaseDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hrad, hn1, hperp, hK, hL] at this
  show a = 0
  linarith
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)
lemma P_contDiffAt {e : Plane} (he : e ∈ unitCircle) : ContDiffAt ℝ ∞ (P D) e := by
  obtain ⟨L, hL⟩ := pP_linear
  have hQ : ContDiffAt ℝ ∞ (Q D) e := by
    have hg := (tube D).smooth (D.disk e)
      (by rw [← Tm_qOf (tknot D) he]; exact ⟨_, tube_core D he, rfl⟩)
    exact hg.comp e (D.smooth e (unitCircle_sub he))
  have : P D = fun u => L (Q D u) := funext fun u => hL _
  rw [this]; exact L.contDiff.contDiffAt.comp e hQ
lemma Pn_contDiffAt {e : Plane} (he : e ∈ unitCircle) : ContDiffAt ℝ ∞ (Pn D) e := by
  have hP := P_contDiffAt D he
  have hn : ContDiffAt ℝ ∞ (fun u => planeNormSq (P D u)) e :=
    planeNormSq_contDiff.contDiffAt.comp e hP
  have hpos : planeNormSq (P D e) ≠ 0 := by rw [P_circle D he, show planeNormSq e = 1 from he]; norm_num
  have hs : ContDiffAt ℝ ∞ (fun u => Real.sqrt (planeNormSq (P D u))) e := hn.sqrt hpos
  have hsne : Real.sqrt (planeNormSq (P D e)) ≠ 0 := by
    rw [P_circle D he, show planeNormSq e = 1 from he, Real.sqrt_one]; norm_num
  exact (hs.inv hsne).smul hP
lemma Φ_contDiffAt {e : Plane} (he : e ∈ unitCircle) : ContDiffAt ℝ ∞ (Φ D) e :=
  planeNormSq_contDiff.contDiffAt.smul (Pn_contDiffAt D he)
lemma dP_tangent {e : Plane} (he : e ∈ unitCircle) :
    fderiv ℝ (P D) e (circleTangent e) = circleTangent e := by
  set c : ℝ → Plane := fun t => Real.cos t • e + Real.sin t • circleTangent e
  have hc0 : c 0 = e := by simp [c]
  have hcd : HasDerivAt c (circleTangent e) 0 := by
    have h1 := (Real.hasDerivAt_cos 0).smul_const e
    have h2 := (Real.hasDerivAt_sin 0).smul_const (circleTangent e)
    exact (h1.add h2).congr_deriv (by simp)
  have hcirc : ∀ t, c t ∈ unitCircle := fun t => by
    have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := he
    show planeNormSq (c t) = 1
    simp only [planeNormSq, c, circleTangent, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have := Real.sin_sq_add_cos_sq t
    nlinarith [this, h1]
  have hPc : (fun t => P D (c t)) = c := funext fun t => P_circle D (hcirc t)
  have hd := ((P_contDiffAt D he).differentiableAt (by simp)).hasFDerivAt
  rw [← hc0] at hd
  have h := hd.comp_hasDerivAt (0 : ℝ) hcd
  have h' : HasDerivAt (fun t => P D (c t)) (circleTangent e) 0 := by rw [hPc]; exact hcd
  have := h.unique h'
  rw [hc0] at this
  exact this
lemma dP_radial {e : Plane} (he : e ∈ unitCircle) :
    fderiv ℝ (P D) e e 0 * e 0 + fderiv ℝ (P D) e e 1 * e 1 = 0 := by
  obtain ⟨L, hL⟩ := pP_linear
  have hQ := Q_differentiableAt D he
  have hP : P D = fun u => L (Q D u) := funext fun u => hL _
  have hd : fderiv ℝ (P D) e e = L (fderiv ℝ (Q D) e e) := by
    rw [hP, show (fun u => L (Q D u)) = L ∘ Q D from rfl, fderiv_comp e L.differentiableAt hQ]
    simp
  rw [hd, ← hL]
  have := radial_comp_zero D he
  simpa [pP] using this
lemma dP_perp {e : Plane} (he : e ∈ unitCircle) (v : Plane) :
    e 0 * fderiv ℝ (P D) e v 0 + e 1 * fderiv ℝ (P D) e v 1 = 0 := by
  have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := he
  have hv : v = (v 0 * e 0 + v 1 * e 1) • e + (-v 0 * e 1 + v 1 * e 0) • circleTangent e := by
    ext i; fin_cases i
    · simp [circleTangent]; linear_combination (-v 0) * h1
    · simp [circleTangent]; linear_combination (-v 1) * h1
  rw [hv, map_add, map_smul, map_smul, dP_tangent D he]
  have hr := dP_radial D he
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, circleTangent, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  linear_combination (v 0 * e 0 + v 1 * e 1) * hr
lemma dPn_eq {e : Plane} (he : e ∈ unitCircle) : fderiv ℝ (Pn D) e = fderiv ℝ (P D) e := by
  have hP := ((P_contDiffAt D he).differentiableAt (by simp)).hasFDerivAt
  have hn : HasFDerivAt (fun u => planeNormSq (P D u))
      ((fderiv ℝ planeNormSq (P D e)).comp (fderiv ℝ (P D) e)) e :=
    (((planeNormSq_contDiff.differentiable (by simp)) (P D e)).hasFDerivAt).comp e hP
  have hpos : planeNormSq (P D e) = 1 := by rw [P_circle D he]; exact he
  have hsq : HasFDerivAt (fun u => Real.sqrt (planeNormSq (P D u)))
      ((1 / (2 * Real.sqrt (planeNormSq (P D e)))) •
        (fderiv ℝ planeNormSq (P D e)).comp (fderiv ℝ (P D) e)) e :=
    hn.sqrt (by rw [hpos]; norm_num)
  have hne : Real.sqrt (planeNormSq (P D e)) ≠ 0 := by rw [hpos, Real.sqrt_one]; norm_num
  have hs := (hasFDerivAt_inv hne).comp e hsq
  have h' : HasFDerivAt (Pn D) _ e := hs.smul hP
  rw [h'.fderiv]
  ext1 v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, hpos, Real.sqrt_one,
    inv_one, one_smul, fderiv_planeNormSq_apply, P_circle D he]
  have hperp := dP_perp D he v
  rw [show 2 * (e 0 * fderiv ℝ (P D) e v 0 + e 1 * fderiv ℝ (P D) e v 1) = 0 by rw [hperp]; ring]
  simp only [mul_zero, smul_zero, add_zero, neg_zero, zero_smul, ContinuousLinearMap.zero_apply,
    map_zero]
  have hsq1 : Real.sqrt (planeNormSq (P D e)) = 1 := by rw [hpos, Real.sqrt_one]
  simp only [Function.comp_apply, hsq1, inv_one, one_smul]
lemma circleTangent_decomp {e : Plane} (he : e ∈ unitCircle) (v : Plane) :
    v = (v 0 * e 0 + v 1 * e 1) • e + (-v 0 * e 1 + v 1 * e 0) • circleTangent e := by
  have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := he
  ext i; fin_cases i
  · simp [circleTangent]; linear_combination (-v 0) * h1
  · simp [circleTangent]; linear_combination (-v 1) * h1
lemma dΦ_injective {e : Plane} (he : e ∈ unitCircle) : Function.Injective (fderiv ℝ (Φ D) e) := by
  have hs : HasFDerivAt planeNormSq (fderiv ℝ planeNormSq e) e :=
    ((planeNormSq_contDiff.differentiable (by simp)) e).hasFDerivAt
  have hPd := ((Pn_contDiffAt D he).differentiableAt (by simp)).hasFDerivAt
  have hΦ' : fderiv ℝ (Φ D) e = planeNormSq e • fderiv ℝ (Pn D) e +
      (fderiv ℝ planeNormSq e).smulRight (Pn D e) := (hs.smul hPd).fderiv
  have hΦ : fderiv ℝ (Φ D) e = planeNormSq e • fderiv ℝ (P D) e +
      (fderiv ℝ planeNormSq e).smulRight (P D e) := by
    rw [hΦ', dPn_eq D he, Pn_circle D he, P_circle D he]
  rw [hΦ, injective_iff_map_eq_zero]
  intro v hv
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, show planeNormSq e = 1 from he, one_smul,
    fderiv_planeNormSq_apply, P_circle D he] at hv
  set α := v 0 * e 0 + v 1 * e 1
  set β := -v 0 * e 1 + v 1 * e 0
  have hv' := circleTangent_decomp he v
  rw [hv', map_add, map_smul, map_smul, dP_tangent D he] at hv
  set w := fderiv ℝ (P D) e e
  have hw : w 0 * e 0 + w 1 * e 1 = 0 := dP_radial D he
  have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := he
  have hv0 := congrFun hv 0
  have hv1 := congrFun hv 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, circleTangent,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hv0 hv1
  have hα : α = 0 := by
    have key : α * (w 0 * e 0 + w 1 * e 1) + 2 * α * (e 0 ^ 2 + e 1 ^ 2) ^ 2 = 0 := by
      simp only [α]; linear_combination e 0 * hv0 + e 1 * hv1
    rw [hw, h1] at key; linarith
  have hβ : β = 0 := by
    have key : α * (-e 1 * w 0 + e 0 * w 1) + β * (e 0 ^ 2 + e 1 ^ 2) = 0 := by
      simp only [α, β]; linear_combination (-e 1) * hv0 + e 0 * hv1
    rw [hα, h1] at key; linarith
  rw [hv']
  have e1 : v 0 * e 0 + v 1 * e 1 = 0 := hα
  have e2 : -v 0 * e 1 + v 1 * e 0 = 0 := hβ
  rw [e1, e2, zero_smul, zero_smul, add_zero]
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} (C : Collar D)
lemma Collar.inv_contDiffAt {e : Plane} (he : e ∈ unitCircle) : ContDiffAt ℝ ∞ C.inv e := by
  have hu : e ∈ C.U := C.circle he
  have h2 := dΦ_injective D he
  set L : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ (Φ D) e : Plane →ₗ[ℝ] Plane) h2).toContinuousLinearEquiv
  have hL : (L : Plane →L[ℝ] Plane) = fderiv ℝ (Φ D) e := ContinuousLinearMap.ext fun v => rfl
  have hd : HasFDerivAt (Φ D) (L : Plane →L[ℝ] Plane) e := by
    rw [hL]; exact ((Φ_contDiffAt D he).differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set H := (Φ_contDiffAt D he).toOpenPartialHomeomorph (Φ D) hd hn
  have hes : e ∈ H.source := (Φ_contDiffAt D he).mem_toOpenPartialHomeomorph_source hd hn
  have hsm := (Φ_contDiffAt D he).to_localInverse hd hn
  have hHe : (H : Plane → Plane) = Φ D := (Φ_contDiffAt D he).toOpenPartialHomeomorph_coe hd hn
  have hev : C.inv =ᶠ[𝓝 (Φ D e)] H.symm := by
    have hnb : H '' (C.U ∩ H.source) ∈ 𝓝 (H e) :=
      (H.isOpen_image_of_subset_source (C.isOpen.inter H.open_source) inter_subset_right).mem_nhds
        ⟨e, ⟨hu, hes⟩, rfl⟩
    rw [hHe] at hnb
    filter_upwards [hnb] with z hz
    obtain ⟨v, hv, rfl⟩ := hz
    have : H.symm (H v) = v := H.left_inv hv.2
    rw [hHe] at this
    rw [this]
    exact C.inv_Φ hv.1
  rw [Φ_circle D he] at hev hsm
  exact hsm.congr_of_eventuallyEq hev
lemma N_contDiffAt {e : Plane} (he : e ∈ unitCircle) : ContDiffAt ℝ ∞ (N D) e := by
  have hQ : ContDiffAt ℝ ∞ (Q D) e := by
    have hg := (tube D).smooth (D.disk e)
      (by rw [← Tm_qOf (tknot D) he]; exact ⟨_, tube_core D he, rfl⟩)
    exact hg.comp e (D.smooth e (unitCircle_sub he))
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiff_apply ℝ ℝ (2 : Fin 4)).contDiffAt.comp e hQ
  · exact (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.comp e hQ
lemma Collar.F_contDiffAt {e : Plane} (he : e ∈ unitCircle) : ContDiffAt ℝ ∞ C.F e := by
  have h := N_contDiffAt (D := D) he
  rw [← C.inv_circle he] at h
  exact h.comp e (C.inv_contDiffAt he)
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} (C : Collar D)
lemma dΦ_apply {e : Plane} (he : e ∈ unitCircle) (v : Plane) :
    fderiv ℝ (Φ D) e v = fderiv ℝ (P D) e v + (2 * (e 0 * v 0 + e 1 * v 1)) • e := by
  have hs : HasFDerivAt planeNormSq (fderiv ℝ planeNormSq e) e :=
    ((planeNormSq_contDiff.differentiable (by simp)) e).hasFDerivAt
  have hPd := ((Pn_contDiffAt D he).differentiableAt (by simp)).hasFDerivAt
  have hΦ : fderiv ℝ (Φ D) e = planeNormSq e • fderiv ℝ (Pn D) e +
      (fderiv ℝ planeNormSq e).smulRight (Pn D e) := (hs.smul hPd).fderiv
  rw [hΦ, dPn_eq D he, Pn_circle D he]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, show planeNormSq e = 1 from he, one_smul,
    fderiv_planeNormSq_apply]
lemma dtangent_zero {f : Plane → Plane} {e : Plane} (he : e ∈ unitCircle)
    (hf : DifferentiableAt ℝ f e) (h0 : ∀ x ∈ unitCircle, f x = 0) :
    fderiv ℝ f e (circleTangent e) = 0 := by
  set c : ℝ → Plane := fun t => Real.cos t • e + Real.sin t • circleTangent e
  have hc0 : c 0 = e := by simp [c]
  have hcd : HasDerivAt c (circleTangent e) 0 := by
    have h1 := (Real.hasDerivAt_cos 0).smul_const e
    have h2 := (Real.hasDerivAt_sin 0).smul_const (circleTangent e)
    exact (h1.add h2).congr_deriv (by simp)
  have hcirc : ∀ t, c t ∈ unitCircle := fun t => by
    have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := he
    show planeNormSq (c t) = 1
    simp only [planeNormSq, c, circleTangent, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have := Real.sin_sq_add_cos_sq t
    nlinarith [this, h1]
  have hfc : (fun t => f (c t)) = fun _ => 0 := funext fun t => h0 _ (hcirc t)
  have hd := hf.hasFDerivAt
  rw [← hc0] at hd
  have h := hd.comp_hasDerivAt (0 : ℝ) hcd
  have h' : HasDerivAt (fun t => f (c t)) 0 0 := by rw [hfc]; exact hasDerivAt_const _ _
  have := h.unique h'
  rw [hc0] at this
  exact this
lemma dN_tangent {e : Plane} (he : e ∈ unitCircle) : fderiv ℝ (N D) e (circleTangent e) = 0 :=
  dtangent_zero he ((N_contDiffAt he).differentiableAt (by simp)) fun x hx => N_circle D hx
lemma dN_radial {e : Plane} (he : e ∈ unitCircle) : fderiv ℝ (N D) e e = -wdir D e := by
  have hQ := Q_differentiableAt D he
  have hN : N D = fun u => ![Q D u 2, Q D u 3] := rfl
  have hd : HasFDerivAt (N D)
      ((ContinuousLinearMap.pi fun i : Fin 2 =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (![2, 3] i))).comp
        (fderiv ℝ (Q D) e)) e := by
    have hL : HasFDerivAt (fun q : Phase => ![q 2, q 3])
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (![2, 3] i))) (Q D e) := by
      have : (fun q : Phase => ![q 2, q 3]) = ContinuousLinearMap.pi fun i : Fin 2 =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (![2, 3] i)) := by
        ext q i; fin_cases i <;> simp
      rw [this]; exact ContinuousLinearMap.hasFDerivAt _
    exact hL.comp e hQ.hasFDerivAt
  rw [hd.fderiv]
  ext i; fin_cases i <;> simp [wdir, dQ_eq D he]
lemma dinv_radial {e : Plane} (he : e ∈ unitCircle) :
    (fderiv ℝ C.inv e e) 0 * e 0 + (fderiv ℝ C.inv e e) 1 * e 1 = 1 / 2 := by
  have hinv := (C.inv_contDiffAt he).differentiableAt (n := ∞) (by simp)
  have hΦ := (Φ_contDiffAt D he).differentiableAt (n := ∞) (by simp)
  have hev : Φ D ∘ C.inv =ᶠ[𝓝 e] id := by
    have hnb : Φ D '' C.U ∈ 𝓝 e := C.openImg.mem_nhds ⟨e, C.circle he, Φ_circle D he⟩
    filter_upwards [hnb] with z hz using (C.inv_spec hz).2
  have hc : HasFDerivAt (Φ D ∘ C.inv) ((fderiv ℝ (Φ D) e).comp (fderiv ℝ C.inv e)) e := by
    have h0 : HasFDerivAt (Φ D) (fderiv ℝ (Φ D) e) (C.inv e) := by
      rw [C.inv_circle he]; exact hΦ.hasFDerivAt
    exact h0.comp e hinv.hasFDerivAt
  have hid := (hc.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id e)
  have h2 := congrArg (fun L => L e) hid
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
  set v := fderiv ℝ C.inv e e
  rw [dΦ_apply he] at h2
  have hperp := dP_perp D he v
  have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := he
  have h20 := congrFun h2 0
  have h21 := congrFun h2 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h20 h21
  have : 2 * (e 0 * v 0 + e 1 * v 1) * (e 0 ^ 2 + e 1 ^ 2) = 1 := by
    linear_combination e 0 * h20 + e 1 * h21 - hperp + h1
  rw [h1] at this; linarith
theorem dF_radial {e : Plane} (he : e ∈ unitCircle) : fderiv ℝ C.F e e = -(1 / 2 : ℝ) • wdir D e := by
  have hinv := (C.inv_contDiffAt he).differentiableAt (n := ∞) (by simp)
  have hN := (N_contDiffAt (D := D) he).differentiableAt (n := ∞) (by simp)
  have hc : fderiv ℝ C.F e = (fderiv ℝ (N D) e).comp (fderiv ℝ C.inv e) := by
    have h0 : HasFDerivAt (N D) (fderiv ℝ (N D) e) (C.inv e) := by
      rw [C.inv_circle he]; exact hN.hasFDerivAt
    exact (h0.comp e hinv.hasFDerivAt).fderiv
  rw [hc, ContinuousLinearMap.comp_apply]
  set v := fderiv ℝ C.inv e e
  have hdec := circleTangent_decomp he v
  rw [hdec, map_add, map_smul, map_smul, dN_tangent he, dN_radial he, smul_zero, add_zero,
    dinv_radial C he]
  ext i; simp; try ring
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal
namespace Rounding
noncomputable section
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} (C : Collar D)
lemma planeNormSq_le_two_sq_norm (a : Plane) : planeNormSq a ≤ 2 * ‖a‖ ^ 2 := by
  have h0 : |a 0| ≤ ‖a‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm a 0
  have h1 : |a 1| ≤ ‖a‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm a 1
  simp only [planeNormSq]
  nlinarith [sq_abs (a 0), sq_abs (a 1), abs_nonneg (a 0), abs_nonneg (a 1)]
lemma wdir_eq {x : Plane} (hx : x ∈ unitCircle) : wdir D x = (-2 : ℝ) • fderiv ℝ C.F x x := by
  rw [dF_radial C hx, smul_smul]; norm_num
include C in
lemma wdir_continuousOn : ContinuousOn (wdir D) unitCircle := by
  have h : ContinuousOn (fun x => (-2 : ℝ) • fderiv ℝ C.F x x) unitCircle := fun x hx => by
    have hc : ContinuousAt (fderiv ℝ C.F) x :=
      ((C.F_contDiffAt hx).fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : ContinuousAt (fun x => fderiv ℝ C.F x x) x := hc.clm_apply continuousAt_id
    exact (h2.const_smul (-2 : ℝ)).continuousWithinAt
  exact h.congr fun x hx => wdir_eq C hx
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric
open scoped ContDiff NNReal ComplexConjugate Real
namespace Rounding
noncomputable section
open BirkhoffGlobalSection.Rounding.CollarData (cz)
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}
namespace CollarData
variable (T : CollarData C)
end CollarData
namespace RoundSetup
variable (S : RoundSetup C)
end RoundSetup
lemma lam_self (y : Phase) : phaseRadialContact y y = 0 := by
  simp only [phaseRadialContact, phaseSymplecticForm]; ring
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric
open scoped ContDiff NNReal ComplexConjugate Real
namespace Rounding
noncomputable section
open BirkhoffGlobalSection.Rounding.CollarData (cz)
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}
namespace CollarData
variable (T : CollarData C)
variable {T}
lemma nmap_proj {Z : Zones} {x n : Plane} (h : planeNormSq n ≤ Z.σb / 2) :
    T.nmap Z x n = T.ρc Z.σr x n • T.τP Z.σr x := by
  have h1 : cut (Z.σb / 2) Z.σb (planeNormSq n) = 1 := cut_one (by linarith [Z.h0]) h
  have h2 : planeNormSq n ≤ Z.σ₁ := by linarith [Z.h0, Z.h1]
  have e : T.nmapC Z x n = ((T.ρc Z.σr x n : ℝ) : ℂ) * T.τS Z.σr x := by
    simp only [nmapC, h1, Complex.ofReal_one, one_mul, sub_sub_cancel]
    rw [rotM_of_le h2]; rfl
  rw [nmap, e, τP, ← Complex.real_smul, map_smul]
end CollarData
namespace RoundSetup
variable {S : RoundSetup C}
theorem rounded_eq_rib (p : Params S) {u : Plane} (hu : u ∈ closedUnitDisk)
    (hu1 : 1 - S.δ < planeNormSq u) (hσ : planeNormSq (N D u) ≤ p.s / 8) :
    (rounded p).disk u = S.rib p.σr (P D u) (S.ρc p.σr (P D u) (N D u)) := by
  have hu' : planeNormSq u ∈ Icc (1 - S.δ) 1 := ⟨hu1.le, hu⟩
  show S.disk' p.Z u = _
  rw [S.disk'_of_collar hu1, ← mkq_eta (S.Rq p.Z (Q D u)), CollarData.pP_Rq,
    CollarData.nP_Rq]
  show Tm D.disk (mkq (P D u) (S.nmap p.Z (P D u) (N D u))) = _
  have h : planeNormSq (N D u) ≤ p.Z.σb / 2 := by
    show planeNormSq (N D u) ≤ p.s / 4 / 2
    linarith
  rw [CollarData.nmap_proj h]
  rfl
lemma ρc_eq {x : Plane} (hx : x ∈ unitCircle) (σr r : ℝ) :
    S.ρc σr x (C.F (r • x)) = S.hs σr x r / ‖S.cb σr x‖ := by
  rw [CollarData.ρc, S.τS_eq hx, CollarData.ΓS_circle hx]
  set θ := S.Γ σr x / 2
  set c := S.cb σr x
  set ζ := cz (C.F (r • x))
  have e : Complex.exp ((θ : ℂ) * Complex.I) * ζ *
      conj (c / (‖c‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (ζ * conj c) / (‖c‖ : ℂ) *
        (Complex.exp ((θ : ℂ) * Complex.I) * conj (Complex.exp ((θ : ℂ) * Complex.I))) := by
    simp only [map_mul, map_div₀, Complex.conj_ofReal]; ring
  rw [e, exp_mul_conj_exp, mul_one, Complex.div_ofReal_re]
  rfl
end RoundSetup
end
end Rounding
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric
open scoped ContDiff NNReal Real
namespace Twist
noncomputable section
open Rounding
lemma lam_smul_left (a : ℝ) (y v : Phase) :
    phaseRadialContact (a • y) v = a * phaseRadialContact y v := by
  simp only [phaseRadialContact, phaseSymplecticForm, Pi.smul_apply, smul_eq_mul]; ring
lemma nrm_pos_of_ne {y : Phase} (hy : nrm y ≠ 0) : 0 < nrm y :=
  lt_of_le_of_ne (nrm_nonneg y) (Ne.symm hy)
lemma lam_ν_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Phase} {b : E}
    (hg : DifferentiableAt ℝ g b) (hn : nrm (g b) ≠ 0) (v : E) :
    phaseRadialContact (ν (g b)) (fderiv ℝ (fun x => ν (g x)) b v) =
      phaseRadialContact (g b) (fderiv ℝ g b v) / nrm (g b) := by
  have hpos := nrm_pos_of_ne hn
  set s : E → ℝ := fun x => (Real.sqrt (nrm (g x)))⁻¹
  have hnrm : DifferentiableAt ℝ (fun x => nrm (g x)) b := by
    have : Differentiable ℝ nrm := by unfold nrm phaseDot; fun_prop
    exact (this _).comp b hg
  have hsqrt : DifferentiableAt ℝ (fun x => Real.sqrt (nrm (g x))) b := hnrm.sqrt hn
  have hs : DifferentiableAt ℝ s b := hsqrt.inv (Real.sqrt_pos.2 hpos).ne'
  have hfun : (fun x => ν (g x)) = fun x => s x • g x := rfl
  have hd : fderiv ℝ (fun x => ν (g x)) b v = s b • fderiv ℝ g b v + (fderiv ℝ s b v) • g b := by
    have H := hs.hasFDerivAt.smul hg.hasFDerivAt
    rw [hfun, show (fun x => s x • g x) = s • g from rfl, H.fderiv]
    simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply]
  rw [hd]
  show phaseRadialContact (s b • g b) _ = _
  rw [lam_smul_left, lam_add, lam_smul, lam_smul, Rounding.lam_self, mul_zero, add_zero]
  have hs2 : s b * s b = (nrm (g b))⁻¹ := by
    simp only [s]
    rw [← mul_inv, Real.mul_self_sqrt (nrm_nonneg _)]
  rw [← mul_assoc, hs2, inv_mul_eq_div]
def gq (b : Plane) (t : ℝ) : Phase := ![b 0, 1, b 1, t]
def Pg (h : Plane → ℝ) (b : Plane) : Phase := ν (gq b (h b))
lemma nrm_gq (b : Plane) (t : ℝ) : nrm (gq b t) = planeNormSq b + 1 + t ^ 2 := by
  simp [nrm, phaseDot, gq, planeNormSq]; ring
lemma nrm_gq_pos (b : Plane) (t : ℝ) : 0 < nrm (gq b t) := by
  rw [nrm_gq]; have := Rounding.planeNormSq_nonneg b; positivity
def gL : Plane →L[ℝ] Phase :=
  ⟨⟨⟨fun b => ![b 0, 0, b 1, 0], fun a b => by ext i; fin_cases i <;> simp⟩,
    fun c a => by ext i; fin_cases i <;> simp⟩, by fun_prop⟩
lemma gL_apply (b : Plane) : gL b = ![b 0, 0, b 1, 0] := rfl
lemma gq_hasFDerivAt {h : Plane → ℝ} {b : Plane} (hh : DifferentiableAt ℝ h b) :
    HasFDerivAt (fun x => gq x (h x)) (gL + (fderiv ℝ h b).smulRight (![0, 0, 0, 1] : Phase)) b := by
  have e : (fun x => gq x (h x)) = fun x => gL x + h x • (![0, 0, 0, 1] : Phase) + ![0, 1, 0, 0] := by
    funext x; ext i; fin_cases i <;> simp [gq, gL_apply]
  rw [e]
  have h2 : HasFDerivAt (fun x => h x • (![0, 0, 0, 1] : Phase))
      ((fderiv ℝ h b).smulRight (![0, 0, 0, 1] : Phase)) b :=
    hh.hasFDerivAt.smul_const _
  exact (gL.hasFDerivAt.add h2).add_const _
lemma gq_fderiv_apply {h : Plane → ℝ} {b : Plane} (hh : DifferentiableAt ℝ h b) (v : Plane) :
    fderiv ℝ (fun x => gq x (h x)) b v = ![v 0, 0, v 1, fderiv ℝ h b v] := by
  rw [(gq_hasFDerivAt hh).fderiv]
  ext i; fin_cases i <;> simp [gL_apply]
theorem lam_Pg {h : Plane → ℝ} {b : Plane} (hh : DifferentiableAt ℝ h b) (v : Plane) :
    phaseRadialContact (Pg h b) (fderiv ℝ (Pg h) b v) =
      -(b 0 * v 1 - b 1 * v 0 + fderiv ℝ h b v) / (2 * nrm (gq b (h b))) := by
  have hg : DifferentiableAt ℝ (fun x => gq x (h x)) b := (gq_hasFDerivAt hh).differentiableAt
  have := lam_ν_comp hg (nrm_gq_pos b (h b)).ne' v
  rw [show Pg h = fun x => ν (gq x (h x)) from rfl, this, gq_fderiv_apply hh]
  simp only [phaseRadialContact, phaseSymplecticForm, gq]
  simp
  field_simp
theorem diskChar_Pg {h : Plane → ℝ} {b : Plane} (hh : DifferentiableAt ℝ h b) :
    diskCharacteristic (Pg h) b =
      (-(1 / (2 * nrm (gq b (h b))))) •
        ![b 0 + fderiv ℝ h b (planeCoordinateVector 1),
          b 1 - fderiv ℝ h b (planeCoordinateVector 0)] := by
  have h1 := lam_Pg hh (planeCoordinateVector 1)
  have h0 := lam_Pg hh (planeCoordinateVector 0)
  have hn := (nrm_gq_pos b (h b)).ne'
  ext i; fin_cases i
  · show phaseRadialContact (Pg h b) (fderiv ℝ (Pg h) b (planeCoordinateVector 1)) = _
    rw [h1]; simp [planeCoordinateVector]; field_simp; ring
  · show -phaseRadialContact (Pg h b) (fderiv ℝ (Pg h) b (planeCoordinateVector 0)) = _
    rw [h0]; simp [planeCoordinateVector]; field_simp; ring
def Jp (b : Plane) : Plane := ![-b 1, b 0]
lemma pdot_diskChar (f : Plane → Phase) (b : Plane) :
    pdot (diskCharacteristic f b) b = phaseRadialContact (f b) (fderiv ℝ f b (Jp b)) := by
  have hJ : Jp b = (-b 1) • planeCoordinateVector 0 + b 0 • planeCoordinateVector 1 := by
    ext i; fin_cases i <;> simp [Jp, planeCoordinateVector]
  rw [hJ, map_add, map_smul, map_smul, lam_add, lam_smul, lam_smul]
  simp [pdot, diskCharacteristic]; ring
end
end Twist
end
section
open BirkhoffGlobalSection Set Filter Topology MeasureTheory
open scoped ContDiff Real
namespace Twist
noncomputable section
def stp (a x : ℝ) : ℝ := Real.smoothTransition (x - a)
lemma stp_contDiff (a : ℝ) : ContDiff ℝ ∞ (stp a) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)
lemma stp_nonneg (a x : ℝ) : 0 ≤ stp a x := Real.smoothTransition.nonneg _
lemma stp_le_one (a x : ℝ) : stp a x ≤ 1 := Real.smoothTransition.le_one _
lemma stp_zero {a x : ℝ} (h : x ≤ a) : stp a x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma stp_one {a x : ℝ} (h : a + 1 ≤ x) : stp a x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
def σ₁ (x : ℝ) : ℝ := stp 2 x
def σ₂ (L x : ℝ) : ℝ := stp 3 x * stp 0 (L - x)
lemma σ₁_contDiff : ContDiff ℝ ∞ σ₁ := stp_contDiff 2
lemma σ₂_contDiff (L : ℝ) : ContDiff ℝ ∞ (σ₂ L) :=
  (stp_contDiff 3).mul ((stp_contDiff 0).comp (contDiff_const.sub contDiff_id))
lemma σ₂_nonneg (L x : ℝ) : 0 ≤ σ₂ L x := mul_nonneg (stp_nonneg _ _) (stp_nonneg _ _)
lemma σ₂_le_one (L x : ℝ) : σ₂ L x ≤ 1 :=
  mul_le_one₀ (stp_le_one _ _) (stp_nonneg _ _) (stp_le_one _ _)
lemma σ₂_zero_left {L x : ℝ} (h : x ≤ 3) : σ₂ L x = 0 := by simp [σ₂, stp_zero h]
lemma σ₂_zero_right {L x : ℝ} (h : L ≤ x) : σ₂ L x = 0 := by
  simp [σ₂, stp_zero (show L - x ≤ 0 by linarith)]
lemma σ₂_one {L x : ℝ} (h1 : 4 ≤ x) (h2 : x ≤ L - 1) : σ₂ L x = 1 := by
  simp [σ₂, stp_one (show (3 : ℝ) + 1 ≤ x by linarith), stp_one (show (0 : ℝ) + 1 ≤ L - x by linarith)]
lemma intInt {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b
lemma integral_two_mul_id (a b : ℝ) : ∫ t in a..b, 2 * t = b ^ 2 - a ^ 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]; ring
lemma defect_le {L : ℝ} (hL : 3 ≤ L) : ∫ t in (0 : ℝ)..L, 2 * t * (1 - σ₁ t) ≤ 9 := by
  have hc : Continuous fun t => 2 * t * (1 - σ₁ t) := by
    have := σ₁_contDiff.continuous; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (intInt hc 0 3) (intInt hc 3 L)]
  have h2 : ∫ t in (3 : ℝ)..L, 2 * t * (1 - σ₁ t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      rw [uIcc_of_le hL] at ht
      simp [σ₁, stp_one (show (2 : ℝ) + 1 ≤ t by linarith [ht.1])]
  rw [h2, add_zero]
  calc ∫ t in (0 : ℝ)..3, 2 * t * (1 - σ₁ t) ≤ ∫ t in (0 : ℝ)..3, 2 * t := by
        refine intervalIntegral.integral_mono_on (by norm_num) (intInt hc 0 3)
          (intInt (by fun_prop) 0 3) fun t ht => ?_
        have := σ₁_contDiff.continuous
        have h0 : 0 ≤ σ₁ t := stp_nonneg _ _
        nlinarith [ht.1]
    _ = 9 := by rw [integral_two_mul_id]; norm_num
lemma defect_nonneg {L : ℝ} (hL : 0 ≤ L) : 0 ≤ ∫ t in (0 : ℝ)..L, 2 * t * (1 - σ₁ t) := by
  refine intervalIntegral.integral_nonneg hL fun t ht => ?_
  have := stp_le_one 2 t
  have h1 : 0 ≤ 1 - σ₁ t := by simp [σ₁]; linarith
  nlinarith [ht.1]
lemma bump_ge {L : ℝ} (hL : 6 ≤ L) : (L - 1) ^ 2 - 16 ≤ ∫ t in (0 : ℝ)..L, 2 * t * σ₂ L t := by
  have hc : Continuous fun t => 2 * t * σ₂ L t := by
    have := (σ₂_contDiff L).continuous; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (intInt hc 0 4) (intInt hc 4 L),
    ← intervalIntegral.integral_add_adjacent_intervals (intInt hc 4 (L - 1)) (intInt hc (L - 1) L)]
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..4, 2 * t * σ₂ L t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht => by
      have := σ₂_nonneg L t; nlinarith [ht.1]
  have h3 : 0 ≤ ∫ t in (L - 1)..L, 2 * t * σ₂ L t :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht => by
      have := σ₂_nonneg L t; nlinarith [ht.1]
  have h2 : ∫ t in (4 : ℝ)..(L - 1), 2 * t * σ₂ L t = (L - 1) ^ 2 - 16 := by
    rw [intervalIntegral.integral_congr (g := fun t => 2 * t)]
    · rw [integral_two_mul_id]; norm_num
    · intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      simp [σ₂_one ht.1 ht.2]
  linarith
def cL (L : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..L, 2 * t * (1 - σ₁ t)) / ∫ t in (0 : ℝ)..L, 2 * t * σ₂ L t
lemma cL_nonneg {L : ℝ} (hL : 6 ≤ L) : 0 ≤ cL L := by
  have hb := bump_ge hL
  have hpos : 0 < (L - 1) ^ 2 - 16 := by nlinarith [hL]
  exact div_nonneg (defect_nonneg (by linarith)) (by linarith)
lemma cL_le {L : ℝ} (hL : 6 ≤ L) : cL L ≤ 9 / ((L - 1) ^ 2 - 16) := by
  have hb := bump_ge hL
  have hpos : 0 < (L - 1) ^ 2 - 16 := by nlinarith [hL]
  have hd := defect_le (show 3 ≤ L by linarith)
  have hd0 := defect_nonneg (show 0 ≤ L by linarith)
  unfold cL
  calc _ ≤ 9 / ∫ t in (0 : ℝ)..L, 2 * t * σ₂ L t :=
        div_le_div_of_nonneg_right hd (by linarith)
    _ ≤ 9 / ((L - 1) ^ 2 - 16) := div_le_div_of_nonneg_left (by norm_num) hpos hb
def Sp (L x : ℝ) : ℝ := σ₁ x + cL L * σ₂ L x
lemma Sp_contDiff (L : ℝ) : ContDiff ℝ ∞ (Sp L) :=
  σ₁_contDiff.add (contDiff_const.mul (σ₂_contDiff L))
lemma Sp_zero {L x : ℝ} (h : x ≤ 2) : Sp L x = 0 := by
  simp [Sp, σ₁, stp_zero h, σ₂_zero_left (show x ≤ 3 by linarith)]
lemma Sp_one {L x : ℝ} (hL : 3 ≤ L) (h : L ≤ x) : Sp L x = 1 := by
  simp [Sp, σ₁, stp_one (show (2 : ℝ) + 1 ≤ x by linarith), σ₂_zero_right h]
lemma Sp_nonneg {L : ℝ} (hL : 6 ≤ L) (x : ℝ) : 0 ≤ Sp L x :=
  add_nonneg (stp_nonneg _ _) (mul_nonneg (cL_nonneg hL) (σ₂_nonneg _ _))
lemma Sp_le {L : ℝ} (hL : 6 ≤ L) (x : ℝ) : Sp L x ≤ 1 + cL L := by
  have := stp_le_one 2 x
  have := σ₂_le_one L x
  have := cL_nonneg hL
  unfold Sp σ₁; nlinarith
def Qp (L x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, 2 * t * Sp L t
lemma Sp_cont (L : ℝ) : Continuous fun t => 2 * t * Sp L t := by
  have := (Sp_contDiff L).continuous; fun_prop
lemma Qp_hasDerivAt (L x : ℝ) : HasDerivAt (Qp L) (2 * x * Sp L x) x :=
  intervalIntegral.integral_hasDerivAt_right (intInt (Sp_cont L) 0 x)
    (Sp_cont L).aestronglyMeasurable.stronglyMeasurableAtFilter (Sp_cont L).continuousAt
lemma Qp_contDiff (L : ℝ) : ContDiff ℝ ∞ (Qp L) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (Qp_hasDerivAt L x).differentiableAt, ?_⟩
  have : deriv (Qp L) = fun x => 2 * x * Sp L x := funext fun x => (Qp_hasDerivAt L x).deriv
  rw [this]
  exact (contDiff_const.mul contDiff_id).mul (Sp_contDiff L)
lemma Qp_L {L : ℝ} (hL : 6 ≤ L) : Qp L L = L ^ 2 := by
  have hb := bump_ge hL
  have hpos : 0 < (L - 1) ^ 2 - 16 := by nlinarith [hL]
  have hB : (∫ t in (0 : ℝ)..L, 2 * t * σ₂ L t) ≠ 0 := by linarith
  have h1 : Continuous fun t => 2 * t * σ₁ t := by have := σ₁_contDiff.continuous; fun_prop
  have h2 : Continuous fun t => 2 * t * σ₂ L t := by have := (σ₂_contDiff L).continuous; fun_prop
  have e : (fun t => 2 * t * Sp L t) = fun t => 2 * t * σ₁ t + cL L * (2 * t * σ₂ L t) := by
    funext t; simp [Sp]; ring
  have hdef : (∫ t in (0 : ℝ)..L, 2 * t * σ₁ t) =
      L ^ 2 - ∫ t in (0 : ℝ)..L, 2 * t * (1 - σ₁ t) := by
    have e2 : (fun t => 2 * t * (1 - σ₁ t)) = fun t => 2 * t - 2 * t * σ₁ t := by
      funext t; ring
    rw [e2, intervalIntegral.integral_sub (intInt (by fun_prop) 0 L) (intInt h1 0 L),
      integral_two_mul_id]
    ring
  unfold Qp
  rw [e, intervalIntegral.integral_add (intInt h1 0 L) (intInt (by fun_prop) 0 L),
    intervalIntegral.integral_const_mul, hdef, cL]
  field_simp
  ring
lemma Qp_zero_of_le {L x : ℝ} (h : x ≤ 2) : Qp L x = 0 := by
  unfold Qp
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro t ht
    have : t ≤ 2 := by
      rcases le_total 0 x with h0 | h0
      · rw [uIcc_of_le h0] at ht; linarith [ht.2]
      · rw [uIcc_of_ge h0] at ht; linarith [ht.2]
    simp [Sp_zero this]
lemma Qp_of_ge {L x : ℝ} (hL : 6 ≤ L) (h : L ≤ x) : Qp L x = x ^ 2 := by
  have hc := Sp_cont L
  unfold Qp
  rw [← intervalIntegral.integral_add_adjacent_intervals (intInt hc 0 L) (intInt hc L x)]
  have : ∫ t in L..x, 2 * t * Sp L t = x ^ 2 - L ^ 2 := by
    rw [intervalIntegral.integral_congr (g := fun t => 2 * t)]
    · exact integral_two_mul_id L x
    · intro t ht
      rw [uIcc_of_le h] at ht
      simp [Sp_one (show 3 ≤ L by linarith) ht.1]
  rw [this]
  have := Qp_L hL
  unfold Qp at this
  rw [this]; ring
lemma Qp_nonneg {L x : ℝ} (hL : 6 ≤ L) (hx : 0 ≤ x) : 0 ≤ Qp L x :=
  intervalIntegral.integral_nonneg hx fun t ht => by
    have := Sp_nonneg hL t; nlinarith [ht.1]
lemma Qp_le {L x : ℝ} (hL : 6 ≤ L) (hx : 0 ≤ x) : Qp L x ≤ (1 + cL L) * x ^ 2 := by
  have hc := Sp_cont L
  unfold Qp
  calc ∫ t in (0 : ℝ)..x, 2 * t * Sp L t ≤ ∫ t in (0 : ℝ)..x, (1 + cL L) * (2 * t) := by
        refine intervalIntegral.integral_mono_on hx (intInt hc 0 x) (intInt (by fun_prop) 0 x)
          fun t ht => ?_
        have := Sp_le hL t
        nlinarith [ht.1]
    _ = (1 + cL L) * x ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_two_mul_id]; ring
def Ip (L x : ℝ) : ℝ := x ^ 2 * Sp L x - Qp L x
lemma Ip_contDiff (L : ℝ) : ContDiff ℝ ∞ (Ip L) :=
  ((contDiff_id.pow 2).mul (Sp_contDiff L)).sub (Qp_contDiff L)
lemma Ip_zero_of_le {L x : ℝ} (h : x ≤ 2) : Ip L x = 0 := by
  simp [Ip, Sp_zero h, Qp_zero_of_le h]
lemma Ip_zero_of_ge {L x : ℝ} (hL : 6 ≤ L) (h : L ≤ x) : Ip L x = 0 := by
  simp [Ip, Sp_one (show 3 ≤ L by linarith) h, Qp_of_ge hL h]
lemma Ip_eq (L x : ℝ) : x ^ 2 * Sp L x - Ip L x = Qp L x := by simp [Ip]
end
end Twist
end
section
open BirkhoffGlobalSection Set Filter Topology MeasureTheory
open scoped ContDiff Real ComplexConjugate
namespace Twist
noncomputable section
open Rounding Rounding.CollarData
namespace CircleLift
variable (C : CircleLift)
def δ (θ : ℝ) : ℝ := C.T θ - θ
lemma δ_contDiff : ContDiff ℝ ∞ C.δ := C.smooth.sub contDiff_id
lemma δ_periodic (θ : ℝ) : C.δ (θ + 2 * π) = C.δ θ := by
  simp only [δ, C.periodic]; ring
lemma δ_int (θ : ℝ) (k : ℤ) : C.δ (θ + k * (2 * π)) = C.δ θ := by
  have hp : Function.Periodic C.δ (2 * π) := fun θ => C.δ_periodic θ
  exact (hp.int_mul k) θ
lemma δ_deriv (θ : ℝ) : deriv C.δ θ = deriv C.T θ - 1 := by
  have h1 := (C.smooth.differentiable (by simp) θ).hasDerivAt
  have := h1.sub (hasDerivAt_id θ)
  exact this.deriv
lemma δ_deriv_ge (θ : ℝ) : C.m - 1 ≤ deriv C.δ θ := by
  rw [C.δ_deriv]; linarith [C.deriv_ge θ]
end CircleLift
lemma arg_eq_arg_neg_add {z : ℂ} (hz : z ≠ 0) : ∃ k : ℤ, Complex.arg z = Complex.arg (-z) + π + k * (2 * π) := by
  have h1 : Complex.exp (Complex.arg z * Complex.I) =
      Complex.exp ((Complex.arg (-z) + π : ℝ) * Complex.I) := by
    have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
    have e1 := Complex.norm_mul_exp_arg_mul_I z
    have e2 := Complex.norm_mul_exp_arg_mul_I (-z)
    rw [norm_neg] at e2
    have : Complex.exp ((Complex.arg (-z) + π : ℝ) * Complex.I) =
        -Complex.exp (Complex.arg (-z) * Complex.I) := by
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [this]
    apply mul_left_cancel₀ hn
    rw [e1, mul_neg, e2, neg_neg]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith
lemma periodic_arg_contDiffAt {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hper : ∀ θ (k : ℤ), F (θ + k * (2 * π)) = F θ) {β : Plane} (hβ : β ≠ 0) :
    ContDiffAt ℝ ∞ (fun b => F (Complex.arg (cz b))) β := by
  have hcz : ContDiff ℝ ∞ cz := DiskDyn.eC.symm.contDiff
  have hz : cz β ≠ 0 := by
    intro h; apply hβ; exact cz_injective (h.trans (map_zero _).symm)
  by_cases hs : cz β ∈ Complex.slitPlane
  · exact hF.contDiffAt.comp β ((arg_contDiffAt hs).comp β hcz.contDiffAt)
  · have hs' : -cz β ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hs ⊢
      push Not at hs
      left
      have hre : (cz β).re ≠ 0 := by
        intro h; apply hz; exact Complex.ext h hs.2
      have := lt_of_le_of_ne hs.1 hre
      simp only [Complex.neg_re]; linarith
    have hg : ContDiffAt ℝ ∞ (fun b => F (Complex.arg (-cz b) + π)) β := by
      have h1 : ContDiffAt ℝ ∞ (fun b => -cz b) β := hcz.contDiffAt.neg
      exact hF.contDiffAt.comp β (((arg_contDiffAt hs').comp β h1).add contDiffAt_const)
    refine hg.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ b in 𝓝 β, cz b ≠ 0 :=
      hcz.continuous.continuousAt.eventually (isOpen_ne.mem_nhds hz)
    filter_upwards [hev] with b hb
    obtain ⟨k, hk⟩ := arg_eq_arg_neg_add hb
    rw [hk, hper]
def rot (α : ℝ) (v : Plane) : Plane := DiskDyn.eC (Complex.exp ((α : ℂ) * Complex.I) * cz v)
lemma cz_rot (α : ℝ) (v : Plane) : cz (rot α v) = Complex.exp ((α : ℂ) * Complex.I) * cz v := by
  simp [rot, cz]
lemma planeNormSq_rot (α : ℝ) (v : Plane) : planeNormSq (rot α v) = planeNormSq v := by
  rw [rot, DiskDyn.planeNormSq_eC, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← norm_cz_sq]
lemma rot_contDiff : ContDiff ℝ ∞ (fun p : ℝ × Plane => rot p.1 p.2) := by
  unfold rot
  have hofR : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  have hcz : ContDiff ℝ ∞ cz := DiskDyn.eC.symm.contDiff
  exact DiskDyn.eC.contDiff.comp ((Complex.contDiff_exp.comp
    ((hofR.comp contDiff_fst).mul contDiff_const)).mul (hcz.comp contDiff_snd))
lemma rot_zero (v : Plane) : rot 0 v = v := by simp [rot, cz]
def sh (L x : ℝ) : ℝ := Sp L x * (1 - stp (L + 1) x)
lemma sh_contDiff (L : ℝ) : ContDiff ℝ ∞ (sh L) :=
  (Sp_contDiff L).mul (contDiff_const.sub (stp_contDiff _))
lemma sh_zero {L x : ℝ} (h : x ≤ 2) : sh L x = 0 := by simp [sh, Sp_zero h]
lemma sh_zero' {L x : ℝ} (h : L + 2 ≤ x) : sh L x = 0 := by
  simp [sh, stp_one (show L + 1 + 1 ≤ x by linarith)]
lemma sh_eq {L x : ℝ} (h : x ≤ L + 1) : sh L x = Sp L x := by
  simp [sh, stp_zero h]
lemma sh_nonneg {L : ℝ} (hL : 6 ≤ L) (x : ℝ) : 0 ≤ sh L x := by
  have := stp_le_one (L + 1) x
  exact mul_nonneg (Sp_nonneg hL x) (by linarith)
lemma sh_le {L : ℝ} (hL : 6 ≤ L) (x : ℝ) : sh L x ≤ 1 + cL L := by
  have h1 := stp_le_one (L + 1) x
  have h2 := stp_nonneg (L + 1) x
  have h3 := Sp_le hL x
  have h4 := Sp_nonneg hL x
  unfold sh
  nlinarith
lemma rad_lt_two_nhds {b : Plane} (h : rad b < 2) : ∀ᶠ b' in 𝓝 b, rad b' ≤ 2 := by
  have hc : Continuous rad := Real.continuous_sqrt.comp SphereFlow.planeNormSq_contDiff.continuous
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with b' hb'
  exact hb'.le
namespace CircleLift
variable (C : CircleLift)
def Ξ (L : ℝ) (b : Plane) : Plane := rot (sh L (rad b) * C.δ (Complex.arg (cz b))) b
def Hh (L : ℝ) (b : Plane) : ℝ := -C.δ (Complex.arg (cz b)) * Ip L (rad b)
lemma Ξ_eq_self {L : ℝ} {b : Plane} (h : rad b ≤ 2 ∨ L + 2 ≤ rad b) : C.Ξ L b = b := by
  have : sh L (rad b) = 0 := h.elim sh_zero sh_zero'
  simp [Ξ, this, rot_zero]
lemma Hh_eq_zero {L : ℝ} (hL : 6 ≤ L) {b : Plane} (h : rad b ≤ 2 ∨ L ≤ rad b) : C.Hh L b = 0 := by
  have : Ip L (rad b) = 0 := h.elim Ip_zero_of_le (Ip_zero_of_ge hL)
  simp [Hh, this]
lemma planeNormSq_Ξ (L : ℝ) (b : Plane) : planeNormSq (C.Ξ L b) = planeNormSq b :=
  planeNormSq_rot _ _
lemma Ξ_contDiffAt (L : ℝ) (b : Plane) : ContDiffAt ℝ ∞ (C.Ξ L) b := by
  rcases lt_or_ge (rad b) 2 with h | h
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [rad_lt_two_nhds h] with b' hb'
    exact C.Ξ_eq_self (Or.inl hb')
  · have hb : b ≠ 0 := by
      intro h0; rw [h0] at h; simp [rad, planeNormSq] at h; linarith
    have hδ : ContDiffAt ℝ ∞ (fun b => C.δ (Complex.arg (cz b))) b :=
      periodic_arg_contDiffAt C.δ_contDiff (fun θ k => C.δ_int θ k) hb
    have hα : ContDiffAt ℝ ∞ (fun b => sh L (rad b) * C.δ (Complex.arg (cz b))) b :=
      ((sh_contDiff L).contDiffAt.comp b (rad_contDiffAt hb)).mul hδ
    exact rot_contDiff.contDiffAt.comp (f := fun b => ((sh L (rad b) * C.δ (Complex.arg (cz b)), b) : ℝ × Plane)) b (hα.prodMk contDiffAt_id)
lemma Hh_contDiffAt {L : ℝ} (hL : 6 ≤ L) (b : Plane) : ContDiffAt ℝ ∞ (C.Hh L) b := by
  rcases lt_or_ge (rad b) 2 with h | h
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [rad_lt_two_nhds h] with b' hb'
    exact C.Hh_eq_zero hL (Or.inl hb')
  · have hb : b ≠ 0 := by
      intro h0; rw [h0] at h; simp [rad, planeNormSq] at h; linarith
    have hδ : ContDiffAt ℝ ∞ (fun b => C.δ (Complex.arg (cz b))) b :=
      periodic_arg_contDiffAt C.δ_contDiff (fun θ k => C.δ_int θ k) hb
    exact hδ.neg.mul ((Ip_contDiff L).contDiffAt.comp b (rad_contDiffAt hb))
end CircleLift
end
end Twist
end
section
open BirkhoffGlobalSection Set Filter Topology MeasureTheory SphereFlow
open scoped ContDiff Real ComplexConjugate
namespace Twist
noncomputable section
open Rounding Rounding.CollarData
lemma rot_add (a b : ℝ) (v : Plane) : rot a (rot b v) = rot (a + b) v := by
  apply cz_injective
  rw [cz_rot, cz_rot, cz_rot, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring
lemma cz_Jp (w : Plane) : cz (Jp w) = Complex.I * cz w := by
  apply Complex.ext <;> simp [cz, Jp, DiskDyn.eC_symm_re, DiskDyn.eC_symm_im]
lemma rot_curve_hasDerivAt {α : ℝ → ℝ} {α' t : ℝ} (hα : HasDerivAt α α' t) (v : Plane) :
    HasDerivAt (fun s => rot (α s) v) (α' • Jp (rot (α t) v)) t := by
  have h1 : HasDerivAt (fun s => Complex.exp ((α s : ℂ) * Complex.I) * cz v)
      (Complex.exp ((α t : ℂ) * Complex.I) * ((α' : ℂ) * Complex.I) * cz v) t := by
    have hc : HasDerivAt (fun s => ((α s : ℝ) : ℂ) * Complex.I) ((α' : ℂ) * Complex.I) t :=
      (hα.ofReal_comp).mul_const Complex.I
    exact (hc.cexp).mul_const (cz v)
  have h2 := DiskDyn.eC.hasFDerivAt.comp_hasDerivAt t h1
  have h3 : HasDerivAt (fun s => rot (α s) v)
      (DiskDyn.eC (Complex.exp ((α t : ℂ) * Complex.I) * ((α' : ℂ) * Complex.I) * cz v)) t := h2
  refine h3.congr_deriv ?_
  apply cz_injective
  rw [cz_smul, cz_Jp, cz_rot]
  simp [cz]
  ring
lemma arg_rot (t : ℝ) {v : Plane} (hv : v ≠ 0) :
    ∃ k : ℤ, Complex.arg (cz (rot t v)) = Complex.arg (cz v) + t + k * (2 * π) := by
  have hz : cz v ≠ 0 := fun h => hv (cz_injective (h.trans (map_zero _).symm))
  have h1 : Complex.exp (Complex.arg (cz (rot t v)) * Complex.I) =
      Complex.exp ((Complex.arg (cz v) + t : ℝ) * Complex.I) := by
    have hn : (‖cz v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
    have e1 := Complex.norm_mul_exp_arg_mul_I (cz (rot t v))
    have e2 := Complex.norm_mul_exp_arg_mul_I (cz v)
    have hnorm : ‖cz (rot t v)‖ = ‖cz v‖ := by
      rw [cz_rot, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hnorm] at e1
    apply mul_left_cancel₀ hn
    rw [e1, cz_rot]
    push_cast
    rw [add_mul, Complex.exp_add, ← mul_assoc, e2]; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith
lemma rad_rot (t : ℝ) (v : Plane) : rad (rot t v) = rad v := by simp [rad, planeNormSq_rot]
lemma rad_pos {v : Plane} (hv : v ≠ 0) : 0 < rad v := by
  apply Real.sqrt_pos.2
  have : planeNormSq v ≠ 0 := by
    intro h; apply hv
    have h0 : v 0 ^ 2 + v 1 ^ 2 = 0 := h
    ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact lt_of_le_of_ne (Rounding.planeNormSq_nonneg v) (Ne.symm this)
namespace CircleLift
variable (C : CircleLift)
def Gs (L : ℝ) (b : Plane) : Phase := ν (gq (C.Ξ L b) (C.Hh L b))
def gs (L : ℝ) (b : Plane) : Phase := gq (C.Ξ L b) (C.Hh L b)
lemma gs_contDiffAt {L : ℝ} (hL : 6 ≤ L) (b : Plane) : ContDiffAt ℝ ∞ (C.gs L) b := by
  have h1 := C.Ξ_contDiffAt L b
  have h2 := C.Hh_contDiffAt hL b
  have e : C.gs L = fun x => gL (C.Ξ L x) + C.Hh L x • (![0, 0, 0, 1] : Phase) + ![0, 1, 0, 0] := by
    funext x; ext i; fin_cases i <;> simp [gs, gq, gL_apply]
  rw [e]
  exact ((gL.contDiff.contDiffAt.comp b h1).add (h2.smul contDiffAt_const)).add contDiffAt_const
def Nang (L : ℝ) (b : Plane) : ℝ :=
  planeNormSq b * (1 + sh L (rad b) * deriv C.δ (Complex.arg (cz b))) -
    deriv C.δ (Complex.arg (cz b)) * Ip L (rad b)
theorem lam_Gs_ang {L : ℝ} (hL : 6 ≤ L) {b : Plane} (hb : b ≠ 0) :
    phaseRadialContact (C.Gs L b) (fderiv ℝ (C.Gs L) b (Jp b)) =
      -C.Nang L b / (2 * nrm (C.gs L b)) := by
  have hg := (C.gs_contDiffAt hL b).differentiableAt (by simp)
  have hn : nrm (C.gs L b) ≠ 0 := (nrm_gq_pos _ _).ne'
  have := lam_ν_comp hg hn (Jp b)
  rw [show C.Gs L = fun x => ν (C.gs L x) from rfl, this]
  set θ := Complex.arg (cz b)
  set r := rad b
  have hcurve : ∀ t, C.gs L (rot t b) =
      gq (rot (t + sh L r * C.δ (θ + t)) b) (-C.δ (θ + t) * Ip L r) := by
    intro t
    obtain ⟨k, hk⟩ := arg_rot t hb
    have hδ : C.δ (Complex.arg (cz (rot t b))) = C.δ (θ + t) := by rw [hk, C.δ_int]
    simp only [gs, Ξ, Hh, rad_rot, hδ, rot_add]
    congr 2
    rw [add_comm]
  have hc0 : HasDerivAt (fun t => rot t b) (Jp b) 0 := by
    have := rot_curve_hasDerivAt (hasDerivAt_id (0 : ℝ)) b
    simpa [rot_zero] using this
  have hα : HasDerivAt (fun t => t + sh L r * C.δ (θ + t)) (1 + sh L r * deriv C.δ θ) 0 := by
    have h1 : HasDerivAt C.δ (deriv C.δ θ) (θ + 0) := by
      rw [add_zero]; exact ((C.δ_contDiff.differentiable (by simp)) θ).hasDerivAt
    have h2 : HasDerivAt (fun t => C.δ (θ + t)) (deriv C.δ θ) 0 := HasDerivAt.comp_const_add θ 0 h1
    exact (hasDerivAt_id 0).add (h2.const_mul _)
  have hβ : HasDerivAt (fun t => -C.δ (θ + t) * Ip L r) (-deriv C.δ θ * Ip L r) 0 := by
    have h1 : HasDerivAt C.δ (deriv C.δ θ) (θ + 0) := by
      rw [add_zero]; exact ((C.δ_contDiff.differentiable (by simp)) θ).hasDerivAt
    have h2 : HasDerivAt (fun t => C.δ (θ + t)) (deriv C.δ θ) 0 := HasDerivAt.comp_const_add θ 0 h1
    exact h2.neg.mul_const _
  have hrot := rot_curve_hasDerivAt hα b
  have hgq : HasDerivAt (fun t => gq (rot (t + sh L r * C.δ (θ + t)) b) (-C.δ (θ + t) * Ip L r))
      (gL ((1 + sh L r * deriv C.δ θ) • Jp (rot (0 + sh L r * C.δ (θ + 0)) b)) +
        (-deriv C.δ θ * Ip L r) • (![0, 0, 0, 1] : Phase)) 0 := by
    have e : (fun t => gq (rot (t + sh L r * C.δ (θ + t)) b) (-C.δ (θ + t) * Ip L r)) =
        fun t => gL (rot (t + sh L r * C.δ (θ + t)) b) + (-C.δ (θ + t) * Ip L r) •
          (![0, 0, 0, 1] : Phase) + ![0, 1, 0, 0] := by
      funext t; ext i; fin_cases i <;> simp [gq, gL_apply]
    rw [e]
    exact ((gL.hasFDerivAt.comp_hasDerivAt 0 hrot).add (hβ.smul_const _)).add_const _
  have hfd : fderiv ℝ (C.gs L) b (Jp b) =
      gL ((1 + sh L r * deriv C.δ θ) • Jp (rot (0 + sh L r * C.δ (θ + 0)) b)) +
        (-deriv C.δ θ * Ip L r) • (![0, 0, 0, 1] : Phase) := by
    have h1 : HasFDerivAt (C.gs L) (fderiv ℝ (C.gs L) b) (rot 0 b) := by
      rw [rot_zero]; exact hg.hasFDerivAt
    have h2 := h1.comp_hasDerivAt 0 hc0
    have h3 : (C.gs L ∘ fun t => rot t b) = fun t =>
        gq (rot (t + sh L r * C.δ (θ + t)) b) (-C.δ (θ + t) * Ip L r) := funext hcurve
    rw [h3] at h2
    exact h2.unique hgq
  rw [hfd]
  have hgb : C.gs L b = gq (C.Ξ L b) (C.Hh L b) := rfl
  rw [hgb]
  simp only [zero_add, add_zero]
  have hΞ : rot (sh L r * C.δ θ) b = C.Ξ L b := rfl
  rw [hΞ]
  have hrr : C.Ξ L b 0 ^ 2 + C.Ξ L b 1 ^ 2 = planeNormSq b := C.planeNormSq_Ξ L b
  simp only [phaseRadialContact, phaseSymplecticForm, gq, gL_apply, Jp, Nang]
  simp
  rw [div_div, ← hrr]
  ring
theorem Nang_ge {L : ℝ} (hL : 6 ≤ L) (hc : cL L ≤ C.m / 2) (b : Plane) :
    C.m / 2 * planeNormSq b ≤ C.Nang L b := by
  set θ := Complex.arg (cz b)
  set r := rad b
  have hd := C.δ_deriv_ge θ
  have hm := C.hm
  have hm1 := C.hm1
  have hr2 : r ^ 2 = planeNormSq b := Real.sq_sqrt (Rounding.planeNormSq_nonneg b)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hc0 := cL_nonneg hL
  have hk : 0 ≤ 1 - (1 - C.m) * (1 + cL L) - C.m / 2 := by nlinarith
  rcases le_or_gt r (L + 1) with h | h
  · -- `sh = S`, so the numerator is `r² + δ' Q`
    have hsh : sh L r = Sp L r := sh_eq h
    have hQ := Ip_eq L r
    have hQ0 := Qp_nonneg hL hr0
    have hQ1 := Qp_le hL hr0
    have e : C.Nang L b = planeNormSq b + deriv C.δ θ * Qp L r := by
      simp only [Nang]; rw [hsh, ← hQ, ← hr2]; ring
    rw [e, ← hr2]
    rcases le_or_gt 0 (deriv C.δ θ) with hp | hn
    · nlinarith
    · have : deriv C.δ θ * Qp L r ≥ -(1 - C.m) * ((1 + cL L) * r ^ 2) := by nlinarith
      nlinarith
  · -- `I = 0`
    have hI : Ip L r = 0 := Ip_zero_of_ge hL (by linarith)
    have hs0 := sh_nonneg hL r
    have hs1 := sh_le hL r
    have e : C.Nang L b = planeNormSq b * (1 + sh L r * deriv C.δ θ) := by
      simp only [Nang]; rw [hI]; ring
    rw [e]
    have hp := Rounding.planeNormSq_nonneg b
    have : 1 + sh L r * deriv C.δ θ ≥ C.m / 2 := by
      rcases le_or_gt 0 (deriv C.δ θ) with hp' | hn
      · nlinarith
      · nlinarith
    nlinarith
end CircleLift
end
end Twist
end
section
open BirkhoffGlobalSection Set Filter Topology MeasureTheory SphereFlow
open scoped ContDiff Real ComplexConjugate
namespace Twist
noncomputable section
open Rounding Rounding.CollarData
lemma rot_smul (α s : ℝ) (v : Plane) : rot α (s • v) = s • rot α v := by
  apply cz_injective; rw [cz_rot, cz_smul, cz_smul, cz_rot]; ring
lemma arg_smul {s : ℝ} (hs : 0 < s) (v : Plane) : Complex.arg (cz (s • v)) = Complex.arg (cz v) := by
  rw [cz_smul, Complex.arg_real_mul _ hs]
lemma rad_smul {s : ℝ} (hs : 0 ≤ s) (v : Plane) : rad (s • v) = s * rad v := by
  rw [rad, Rounding.planeNormSq_smul, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]; rfl
lemma planeNormSq_eq_rad_sq (v : Plane) : planeNormSq v = rad v ^ 2 :=
  (Real.sq_sqrt (Rounding.planeNormSq_nonneg v)).symm
lemma sh_hasDerivAt (L x : ℝ) : HasDerivAt (sh L) (deriv (sh L) x) x :=
  ((sh_contDiff L).differentiable (by simp) x).hasDerivAt
lemma Ip_deriv (L x : ℝ) : deriv (Ip L) x = x ^ 2 * deriv (Sp L) x := by
  have h1 : HasDerivAt (fun x => x ^ 2 * Sp L x) (2 * x * Sp L x + x ^ 2 * deriv (Sp L) x) x := by
    have := (hasDerivAt_pow 2 x).mul (((Sp_contDiff L).differentiable (by simp) x).hasDerivAt)
    exact this.congr_deriv (by simp)
  have h3 : HasDerivAt (Ip L) (2 * x * Sp L x + x ^ 2 * deriv (Sp L) x - 2 * x * Sp L x) x :=
    h1.sub (Qp_hasDerivAt L x)
  rw [h3.deriv]; ring
lemma sh_deriv_eq {L x : ℝ} (h : x < L + 1) : deriv (sh L) x = deriv (Sp L) x := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [gt_mem_nhds h] with y hy
  exact sh_eq hy.le
namespace CircleLift
variable (C : CircleLift)
lemma lam_gs_ang {L : ℝ} (hL : 6 ≤ L) {b : Plane} (hb : b ≠ 0) :
    phaseRadialContact (C.gs L b) (fderiv ℝ (C.gs L) b (Jp b)) = -C.Nang L b / 2 := by
  have hg := (C.gs_contDiffAt hL b).differentiableAt (by simp)
  have hn : nrm (C.gs L b) ≠ 0 := (nrm_gq_pos _ _).ne'
  have h1 := lam_ν_comp hg hn (Jp b)
  have h2 := C.lam_Gs_ang hL hb
  rw [show C.Gs L = fun x => ν (C.gs L x) from rfl, h1] at h2
  field_simp at h2
  linarith
lemma Ξ_radial {L : ℝ} {b : Plane} :
    HasDerivAt (fun s : ℝ => C.Ξ L (s • b))
      (C.Ξ L b + (rad b * deriv (sh L) (rad b) * C.δ (Complex.arg (cz b))) • Jp (C.Ξ L b)) 1 := by
  have hev : (fun s : ℝ => C.Ξ L (s • b)) =ᶠ[𝓝 1]
      fun s => s • rot (sh L (s * rad b) * C.δ (Complex.arg (cz b))) b := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
    simp only [Ξ, arg_smul hs, rad_smul hs.le, rot_smul]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun s : ℝ => s * rad b) (rad b) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (rad b)
  have h2 : HasDerivAt (sh L) (deriv (sh L) (rad b)) (1 * rad b) := by
    rw [one_mul]; exact sh_hasDerivAt L _
  have h3 : HasDerivAt (fun s => sh L (s * rad b)) (deriv (sh L) (rad b) * rad b) 1 := by
    have := h2.comp 1 h1; exact this
  have hα : HasDerivAt (fun s => sh L (s * rad b) * C.δ (Complex.arg (cz b)))
      (deriv (sh L) (rad b) * rad b * C.δ (Complex.arg (cz b))) 1 := h3.mul_const _
  have hrot := rot_curve_hasDerivAt hα b
  have h4 := (hasDerivAt_id (1 : ℝ)).smul hrot
  have hΞ1 : rot (sh L (1 * rad b) * C.δ (Complex.arg (cz b))) b = C.Ξ L b := by
    rw [one_mul]; rfl
  refine h4.congr_deriv ?_
  simp only [id, one_smul, hΞ1]
  rw [add_comm, mul_comm (deriv (sh L) (rad b)) (rad b)]
lemma Hh_radial {L : ℝ} {b : Plane} :
    HasDerivAt (fun s : ℝ => C.Hh L (s • b))
      (-C.δ (Complex.arg (cz b)) * (rad b * deriv (Ip L) (rad b))) 1 := by
  have hev : (fun s : ℝ => C.Hh L (s • b)) =ᶠ[𝓝 1]
      fun s => -C.δ (Complex.arg (cz b)) * Ip L (s * rad b) := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
    simp only [Hh, arg_smul hs, rad_smul hs.le]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun s : ℝ => s * rad b) (rad b) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (rad b)
  have h2 : HasDerivAt (Ip L) (deriv (Ip L) (rad b)) (1 * rad b) := by
    rw [one_mul]; exact ((Ip_contDiff L).differentiable (by simp) _).hasDerivAt
  have h3 : HasDerivAt (fun s => Ip L (s * rad b)) (deriv (Ip L) (rad b) * rad b) 1 := by
    have := h2.comp 1 h1; exact this
  refine (h3.const_mul (-C.δ (Complex.arg (cz b)))).congr_deriv ?_
  ring
theorem lam_gs_rad {L : ℝ} (hL : 6 ≤ L) {b : Plane} (hR : rad b < L + 1) :
    phaseRadialContact (C.gs L b) (fderiv ℝ (C.gs L) b b) = 0 := by
  have hg := (C.gs_contDiffAt hL b).differentiableAt (by simp)
  have hcurve : HasDerivAt (fun s : ℝ => C.gs L (s • b))
      (gL (C.Ξ L b + (rad b * deriv (sh L) (rad b) * C.δ (Complex.arg (cz b))) • Jp (C.Ξ L b)) +
        (-C.δ (Complex.arg (cz b)) * (rad b * deriv (Ip L) (rad b))) •
          (![0, 0, 0, 1] : Phase)) 1 := by
    have e : (fun s : ℝ => C.gs L (s • b)) = fun s => gL (C.Ξ L (s • b)) +
        C.Hh L (s • b) • (![0, 0, 0, 1] : Phase) + ![0, 1, 0, 0] := by
      funext s; ext i; fin_cases i <;> simp [gs, gq, gL_apply]
    rw [e]
    exact ((gL.hasFDerivAt.comp_hasDerivAt 1 C.Ξ_radial).add
      (C.Hh_radial.smul_const _)).add_const _
  have hline : HasDerivAt (fun s : ℝ => s • b) b 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const b
  have h1 : HasFDerivAt (C.gs L) (fderiv ℝ (C.gs L) b) ((1 : ℝ) • b) := by
    rw [one_smul]; exact hg.hasFDerivAt
  have h2 := h1.comp_hasDerivAt 1 hline
  have hfd := h2.unique hcurve
  rw [hfd]
  have hrr : C.Ξ L b 0 ^ 2 + C.Ξ L b 1 ^ 2 = planeNormSq b := C.planeNormSq_Ξ L b
  rw [Ip_deriv, sh_deriv_eq hR]
  have hR2 : planeNormSq b = rad b ^ 2 := planeNormSq_eq_rad_sq b
  show phaseRadialContact (gq (C.Ξ L b) (C.Hh L b)) _ = 0
  simp only [phaseRadialContact, phaseSymplecticForm, gq, gL_apply, Jp]
  simp
  rw [hR2] at hrr
  linear_combination (-(rad b * deriv (Sp L) (rad b) * C.δ (Complex.arg (cz b)))) * hrr
lemma one_add_ge {L : ℝ} (hL : 6 ≤ L) (hc : cL L ≤ C.m / 2) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1 + cL L) (θ : ℝ) : C.m / 2 ≤ 1 + a * deriv C.δ θ := by
  have hd := C.δ_deriv_ge θ
  have hm := C.hm
  have hm1 := C.hm1
  have hc0 := cL_nonneg hL
  rcases le_or_gt 0 (deriv C.δ θ) with hp | hn
  · nlinarith
  · nlinarith
lemma twist_strictMono {L : ℝ} (hL : 6 ≤ L) (hc : cL L ≤ C.m / 2) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1 + cL L) : StrictMono fun θ => θ + a * C.δ θ := by
  apply strictMono_of_deriv_pos
  intro θ
  have h := ((C.δ_contDiff.differentiable (by simp)) θ).hasDerivAt
  have h3 : HasDerivAt (fun θ => θ + a * C.δ θ) (1 + a * deriv C.δ θ) θ :=
    (hasDerivAt_id θ).add (h.const_mul a)
  rw [h3.deriv]
  have := C.one_add_ge hL hc ha0 ha1 θ
  have := C.hm
  linarith
lemma twist_periodic (a θ : ℝ) (k : ℤ) :
    (θ + k * (2 * π)) + a * C.δ (θ + k * (2 * π)) = (θ + a * C.δ θ) + k * (2 * π) := by
  rw [C.δ_int]; ring
theorem Ξ_injective {L : ℝ} (hL : 6 ≤ L) (hc : cL L ≤ C.m / 2) : Function.Injective (C.Ξ L) := by
  intro b b' he
  have hn : planeNormSq b = planeNormSq b' := by rw [← C.planeNormSq_Ξ L b, he, C.planeNormSq_Ξ]
  have hR : rad b = rad b' := by simp [rad, hn]
  have hnz : ‖cz b‖ = ‖cz b'‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_cz_sq, norm_cz_sq, hn]
  by_cases hb : cz b = 0
  · have : cz b' = 0 := by
      rw [← norm_eq_zero, ← hnz, norm_eq_zero]; exact hb
    exact cz_injective (hb.trans this.symm)
  set a := sh L (rad b) with ha
  have ha0 := sh_nonneg hL (rad b)
  have ha1 := sh_le hL (rad b)
  have h1 : Complex.exp (((a * C.δ (Complex.arg (cz b)) : ℝ) : ℂ) * Complex.I) * cz b =
      Complex.exp (((a * C.δ (Complex.arg (cz b')) : ℝ) : ℂ) * Complex.I) * cz b' := by
    have := congrArg cz he
    simp only [Ξ, cz_rot, ← hR] at this
    exact this
  have e1 := Complex.norm_mul_exp_arg_mul_I (cz b)
  have e2 := Complex.norm_mul_exp_arg_mul_I (cz b')
  have hn0 : (‖cz b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
  have hexp : Complex.exp (((Complex.arg (cz b) + a * C.δ (Complex.arg (cz b)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((Complex.arg (cz b') + a * C.δ (Complex.arg (cz b')) : ℝ) : ℂ) * Complex.I) := by
    have h2 : (‖cz b‖ : ℂ) * (Complex.exp (((a * C.δ (Complex.arg (cz b)) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((Complex.arg (cz b) : ℂ) * Complex.I)) =
        (‖cz b‖ : ℂ) * (Complex.exp (((a * C.δ (Complex.arg (cz b')) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((Complex.arg (cz b') : ℂ) * Complex.I)) := by
      calc _ = Complex.exp (((a * C.δ (Complex.arg (cz b)) : ℝ) : ℂ) * Complex.I) *
            ((‖cz b‖ : ℂ) * Complex.exp ((Complex.arg (cz b) : ℂ) * Complex.I)) := by ring
        _ = Complex.exp (((a * C.δ (Complex.arg (cz b')) : ℝ) : ℂ) * Complex.I) *
            ((‖cz b'‖ : ℂ) * Complex.exp ((Complex.arg (cz b') : ℂ) * Complex.I)) := by
            rw [e1, e2]; exact h1
        _ = _ := by rw [← hnz]; ring
    have h3 := mul_left_cancel₀ hn0 h2
    rw [← Complex.exp_add, ← Complex.exp_add] at h3
    push_cast
    rw [show ((Complex.arg (cz b) : ℂ) + a * C.δ (Complex.arg (cz b))) * Complex.I =
        (a * C.δ (Complex.arg (cz b))) * Complex.I + Complex.arg (cz b) * Complex.I by ring,
      show ((Complex.arg (cz b') : ℂ) + a * C.δ (Complex.arg (cz b'))) * Complex.I =
        (a * C.δ (Complex.arg (cz b'))) * Complex.I + Complex.arg (cz b') * Complex.I by ring]
    push_cast at h3
    exact h3
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hk' : Complex.arg (cz b) + a * C.δ (Complex.arg (cz b)) =
      (Complex.arg (cz b') + a * C.δ (Complex.arg (cz b'))) + k * (2 * π) := by
    have := congrArg Complex.im hk
    simp at this; linarith
  rw [← C.twist_periodic a (Complex.arg (cz b')) k] at hk'
  have hθ := (C.twist_strictMono hL hc ha0 ha1).injective hk'
  have hexpθ : Complex.exp ((Complex.arg (cz b) : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg (cz b') : ℂ) * Complex.I) := by
    rw [hθ]; push_cast
    rw [show ((Complex.arg (cz b') : ℂ) + (k : ℂ) * (2 * π)) * Complex.I =
        Complex.arg (cz b') * Complex.I + k * (2 * π * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  apply cz_injective
  rw [← e1, ← e2, ← hnz, hexpθ]
end CircleLift
end
end Twist
end
section
open BirkhoffGlobalSection Set Filter Topology MeasureTheory SphereFlow
open scoped ContDiff Real ComplexConjugate
namespace Twist
noncomputable section
open Rounding Rounding.CollarData
lemma pdot_diskChar' (f : Plane → Phase) (b w : Plane) :
    pdot (diskCharacteristic f b) w = phaseRadialContact (f b) (fderiv ℝ f b (Jp w)) := by
  have hJ : Jp w = (-w 1) • planeCoordinateVector 0 + w 0 • planeCoordinateVector 1 := by
    ext i; fin_cases i <;> simp [Jp, planeCoordinateVector]
  rw [hJ, map_add, map_smul, map_smul, lam_add, lam_smul, lam_smul]
  simp [pdot, diskCharacteristic]; ring
lemma Jp_Jp (w : Plane) : Jp (Jp w) = -w := by ext i; fin_cases i <;> simp [Jp]
lemma decomp_basis {b : Plane} (hb : planeNormSq b ≠ 0) (w : Plane) :
    w = (pdot w b / planeNormSq b) • b + (pdot w (Jp b) / planeNormSq b) • Jp b := by
  ext i; fin_cases i <;> simp [pdot, Jp, planeNormSq] at hb ⊢ <;> field_simp <;> ring
namespace CircleLift
variable (C : CircleLift)
lemma Ξ_ang {L : ℝ} {b : Plane} (hb : b ≠ 0) :
    fderiv ℝ (C.Ξ L) b (Jp b) =
      (1 + sh L (rad b) * deriv C.δ (Complex.arg (cz b))) • Jp (C.Ξ L b) := by
  have hcurve : ∀ t, C.Ξ L (rot t b) =
      rot (t + sh L (rad b) * C.δ (Complex.arg (cz b) + t)) b := by
    intro t
    obtain ⟨k, hk⟩ := arg_rot t hb
    have hδ : C.δ (Complex.arg (cz (rot t b))) = C.δ (Complex.arg (cz b) + t) := by
      rw [hk, C.δ_int]
    simp only [Ξ, rad_rot, hδ, rot_add]
    rw [add_comm]
  have hc0 : HasDerivAt (fun t => rot t b) (Jp b) 0 := by
    have := rot_curve_hasDerivAt (hasDerivAt_id (0 : ℝ)) b
    simpa [rot_zero] using this
  have h1 : HasDerivAt C.δ (deriv C.δ (Complex.arg (cz b))) (Complex.arg (cz b) + 0) := by
    rw [add_zero]; exact ((C.δ_contDiff.differentiable (by simp)) _).hasDerivAt
  have h2 : HasDerivAt (fun t => C.δ (Complex.arg (cz b) + t)) (deriv C.δ (Complex.arg (cz b))) 0 :=
    HasDerivAt.comp_const_add _ 0 h1
  have hα : HasDerivAt (fun t => t + sh L (rad b) * C.δ (Complex.arg (cz b) + t))
      (1 + sh L (rad b) * deriv C.δ (Complex.arg (cz b))) 0 :=
    (hasDerivAt_id 0).add (h2.const_mul _)
  have hrot := rot_curve_hasDerivAt hα b
  have hd := (C.Ξ_contDiffAt L b).differentiableAt (by simp)
  have hA : HasFDerivAt (C.Ξ L) (fderiv ℝ (C.Ξ L) b) (rot 0 b) := by
    rw [rot_zero]; exact hd.hasFDerivAt
  have h3 := hA.comp_hasDerivAt 0 hc0
  have h4 : (C.Ξ L ∘ fun t => rot t b) = fun t =>
      rot (t + sh L (rad b) * C.δ (Complex.arg (cz b) + t)) b := funext hcurve
  rw [h4] at h3
  rw [h3.unique hrot]
  simp only [zero_add, add_zero]
  rfl
theorem Ξ_fderiv_injective {L : ℝ} (hL : 6 ≤ L) (hc : cL L ≤ C.m / 2) (b : Plane) :
    Function.Injective (fderiv ℝ (C.Ξ L) b) := by
  rcases lt_or_ge (rad b) 2 with h | h
  · have hev : C.Ξ L =ᶠ[𝓝 b] id := by
      filter_upwards [rad_lt_two_nhds h] with b' hb'
      exact C.Ξ_eq_self (Or.inl hb')
    rw [hev.fderiv_eq, fderiv_id]; exact fun x y hxy => hxy
  have hb : b ≠ 0 := by
    intro h0; rw [h0] at h; simp [rad, planeNormSq] at h; linarith
  have hn : planeNormSq b ≠ 0 := by
    have := rad_pos hb; rw [planeNormSq_eq_rad_sq]; positivity
  rw [injective_iff_map_eq_zero]
  intro w hw'
  rw [decomp_basis hn w, map_add, map_smul, map_smul, C.Ξ_ang hb] at hw'
  have hrad : fderiv ℝ (C.Ξ L) b b =
      C.Ξ L b + (rad b * deriv (sh L) (rad b) * C.δ (Complex.arg (cz b))) • Jp (C.Ξ L b) := by
    have hd := (C.Ξ_contDiffAt L b).differentiableAt (by simp)
    have hline : HasDerivAt (fun s : ℝ => s • b) b 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const b
    have h1 : HasFDerivAt (C.Ξ L) (fderiv ℝ (C.Ξ L) b) ((1 : ℝ) • b) := by
      rw [one_smul]; exact hd.hasFDerivAt
    have h2 := h1.comp_hasDerivAt 1 hline
    exact h2.unique C.Ξ_radial
  rw [hrad] at hw'
  set p := pdot w b / planeNormSq b
  set q := pdot w (Jp b) / planeNormSq b
  set A := 1 + sh L (rad b) * deriv C.δ (Complex.arg (cz b))
  set B := rad b * deriv (sh L) (rad b) * C.δ (Complex.arg (cz b))
  have hA : 0 < A := by
    have := C.one_add_ge hL hc (sh_nonneg hL (rad b)) (sh_le hL (rad b)) (Complex.arg (cz b))
    have := C.hm; linarith
  have hΞ : planeNormSq (C.Ξ L b) ≠ 0 := by rw [C.planeNormSq_Ξ]; exact hn
  have e : p • C.Ξ L b + (p * B + q * A) • Jp (C.Ξ L b) = 0 := by
    rw [← hw']; simp only [smul_add, smul_smul, add_smul]; abel
  have hp : p = 0 := by
    have := congrArg (fun v => pdot v (C.Ξ L b)) e
    simp only [pdot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Jp] at this
    simp at this
    have h2 : p * planeNormSq (C.Ξ L b) = 0 := by
      simp only [planeNormSq]; linarith
    exact (mul_eq_zero.1 h2).resolve_right hΞ
  have hq : q = 0 := by
    rw [hp, zero_smul, zero_add, zero_mul, zero_add] at e
    have h2 : q * A = 0 ∨ Jp (C.Ξ L b) = 0 := smul_eq_zero.1 e
    rcases h2 with h2 | h2
    · exact (mul_eq_zero.1 h2).resolve_right hA.ne'
    · exfalso; apply hΞ
      have h0 := congrFun h2 0
      have h1 := congrFun h2 1
      simp [Jp] at h0 h1
      simp [planeNormSq, h0, h1]
  rw [decomp_basis hn w]
  show p • b + q • Jp b = 0
  rw [hp, hq, zero_smul, zero_smul, add_zero]
end CircleLift
def Sc (r₀ : ℝ) (y : Phase) : Phase := ![r₀ * y 0, y 1, r₀ * y 2, r₀ ^ 2 * y 3]
def ScL (r₀ : ℝ) : Phase →L[ℝ] Phase :=
  ⟨⟨⟨fun y => ![r₀ * y 0, y 1, r₀ * y 2, r₀ ^ 2 * y 3], fun a b => by
    ext i; fin_cases i <;> simp <;> ring⟩, fun c a => by ext i; fin_cases i <;> simp <;> ring⟩,
    by fun_prop⟩
lemma lam_Sc (r₀ : ℝ) (y w : Phase) (hw : w 1 = 0) :
    phaseRadialContact (Sc r₀ y) (Sc r₀ w) = r₀ ^ 2 * phaseRadialContact y w := by
  simp only [phaseRadialContact, phaseSymplecticForm, Sc, hw]
  simp; ring
lemma Sc_gq (r₀ : ℝ) (b : Plane) (t : ℝ) : Sc r₀ (gq b t) = gq (r₀ • b) (r₀ ^ 2 * t) := by
  ext i; fin_cases i <;> simp [Sc, gq]
namespace CircleLift
variable (C : CircleLift)
def Gt (r₀ L : ℝ) (β : Plane) : Phase := ν (Sc r₀ (C.gs L β))
lemma Gt_eq (r₀ L : ℝ) (β : Plane) :
    C.Gt r₀ L β = ν (gq (r₀ • C.Ξ L β) (r₀ ^ 2 * C.Hh L β)) := by
  rw [Gt, gs, Sc_gq]
lemma nrm_Sc_gs_pos (r₀ L : ℝ) (β : Plane) : 0 < nrm (Sc r₀ (C.gs L β)) := by
  rw [gs, Sc_gq]; exact nrm_gq_pos _ _
lemma Sc_gs_contDiffAt {r₀ L : ℝ} (hL : 6 ≤ L) (β : Plane) :
    ContDiffAt ℝ ∞ (fun x => Sc r₀ (C.gs L x)) β :=
  (ScL r₀).contDiff.contDiffAt.comp β (C.gs_contDiffAt hL β)
lemma Gt_contDiffAt {r₀ L : ℝ} (hL : 6 ≤ L) (β : Plane) : ContDiffAt ℝ ∞ (C.Gt r₀ L) β :=
  ContDiffAt.comp (g := ν) β (ν_contDiffAt (C.nrm_Sc_gs_pos r₀ L β).ne') (C.Sc_gs_contDiffAt hL β)
lemma gs_fderiv_one {L : ℝ} (hL : 6 ≤ L) (β v : Plane) : fderiv ℝ (C.gs L) β v 1 = 0 := by
  have h := (C.gs_contDiffAt hL β).differentiableAt (by simp)
  have e : C.gs L = fun x => gL (C.Ξ L x) + C.Hh L x • (![0, 0, 0, 1] : Phase) + ![0, 1, 0, 0] := by
    funext x; ext i; fin_cases i <;> simp [gs, gq, gL_apply]
  have hΞ := (C.Ξ_contDiffAt L β).differentiableAt (by simp)
  have hH := (C.Hh_contDiffAt hL β).differentiableAt (by simp)
  have hd : HasFDerivAt (C.gs L) (gL.comp (fderiv ℝ (C.Ξ L) β) +
      (fderiv ℝ (C.Hh L) β).smulRight (![0, 0, 0, 1] : Phase)) β := by
    rw [e]
    exact ((gL.hasFDerivAt.comp β hΞ.hasFDerivAt).add (hH.hasFDerivAt.smul_const _)).add_const _
  rw [hd.fderiv]
  simp [gL_apply]
lemma lam_Gt {r₀ L : ℝ} (hL : 6 ≤ L) (β v : Plane) :
    phaseRadialContact (C.Gt r₀ L β) (fderiv ℝ (C.Gt r₀ L) β v) =
      r₀ ^ 2 * phaseRadialContact (C.gs L β) (fderiv ℝ (C.gs L) β v) /
        nrm (Sc r₀ (C.gs L β)) := by
  have hg := (C.Sc_gs_contDiffAt (r₀ := r₀) hL β).differentiableAt (by simp)
  have h1 := lam_ν_comp hg (C.nrm_Sc_gs_pos r₀ L β).ne' v
  rw [show C.Gt r₀ L = fun x => ν (Sc r₀ (C.gs L x)) from rfl, h1]
  have hd : fderiv ℝ (fun x => Sc r₀ (C.gs L x)) β v = Sc r₀ (fderiv ℝ (C.gs L) β v) := by
    have h2 := (C.gs_contDiffAt hL β).differentiableAt (by simp)
    have : HasFDerivAt (fun x => Sc r₀ (C.gs L x)) ((ScL r₀).comp (fderiv ℝ (C.gs L) β)) β :=
      (ScL r₀).hasFDerivAt.comp β h2.hasFDerivAt
    rw [this.fderiv]; rfl
  rw [hd, lam_Sc r₀ _ _ (C.gs_fderiv_one hL β v)]
theorem Gt_char_ne {r₀ L : ℝ} (hr₀ : r₀ ≠ 0) (hL : 6 ≤ L) (hc : cL L ≤ C.m / 2) {β : Plane}
    (hβ : β ≠ 0) : diskCharacteristic (C.Gt r₀ L) β ≠ 0 := by
  intro h0
  have h1 := pdot_diskChar (C.Gt r₀ L) β
  rw [h0, lam_Gt C hL, C.lam_gs_ang hL hβ] at h1
  have h2 : r₀ ^ 2 * (-C.Nang L β / 2) / nrm (Sc r₀ (C.gs L β)) = 0 := by
    rw [← h1]; simp [pdot]
  have hN := C.Nang_ge hL hc β
  have hpos : 0 < planeNormSq β := by
    have := rad_pos hβ; rw [planeNormSq_eq_rad_sq]; positivity
  have hm := C.hm
  have hn := C.nrm_Sc_gs_pos r₀ L β
  have hr2 : 0 < r₀ ^ 2 := by positivity
  rw [div_eq_zero_iff, mul_eq_zero] at h2
  rcases h2 with (h2 | h2) | h2
  · exact absurd h2 hr2.ne'
  · nlinarith
  · exact absurd h2 hn.ne'
theorem Gt_char_radial {r₀ L : ℝ} (hL : 6 ≤ L) {β : Plane} (hR : rad β < L + 1) :
    pdot (diskCharacteristic (C.Gt r₀ L) β) (Jp β) = 0 := by
  have hneg : ∀ y v : Phase, phaseRadialContact y (-v) = -phaseRadialContact y v := by
    intro y v; simp [phaseRadialContact, phaseSymplecticForm]; ring
  rw [pdot_diskChar', Jp_Jp, map_neg, hneg, lam_Gt C hL, C.lam_gs_rad hL hR]
  simp
end CircleLift
end
end Twist
end
section
open BirkhoffGlobalSection Set Filter Topology MeasureTheory SphereFlow
open scoped ContDiff Real ComplexConjugate
namespace Twist
noncomputable section
open Rounding Rounding.CollarData
def bm (a : Plane) : Plane := (Real.sqrt (1 - planeNormSq a))⁻¹ • a
lemma model_eq_gnomonic {a : Plane} (ha : planeNormSq a < 1) : model a = ν (gq (bm a) 0) := by
  have hs : 0 < 1 - planeNormSq a := by linarith
  set s := Real.sqrt (1 - planeNormSq a)
  have hs0 : 0 < s := Real.sqrt_pos.2 hs
  have hs2 : s ^ 2 = 1 - planeNormSq a := Real.sq_sqrt hs.le
  have hn : nrm (gq (bm a) 0) = (s ^ 2)⁻¹ := by
    rw [nrm_gq, bm, Rounding.planeNormSq_smul, inv_pow, hs2]
    field_simp; ring
  rw [ν, hn, Real.sqrt_inv, Real.sqrt_sq hs0.le, inv_inv]
  ext i; fin_cases i <;> simp [model, gq, bm, s] <;> field_simp
lemma ν_gq_inj {x x' : Plane} {t t' : ℝ} (h : ν (gq x t) = ν (gq x' t')) : x = x' ∧ t = t' := by
  have hn := nrm_gq_pos x t
  have hn' := nrm_gq_pos x' t'
  have h1 : (Real.sqrt (nrm (gq x t)))⁻¹ = (Real.sqrt (nrm (gq x' t')))⁻¹ := by
    have := congrFun h 1
    simpa [ν, gq] using this
  have hs := inv_inj.1 h1
  have hq : gq x t = gq x' t' := by
    have := congrArg (fun y => Real.sqrt (nrm (gq x t)) • y) h
    simp only [ν, smul_smul, hs] at this
    rw [mul_inv_cancel₀ (Real.sqrt_pos.2 hn').ne', one_smul, one_smul] at this
    exact this
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i
    · have := congrFun hq 0; simpa [gq] using this
    · have := congrFun hq 2; simpa [gq] using this
  · have := congrFun hq 3; simpa [gq] using this
lemma fderiv_ν_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Phase} {b : E}
    (hg : DifferentiableAt ℝ g b) (hn : nrm (g b) ≠ 0) (w : E) :
    ∃ c : ℝ, fderiv ℝ (fun x => ν (g x)) b w =
      (Real.sqrt (nrm (g b)))⁻¹ • fderiv ℝ g b w + c • g b := by
  have hpos := nrm_pos_of_ne hn
  set s : E → ℝ := fun x => (Real.sqrt (nrm (g x)))⁻¹
  have hnrm : DifferentiableAt ℝ (fun x => nrm (g x)) b := by
    have : Differentiable ℝ nrm := by unfold nrm phaseDot; fun_prop
    exact (this _).comp b hg
  have hs : DifferentiableAt ℝ s b := (hnrm.sqrt hn).inv (Real.sqrt_pos.2 hpos).ne'
  refine ⟨fderiv ℝ s b w, ?_⟩
  have H := hs.hasFDerivAt.smul hg.hasFDerivAt
  rw [show (fun x => ν (g x)) = s • g from rfl, H.fderiv]
  simp [ContinuousLinearMap.smulRight_apply, s]
namespace CircleLift
variable (C : CircleLift)
lemma Gt_eq_model {r₀ L : ℝ} (hr₀ : r₀ ≠ 0) (hL : 6 ≤ L) {a : Plane} (ha : planeNormSq a < 1)
    (h : rad (r₀⁻¹ • bm a) ≤ 2 ∨ L + 2 ≤ rad (r₀⁻¹ • bm a)) :
    C.Gt r₀ L (r₀⁻¹ • bm a) = model a := by
  rw [Gt_eq, C.Ξ_eq_self h, C.Hh_eq_zero hL (h.imp id (fun h' => by linarith)), smul_smul,
    mul_inv_cancel₀ hr₀, one_smul, mul_zero, model_eq_gnomonic ha]
theorem Gt_injective {r₀ L : ℝ} (hr₀ : r₀ ≠ 0) (hL : 6 ≤ L) (hc : cL L ≤ C.m / 2) :
    Function.Injective (C.Gt r₀ L) := by
  intro β β' h
  rw [Gt_eq, Gt_eq] at h
  obtain ⟨h1, -⟩ := ν_gq_inj h
  have : C.Ξ L β = C.Ξ L β' := by
    have := congrArg (fun v => r₀⁻¹ • v) h1
    simpa [smul_smul, inv_mul_cancel₀ hr₀] using this
  exact C.Ξ_injective hL hc this
lemma Gt_eq_model_rad {r₀ L : ℝ} (hr₀ : 0 < r₀) {β : Plane} {a : Plane} (ha : planeNormSq a < 1)
    (h : C.Gt r₀ L β = model a) : rad (bm a) = r₀ * rad β := by
  rw [Gt_eq, model_eq_gnomonic ha] at h
  obtain ⟨h1, -⟩ := ν_gq_inj h
  rw [← h1, rad_smul hr₀.le]
  simp [rad, C.planeNormSq_Ξ]
theorem Gt_immersion {r₀ L : ℝ} (hr₀ : r₀ ≠ 0) (hL : 6 ≤ L) (hc : cL L ≤ C.m / 2) (β : Plane) :
    Function.Injective (fderiv ℝ (C.Gt r₀ L) β) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hg := (C.Sc_gs_contDiffAt (r₀ := r₀) hL β).differentiableAt (by simp)
  obtain ⟨c, hc'⟩ := fderiv_ν_comp hg (C.nrm_Sc_gs_pos r₀ L β).ne' w
  have hw' : fderiv ℝ (fun x => ν (Sc r₀ (C.gs L x))) β w = 0 := hw
  rw [hw'] at hc'
  have hd : fderiv ℝ (fun x => Sc r₀ (C.gs L x)) β w = Sc r₀ (fderiv ℝ (C.gs L) β w) := by
    have h2 := (C.gs_contDiffAt hL β).differentiableAt (by simp)
    have : HasFDerivAt (fun x => Sc r₀ (C.gs L x)) ((ScL r₀).comp (fderiv ℝ (C.gs L) β)) β :=
      (ScL r₀).hasFDerivAt.comp β h2.hasFDerivAt
    rw [this.fderiv]; rfl
  rw [hd] at hc'
  have h1 := congrFun hc' 1
  have hz1 : fderiv ℝ (C.gs L) β w 1 = 0 := C.gs_fderiv_one hL β w
  simp [Sc, hz1, gs, gq] at h1
  have hc0 : c = 0 := h1.symm
  rw [hc0, zero_smul, add_zero] at hc'
  have hsq : (Real.sqrt (nrm (Sc r₀ (C.gs L β))))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (C.nrm_Sc_gs_pos r₀ L β)).ne'
  have h2 : Sc r₀ (fderiv ℝ (C.gs L) β w) = 0 :=
    (smul_eq_zero.1 hc'.symm).resolve_left hsq
  have hΞ := (C.Ξ_contDiffAt L β).differentiableAt (by simp)
  have hH := (C.Hh_contDiffAt hL β).differentiableAt (by simp)
  have e : C.gs L = fun x => gL (C.Ξ L x) + C.Hh L x • (![0, 0, 0, 1] : Phase) + ![0, 1, 0, 0] := by
    funext x; ext i; fin_cases i <;> simp [gs, gq, gL_apply]
  have hdg : HasFDerivAt (C.gs L) (gL.comp (fderiv ℝ (C.Ξ L) β) +
      (fderiv ℝ (C.Hh L) β).smulRight (![0, 0, 0, 1] : Phase)) β := by
    rw [e]
    exact ((gL.hasFDerivAt.comp β hΞ.hasFDerivAt).add (hH.hasFDerivAt.smul_const _)).add_const _
  rw [hdg.fderiv] at h2
  have h20 := congrFun h2 0
  have h22 := congrFun h2 2
  simp [Sc, gL_apply] at h20 h22
  have hz : fderiv ℝ (C.Ξ L) β w = 0 := by
    ext i; fin_cases i
    · simpa [hr₀] using h20
    · simpa [hr₀] using h22
  exact (injective_iff_map_eq_zero _).1 (C.Ξ_fderiv_injective hL hc β) w hz
end CircleLift
end
end Twist
end
section
open BirkhoffGlobalSection Set Filter Topology MeasureTheory SphereFlow
open scoped ContDiff Real
namespace Twist
noncomputable section
lemma detP_ne_of_injective {M : Plane →L[ℝ] Plane} (hM : Function.Injective M) : detP M ≠ 0 := by
  intro h0
  by_cases hz : ∀ x, adjv M x = 0
  · -- all entries vanish, so `M e₀ = 0`
    have h00 := hz ![0, 1]
    have h11 := hz ![1, 0]
    have e1 := congrFun h00 0
    have e2 := congrFun h00 1
    simp [adjv] at e1 e2
    have h1 := congrFun h11 1
    simp [adjv] at h1
    have hMz : M (planeCoordinateVector 0) = 0 := by
      ext i; fin_cases i
      · exact e2
      · exact h1
    have := hM (hMz.trans (map_zero M).symm)
    have := congrFun this 0; simp [planeCoordinateVector] at this
  · push Not at hz
    obtain ⟨x, hx⟩ := hz
    have := map_adjv M x
    rw [h0, zero_smul] at this
    exact hx (hM (this.trans (map_zero M).symm))
variable {K : Set Phase}
structure LocalMod (D : PositiveEllipticRationalDisk K) (D' : Plane → Phase) where
  R : Set Plane
  Ropen : IsOpen R
  R0 : (0 : Plane) ∈ R
  Rdisk : ∀ u ∈ R, planeNormSq u < 1
  M : Set Plane
  Mcpt : IsCompact M
  MR : M ⊆ R
  zero : (0 : Plane) ∉ M
  eq_off : ∀ u, u ∉ M → D' u = D.disk u
  smoothM : ∀ u ∈ M, ContDiffAt ℝ ∞ D' u
  sphereM : ∀ u ∈ M, D' u ∈ unitThreeSphere
  immM : ∀ u ∈ M, Function.Injective (fderiv ℝ D' u)
  charM : ∀ u ∈ M, diskCharacteristic D' u ≠ 0
  injM : InjOn D' M
  sepR : ∀ u ∈ M, ∀ v ∈ R, v ∉ M → D' u ≠ D.disk v
  m₁ : ℝ
  m₂ : ℝ
  hm₁ : ∀ v ∈ closedUnitDisk, v ∉ R → m₁ ≤ nrm (D.disk v - D.disk 0)
  hm₂ : ∀ v ∈ closedUnitDisk, m₂ ≤ nrm (D.disk v + D.disk 0)
  near : ∀ u ∈ M, nrm (D' u - D.disk 0) < min (min m₁ m₂) 1
namespace LocalMod
variable {D : PositiveEllipticRationalDisk K} {D' : Plane → Phase} (lm : LocalMod D D')
lemma eq_near {u : Plane} (hu : u ∉ lm.M) : D' =ᶠ[𝓝 u] D.disk := by
  filter_upwards [lm.Mcpt.isClosed.isOpen_compl.mem_nhds hu] with v hv
  exact lm.eq_off v hv
lemma notM_of_circle {u : Plane} (hu : u ∈ unitCircle) : u ∉ lm.M := by
  intro h
  have := lm.Rdisk u (lm.MR h)
  rw [show planeNormSq u = 1 from hu] at this
  linarith
lemma nrm_two_mul (y : Phase) (hy : nrm y = 1) : nrm (y + y) = 4 := by
  simp only [nrm, phaseDot, Pi.add_apply] at hy ⊢; nlinarith [hy]
lemma nrm_sub_le (a b : Phase) : nrm (a - b) ≤ 2 * nrm a + 2 * nrm b := by
  simp only [nrm, phaseDot, Pi.sub_apply]
  nlinarith [sq_nonneg (a 0 + b 0), sq_nonneg (a 1 + b 1), sq_nonneg (a 2 + b 2),
    sq_nonneg (a 3 + b 3)]
include lm in
theorem injective : InjOn D' closedUnitDisk := by
  intro u hu v hv he
  by_cases hum : u ∈ lm.M <;> by_cases hvm : v ∈ lm.M
  · exact lm.injM hum hvm he
  · exfalso
    rw [lm.eq_off v hvm] at he
    by_cases hvR : v ∈ lm.R
    · exact lm.sepR u hum v hvR hvm he
    · have h1 := lm.hm₁ v hv hvR
      have h2 := lm.near u hum
      rw [he] at h2
      have := min_le_left (min lm.m₁ lm.m₂) 1
      have := min_le_left lm.m₁ lm.m₂
      linarith
  · exfalso
    rw [lm.eq_off u hum] at he
    by_cases huR : u ∈ lm.R
    · exact lm.sepR v hvm u huR hum he.symm
    · have h1 := lm.hm₁ u hu huR
      have h2 := lm.near v hvm
      rw [← he] at h2
      have := min_le_left (min lm.m₁ lm.m₂) 1
      have := min_le_left lm.m₁ lm.m₂
      linarith
  · rw [lm.eq_off u hum, lm.eq_off v hvm] at he
    exact D.injective hu hv he
include lm in
theorem antipodal {u v : Plane} (hu : u ∈ closedUnitDisk) (hv : v ∈ closedUnitDisk) :
    D' u = -D' v ↔ u ∈ unitCircle ∧ v ∈ unitCircle ∧ v = -u := by
  have hp : nrm (D.disk 0) = 1 :=
    (mem_sphere_iff _).1 (D.sphere 0 (by simp [closedUnitDisk, planeNormSq]))
  constructor
  swap
  · rintro ⟨hu', hv', rfl⟩
    rw [lm.eq_off u (lm.notM_of_circle hu'), lm.eq_off (-u) (lm.notM_of_circle hv')]
    exact (D.antipodal_fibers u hu (-u) hv).2 ⟨hu', hv', rfl⟩
  intro he
  have hm2 := min_le_right lm.m₁ lm.m₂
  have hmin := min_le_left (min lm.m₁ lm.m₂) 1
  have hmin1 := min_le_right (min lm.m₁ lm.m₂) 1
  have key : ∀ a b : Plane, a ∈ closedUnitDisk → b ∈ closedUnitDisk → a ∈ lm.M →
      D' a = -D' b → False := by
    intro a b ha hb ham hab
    have h1 := lm.near a ham
    have hb' : nrm (D' b + D.disk 0) = nrm (D' a - D.disk 0) := by
      rw [show D' b + D.disk 0 = -(D' a - D.disk 0) by rw [hab]; abel, nrm_neg]
    by_cases hbm : b ∈ lm.M
    · have h2 := lm.near b hbm
      have h3 := nrm_sub_le (D' b + D.disk 0) (D' b - D.disk 0)
      rw [show D' b + D.disk 0 - (D' b - D.disk 0) = D.disk 0 + D.disk 0 by abel,
        nrm_two_mul _ hp, hb'] at h3
      linarith
    · rw [lm.eq_off b hbm] at hb'
      have := lm.hm₂ b hb
      linarith
  by_cases hum : u ∈ lm.M
  · exact (key u v hu hv hum he).elim
  by_cases hvm : v ∈ lm.M
  · exact (key v u hv hu hvm (by rw [he, neg_neg])).elim
  rw [lm.eq_off u hum, lm.eq_off v hvm] at he
  exact (D.antipodal_fibers u hu v hv).1 he
def toPERD : PositiveEllipticRationalDisk K where
  disk := D'
  sphere u hu := by
    by_cases h : u ∈ lm.M
    · exact lm.sphereM u h
    · rw [lm.eq_off u h]; exact D.sphere u hu
  smooth u hu := by
    by_cases h : u ∈ lm.M
    · exact lm.smoothM u h
    · exact (D.smooth u hu).congr_of_eventuallyEq (lm.eq_near h)
  injective := lm.injective
  immersion u hu := by
    by_cases h : u ∈ lm.M
    · exact lm.immM u h
    · rw [(lm.eq_near h).fderiv_eq]; exact D.immersion u hu
  boundary := by
    rw [← D.boundary]
    exact image_congr fun u hu => lm.eq_off u (lm.notM_of_circle hu)
  antipodal_fibers u hu v hv := lm.antipodal hu hv
  positive_boundary u hu := by
    have h := lm.notM_of_circle hu
    rw [(lm.eq_near h).fderiv_eq, lm.eq_off u h]
    exact D.positive_boundary u hu
  characteristic_zero u hu := by
    by_cases h : u ∈ lm.M
    · have hne : u ≠ 0 := fun h0 => lm.zero (h0 ▸ h)
      exact ⟨fun h0 => absurd h0 (lm.charM u h), fun h0 => absurd h0 hne⟩
    · rw [Rounding.diskChar_congr' (lm.eq_near h)]; exact D.characteristic_zero u hu
  elliptic := by
    have hev : diskCharacteristic D' =ᶠ[𝓝 0] diskCharacteristic D.disk := by
      have hopen := lm.Mcpt.isClosed.isOpen_compl
      filter_upwards [hopen.mem_nhds lm.zero] with w hw
      exact Rounding.diskChar_congr' (lm.eq_near hw)
    rw [hev.fderiv_eq]; exact D.elliptic
end LocalMod
end
end Twist
end
section
open BirkhoffGlobalSection Set Filter Topology MeasureTheory SphereFlow Metric
open scoped ContDiff Real
namespace Twist
noncomputable section
open DiskDyn
def bmi (b : Plane) : Plane := (Real.sqrt (1 + planeNormSq b))⁻¹ • b
lemma planeNormSq_bm {a : Plane} (ha : planeNormSq a < 1) :
    planeNormSq (bm a) = planeNormSq a / (1 - planeNormSq a) := by
  have hs : 0 < 1 - planeNormSq a := by linarith
  rw [bm, Rounding.planeNormSq_smul, inv_pow, Real.sq_sqrt hs.le]; field_simp
lemma planeNormSq_bmi (b : Plane) : planeNormSq (bmi b) = planeNormSq b / (1 + planeNormSq b) := by
  have hs : 0 < 1 + planeNormSq b := by have := Rounding.planeNormSq_nonneg b; linarith
  rw [bmi, Rounding.planeNormSq_smul, inv_pow, Real.sq_sqrt hs.le]; field_simp
lemma bmi_bm {a : Plane} (ha : planeNormSq a < 1) : bmi (bm a) = a := by
  have hs : 0 < 1 - planeNormSq a := by linarith
  have h1 : 1 + planeNormSq (bm a) = (1 - planeNormSq a)⁻¹ := by
    rw [planeNormSq_bm ha]; field_simp; ring
  rw [bmi, h1, Real.sqrt_inv, inv_inv, bm, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hs).ne',
    one_smul]
lemma bm_bmi (b : Plane) : bm (bmi b) = b := by
  have hs : 0 < 1 + planeNormSq b := by have := Rounding.planeNormSq_nonneg b; linarith
  have h1 : 1 - planeNormSq (bmi b) = (1 + planeNormSq b)⁻¹ := by
    rw [planeNormSq_bmi]; field_simp; ring
  rw [bm, h1, Real.sqrt_inv, inv_inv, bmi, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hs).ne',
    one_smul]
lemma bm_contDiffAt {a : Plane} (ha : planeNormSq a < 1) : ContDiffAt ℝ ∞ bm a := by
  have hs : (1 : ℝ) - planeNormSq a ≠ 0 := by linarith
  have h1 : ContDiffAt ℝ ∞ (fun a => Real.sqrt (1 - planeNormSq a)) a :=
    (contDiffAt_const.sub planeNormSq_contDiff.contDiffAt).sqrt hs
  exact (h1.inv (Real.sqrt_pos.2 (by linarith)).ne').smul
    (contDiffAt_id : ContDiffAt ℝ ∞ (id : Plane → Plane) a)
lemma bmi_contDiff : ContDiff ℝ ∞ bmi := by
  rw [contDiff_iff_contDiffAt]; intro b
  have hs : (1 : ℝ) + planeNormSq b ≠ 0 := by have := Rounding.planeNormSq_nonneg b; linarith
  have h1 : ContDiffAt ℝ ∞ (fun b => Real.sqrt (1 + planeNormSq b)) b :=
    (contDiffAt_const.add planeNormSq_contDiff.contDiffAt).sqrt hs
  have hpos : 0 < 1 + planeNormSq b := by have := Rounding.planeNormSq_nonneg b; linarith
  exact (h1.inv (Real.sqrt_pos.2 hpos).ne').smul
    (contDiffAt_id : ContDiffAt ℝ ∞ (id : Plane → Plane) b)
lemma bm_fderiv_injective {a : Plane} (ha : planeNormSq a < 1) :
    Function.Injective (fderiv ℝ bm a) := by
  have hb := (bm_contDiffAt ha).differentiableAt (by simp)
  have hi := (bmi_contDiff.contDiffAt (x := bm a)).differentiableAt (by simp)
  have hev : bmi ∘ bm =ᶠ[𝓝 a] id := by
    have hc : ContinuousAt planeNormSq a := planeNormSq_contDiff.continuous.continuousAt
    filter_upwards [hc.eventually (gt_mem_nhds ha)] with x hx
    exact bmi_bm hx
  have h1 := hi.hasFDerivAt.comp a hb.hasFDerivAt
  have h2 := (hasFDerivAt_id (𝕜 := ℝ) a).congr_of_eventuallyEq hev
  have heq := h1.unique h2
  intro v w hvw
  have := congrArg (fun L : Plane →L[ℝ] Plane => L v) heq
  have h3 := congrArg (fun L : Plane →L[ℝ] Plane => L w) heq
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.id_apply] at this h3
  rw [← this, ← h3, hvw]
lemma nrm_sub_expand (a b : Phase) : nrm (a - b) = nrm a - 2 * phaseDot a b + nrm b := by
  simp only [nrm, phaseDot, Pi.sub_apply]; ring
lemma ν_gq_near (x : Plane) (t : ℝ) : nrm (ν (gq x t) - p0pt) ≤ planeNormSq x + t ^ 2 := by
  set N := nrm (gq x t)
  have hN : N = planeNormSq x + 1 + t ^ 2 := nrm_gq x t
  have hN1 : 1 ≤ N := by rw [hN]; have := Rounding.planeNormSq_nonneg x; nlinarith [sq_nonneg t]
  set s := Real.sqrt N
  have hs : s ^ 2 = N := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hN1
  have hs0 : s ≠ 0 := by linarith
  have h1 : nrm (ν (gq x t)) = 1 := (mem_sphere_iff _).1 (ν_mem (by linarith))
  have h2 : phaseDot (ν (gq x t)) p0pt = s⁻¹ := by
    simp [ν, phaseDot, p0pt, gq]; rfl
  have h3 : nrm p0pt = 1 := by simp [nrm, phaseDot, p0pt]
  rw [nrm_sub_expand, h1, h2, h3]
  have key : 2 - 2 * s⁻¹ ≤ s ^ 2 - 1 := by
    have : s⁻¹ ≥ 0 := by positivity
    have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
    nlinarith [sq_nonneg (s - 1), hinv]
  have : planeNormSq x + t ^ 2 = s ^ 2 - 1 := by rw [hs, hN]; ring
  linarith
variable {K : Set Phase}
structure TwistSetup (D : PositiveEllipticRationalDisk K) where
  cc : CenterChart D
  gc : GChart D.disk (1 / 2)
  ρ : ℝ
  hρ : 0 < ρ
  hρ1 : ρ ≤ 1 / 2
  hball : closedBall (0 : Plane) ρ ⊆ gc.V
  hW : ∀ a ∈ closedBall (0 : Plane) ρ, gc.σ a ∈ cc.W
  m₁ : ℝ
  m₂ : ℝ
  hm₁pos : 0 < m₁
  hm₂pos : 0 < m₂
  hm₁ : ∀ v ∈ closedUnitDisk, v ∉ gc.U ∩ Fp D.disk ⁻¹' ball 0 ρ → m₁ ≤ nrm (D.disk v - D.disk 0)
  hm₂ : ∀ v ∈ closedUnitDisk, m₂ ≤ nrm (D.disk v + D.disk 0)
namespace TwistSetup
variable {D : PositiveEllipticRationalDisk K} (S : TwistSetup D)
def R : Set Plane := S.gc.U ∩ Fp D.disk ⁻¹' ball 0 S.ρ
lemma hE (_S : TwistSetup D) : ECentre D.disk (1 / 2) :=
  SphereFlow.PositiveEllipticRationalDisk.ecentre D
lemma R_open : IsOpen S.R := by
  have hc : ContinuousOn (Fp D.disk) S.gc.U := fun u hu =>
    (Fp_contDiffAt S.hE (S.gc.subr hu)).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage S.gc.isOpen isOpen_ball
lemma zero_mem_R : (0 : Plane) ∈ S.R :=
  ⟨S.gc.zero, by rw [mem_preimage, Fp_zero S.hE]; exact mem_ball_self S.hρ⟩
lemma R_W {u : Plane} (hu : u ∈ S.R) : u ∈ S.cc.W := by
  have := S.hW _ (ball_subset_closedBall hu.2)
  rwa [S.gc.left u hu.1] at this
lemma R_disk {u : Plane} (hu : u ∈ S.R) : planeNormSq u < 1 := by
  have h := S.gc.subr hu.1
  rw [mem_ball, dist_zero_right] at h
  have := Rounding.planeNormSq_le_two_sq_norm u
  nlinarith [norm_nonneg u]
lemma Fp_lt {u : Plane} (hu : u ∈ S.R) : planeNormSq (Fp D.disk u) < 1 := by
  have h := hu.2
  rw [mem_preimage, mem_ball, dist_zero_right] at h
  have := Rounding.planeNormSq_le_two_sq_norm (Fp D.disk u)
  have := S.hρ1
  nlinarith [norm_nonneg (Fp D.disk u)]
lemma Fp_eq_φ {u : Plane} (huW : u ∈ S.cc.W) : Fp D.disk u = S.cc.φ u := by
  have hp : nrm (D.disk 0) = 1 := S.hE.p_nrm
  ext i; fin_cases i
  · simp [Fp, Dt, πL_apply, S.cc.eq u huW, LuA_apply, Lu_apply, LuAdj_LuFun hp, model]
  · simp [Fp, Dt, πL_apply, S.cc.eq u huW, LuA_apply, Lu_apply, LuAdj_LuFun hp, model]
lemma disk_eq_model {u : Plane} (hu : u ∈ S.R) :
    D.disk u = Lu (D.disk 0) (model (Fp D.disk u)) := by
  rw [S.Fp_eq_φ (S.R_W hu)]; exact S.cc.eq u (S.R_W hu)
end TwistSetup
end
end Twist
end
section
open BirkhoffGlobalSection Set Filter Topology MeasureTheory SphereFlow Metric
open scoped ContDiff Real
namespace Twist
noncomputable section
open DiskDyn
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K}
namespace TwistSetup
structure Params (S : TwistSetup D) where
  C : CircleLift
  L : ℝ
  r₀ : ℝ
  hL : 6 ≤ L
  hc : cL L ≤ C.m / 2
  hr₀ : 0 < r₀
  hsmall : (L + 2) * r₀ ≤ S.ρ / 2
  MH : ℝ
  hMH : ∀ β : Plane, rad β ≤ L + 2 → |C.Hh L β| ≤ MH
  hnear : r₀ ^ 2 * (L + 2) ^ 2 + r₀ ^ 4 * MH ^ 2 < min (min S.m₁ S.m₂) 1
variable {S : TwistSetup D} (p : Params S)
namespace Params
def ψ (a : Plane) : Plane := p.r₀⁻¹ • bm a
def Ann : Set Plane := {β | 2 ≤ rad β ∧ rad β ≤ p.L + 2}
def A : Set Plane := (fun β => bmi (p.r₀ • β)) '' p.Ann
def M : Set Plane := S.gc.σ '' p.A
def Dtw (u : Plane) : Phase :=
  open Classical in
  if u ∈ S.R then Lu (D.disk 0) (p.C.Gt p.r₀ p.L (p.ψ (Fp D.disk u))) else D.disk u
lemma rad_continuous : Continuous rad :=
  Real.continuous_sqrt.comp planeNormSq_contDiff.continuous
lemma Ann_compact : IsCompact p.Ann := by
  have hc : IsClosed p.Ann :=
    (isClosed_le continuous_const rad_continuous).inter (isClosed_le rad_continuous continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨p.L + 2, fun β hβ => ?_⟩
  rw [mem_closedBall, dist_zero_right]
  have h1 := Rounding.sq_norm_le_planeNormSq β
  have h2 : rad β ^ 2 = planeNormSq β := Real.sq_sqrt (Rounding.planeNormSq_nonneg β)
  have h3 := hβ.2
  have h4 : 0 ≤ rad β := Real.sqrt_nonneg _
  nlinarith [norm_nonneg β]
lemma A_compact : IsCompact p.A :=
  p.Ann_compact.image (bmi_contDiff.continuous.comp (continuous_const_smul p.r₀))
lemma A_small {a : Plane} (ha : a ∈ p.A) : a ∈ closedBall (0 : Plane) (S.ρ / 2) := by
  obtain ⟨β, hβ, rfl⟩ := ha
  rw [mem_closedBall, dist_zero_right]
  have h1 := Rounding.sq_norm_le_planeNormSq (bmi (p.r₀ • β))
  have h2 : planeNormSq (bmi (p.r₀ • β)) ≤ planeNormSq (p.r₀ • β) := by
    rw [planeNormSq_bmi]
    have h0 := Rounding.planeNormSq_nonneg (p.r₀ • β)
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h3 : planeNormSq (p.r₀ • β) = p.r₀ ^ 2 * rad β ^ 2 := by
    rw [Rounding.planeNormSq_smul, planeNormSq_eq_rad_sq]
  have h4 : p.r₀ * rad β ≤ S.ρ / 2 := by
    have := p.hsmall; have := hβ.2; have := p.hr₀
    nlinarith
  have h5 : 0 ≤ p.r₀ * rad β := mul_nonneg p.hr₀.le (Real.sqrt_nonneg _)
  have hρ := S.hρ
  nlinarith [norm_nonneg (bmi (p.r₀ • β))]
lemma A_V {a : Plane} (ha : a ∈ p.A) : a ∈ S.gc.V :=
  S.hball (closedBall_subset_closedBall (by linarith [S.hρ]) (p.A_small ha))
lemma mem_A_iff {a : Plane} (ha : planeNormSq a < 1) :
    a ∈ p.A ↔ 2 ≤ rad (p.ψ a) ∧ rad (p.ψ a) ≤ p.L + 2 := by
  constructor
  · rintro ⟨β, hβ, rfl⟩
    have : p.ψ (bmi (p.r₀ • β)) = β := by
      simp [ψ, bm_bmi, smul_smul, inv_mul_cancel₀ p.hr₀.ne']
    rw [this]; exact hβ
  · intro h
    refine ⟨p.ψ a, h, ?_⟩
    simp only [ψ, smul_smul, mul_inv_cancel₀ p.hr₀.ne', one_smul, bmi_bm ha]
lemma M_compact : IsCompact p.M :=
  p.A_compact.image_of_continuousOn fun a ha =>
    (S.gc.smooth a (p.A_V ha)).continuousAt.continuousWithinAt
lemma M_R {u : Plane} (hu : u ∈ p.M) : u ∈ S.R := by
  obtain ⟨a, ha, rfl⟩ := hu
  refine ⟨S.gc.σ_mem (p.A_V ha), ?_⟩
  rw [mem_preimage, S.gc.F_σ (p.A_V ha), mem_ball]
  have := p.A_small ha
  rw [mem_closedBall] at this
  linarith [S.hρ]
lemma Fp_mem_A {u : Plane} (hu : u ∈ p.M) : Fp D.disk u ∈ p.A := by
  obtain ⟨a, ha, rfl⟩ := hu
  rw [S.gc.F_σ (p.A_V ha)]; exact ha
lemma mem_M_of {u : Plane} (hu : u ∈ S.R) (ha : Fp D.disk u ∈ p.A) : u ∈ p.M :=
  ⟨_, ha, S.gc.left u hu.1⟩
lemma zero_not_mem : (0 : Plane) ∉ p.M := by
  intro h
  have ha := p.Fp_mem_A h
  rw [Fp_zero S.hE] at ha
  have hlt : planeNormSq (0 : Plane) < 1 := by simp [planeNormSq]
  rw [p.mem_A_iff hlt] at ha
  have : rad (p.ψ 0) = 0 := by simp [ψ, bm, rad, planeNormSq]
  linarith [ha.1]
lemma Dtw_of_R {u : Plane} (hu : u ∈ S.R) :
    p.Dtw u = Lu (D.disk 0) (p.C.Gt p.r₀ p.L (p.ψ (Fp D.disk u))) := by
  simp [Dtw, hu]
lemma eq_off (u : Plane) (hu : u ∉ p.M) : p.Dtw u = D.disk u := by
  by_cases hR : u ∈ S.R
  · rw [p.Dtw_of_R hR, S.disk_eq_model hR]
    have hlt := S.Fp_lt hR
    have hA : Fp D.disk u ∉ p.A := fun h => hu (p.mem_M_of hR h)
    rw [p.mem_A_iff hlt] at hA
    have h' : rad (p.ψ (Fp D.disk u)) ≤ 2 ∨ p.L + 2 ≤ rad (p.ψ (Fp D.disk u)) := by
      by_contra hc; push Not at hc; exact hA ⟨hc.1.le, hc.2.le⟩
    congr 1
    exact p.C.Gt_eq_model p.hr₀.ne' p.hL hlt h'
  · simp [Dtw, hR]
def G (u : Plane) : Phase := Lu (D.disk 0) (p.C.Gt p.r₀ p.L (p.ψ (Fp D.disk u)))
lemma Dtw_eventually {u : Plane} (hu : u ∈ S.R) : p.Dtw =ᶠ[𝓝 u] p.G := by
  filter_upwards [S.R_open.mem_nhds hu] with v hv
  exact p.Dtw_of_R hv
lemma ψFp_contDiffAt {u : Plane} (hu : u ∈ S.R) : ContDiffAt ℝ ∞ (fun v => p.ψ (Fp D.disk v)) u := by
  have hF := Fp_contDiffAt S.hE (S.gc.subr hu.1)
  have hb := bm_contDiffAt (S.Fp_lt hu)
  exact (ContDiffAt.comp (g := bm) u hb hF).const_smul _
lemma G_contDiffAt {u : Plane} (hu : u ∈ S.R) : ContDiffAt ℝ ∞ p.G u :=
  (Lu (D.disk 0)).contDiff.contDiffAt.comp u
    (ContDiffAt.comp (g := p.C.Gt p.r₀ p.L) u (p.C.Gt_contDiffAt p.hL _) (p.ψFp_contDiffAt hu))
lemma Fp_fderiv_injective {u : Plane} (hu : u ∈ S.gc.U) :
    Function.Injective (fderiv ℝ (Fp D.disk) u) := by
  have hF := (Fp_contDiffAt S.hE (S.gc.subr hu)).differentiableAt (by simp)
  have hV : Fp D.disk u ∈ S.gc.V := ⟨u, hu, rfl⟩
  have hσ := (S.gc.smooth _ hV).differentiableAt (by simp)
  have hev : S.gc.σ ∘ Fp D.disk =ᶠ[𝓝 u] id := by
    filter_upwards [S.gc.isOpen.mem_nhds hu] with v hv
    exact S.gc.left v hv
  have h1 := hσ.hasFDerivAt.comp u hF.hasFDerivAt
  have h2 := (hasFDerivAt_id (𝕜 := ℝ) u).congr_of_eventuallyEq hev
  have heq := h1.unique h2
  intro v w hvw
  have := congrArg (fun L : Plane →L[ℝ] Plane => L v) heq
  have h3 := congrArg (fun L : Plane →L[ℝ] Plane => L w) heq
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.id_apply] at this h3
  rw [← this, ← h3, hvw]
lemma ψFp_fderiv_injective {u : Plane} (hu : u ∈ S.R) :
    Function.Injective (fderiv ℝ (fun v => p.ψ (Fp D.disk v)) u) := by
  have hF := (Fp_contDiffAt S.hE (S.gc.subr hu.1)).differentiableAt (by simp)
  have hb := (bm_contDiffAt (S.Fp_lt hu)).differentiableAt (by simp)
  have hd : fderiv ℝ (fun v => p.ψ (Fp D.disk v)) u =
      p.r₀⁻¹ • ((fderiv ℝ bm (Fp D.disk u)).comp (fderiv ℝ (Fp D.disk) u)) := by
    have := ((hb.hasFDerivAt.comp u hF.hasFDerivAt).const_smul p.r₀⁻¹)
    exact this.fderiv
  rw [hd]
  intro v w hvw
  simp only [smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply] at hvw
  have h1 := smul_right_injective Plane (inv_ne_zero p.hr₀.ne') hvw
  exact Fp_fderiv_injective hu.1 (bm_fderiv_injective (S.Fp_lt hu) h1)
lemma Lu_injective : Function.Injective (Lu (D.disk 0)) := by
  intro x y h
  have hp : nrm (D.disk 0) = 1 := (SphereFlow.PositiveEllipticRationalDisk.ecentre D).p_nrm
  have := congrArg (LuAdj (D.disk 0)) h
  rwa [Lu_apply, Lu_apply, LuAdj_LuFun hp, LuAdj_LuFun hp] at this
lemma ψ_ne_zero {u : Plane} (hu : u ∈ p.M) : p.ψ (Fp D.disk u) ≠ 0 := by
  have ha := p.Fp_mem_A hu
  rw [p.mem_A_iff (S.Fp_lt (p.M_R hu))] at ha
  intro h0
  have : rad (p.ψ (Fp D.disk u)) = 0 := by rw [h0]; simp [rad, planeNormSq]
  linarith [ha.1]
def localMod : LocalMod D p.Dtw where
  R := S.R
  Ropen := S.R_open
  R0 := S.zero_mem_R
  Rdisk u hu := S.R_disk hu
  M := p.M
  Mcpt := p.M_compact
  MR u hu := p.M_R hu
  zero := p.zero_not_mem
  eq_off := p.eq_off
  smoothM u hu := (p.G_contDiffAt (p.M_R hu)).congr_of_eventuallyEq (p.Dtw_eventually (p.M_R hu))
  sphereM u hu := by
    rw [p.Dtw_of_R (p.M_R hu), mem_sphere_iff, Lu_apply, LuFun_nrm, S.hE.p_nrm, one_mul,
      CircleLift.Gt]
    exact (mem_sphere_iff _).1 (ν_mem (p.C.nrm_Sc_gs_pos _ _ _).ne')
  immM u hu := by
    have hR := p.M_R hu
    rw [(p.Dtw_eventually hR).fderiv_eq]
    have hψ := (p.ψFp_contDiffAt hR).differentiableAt (by simp)
    have hGt := (p.C.Gt_contDiffAt (r₀ := p.r₀) p.hL (p.ψ (Fp D.disk u))).differentiableAt (by simp)
    have hd : fderiv ℝ p.G u = (Lu (D.disk 0)).comp ((fderiv ℝ (p.C.Gt p.r₀ p.L)
        (p.ψ (Fp D.disk u))).comp (fderiv ℝ (fun v => p.ψ (Fp D.disk v)) u)) := by
      have := (Lu (D.disk 0)).hasFDerivAt.comp u (hGt.hasFDerivAt.comp u hψ.hasFDerivAt)
      exact this.fderiv
    rw [hd]
    intro v w hvw
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at hvw
    exact p.ψFp_fderiv_injective hR
      (p.C.Gt_immersion p.hr₀.ne' p.hL p.hc _ ((Lu_injective (D := D)) hvw))
  charM u hu := by
    have hR := p.M_R hu
    rw [Rounding.diskChar_congr' (p.Dtw_eventually hR)]
    have hψ := (p.ψFp_contDiffAt hR).differentiableAt (by simp)
    have hGt := (p.C.Gt_contDiffAt (r₀ := p.r₀) p.hL (p.ψ (Fp D.disk u))).differentiableAt (by simp)
    have hcomp : DifferentiableAt ℝ (fun v => p.C.Gt p.r₀ p.L (p.ψ (Fp D.disk v))) u :=
      DifferentiableAt.comp (g := p.C.Gt p.r₀ p.L) (f := fun v => p.ψ (Fp D.disk v)) u hGt hψ
    rw [show p.G = fun v => Lu (D.disk 0) (p.C.Gt p.r₀ p.L (p.ψ (Fp D.disk v))) from rfl,
      diskChar_Lu S.hE.p_nrm hcomp]
    have hc := diskChar_comp (f := p.C.Gt p.r₀ p.L) (ψ := fun v => p.ψ (Fp D.disk v)) hGt hψ
    rw [show (fun v => p.C.Gt p.r₀ p.L (p.ψ (Fp D.disk v))) =
      p.C.Gt p.r₀ p.L ∘ fun v => p.ψ (Fp D.disk v) from rfl, hc]
    intro h0
    have hdet := detP_ne_of_injective (p.ψFp_fderiv_injective hR)
    exact p.C.Gt_char_ne p.hr₀.ne' p.hL p.hc (p.ψ_ne_zero hu) (adjv_injective hdet h0)
  injM u hu v hv he := by
    rw [p.Dtw_of_R (p.M_R hu), p.Dtw_of_R (p.M_R hv)] at he
    have h1 := p.C.Gt_injective p.hr₀.ne' p.hL p.hc ((Lu_injective (D := D)) he)
    have h2 : bm (Fp D.disk u) = bm (Fp D.disk v) := by
      have := congrArg (fun x => p.r₀ • x) h1
      simpa [ψ, smul_smul, mul_inv_cancel₀ p.hr₀.ne'] using this
    have h3 : Fp D.disk u = Fp D.disk v := by
      rw [← bmi_bm (S.Fp_lt (p.M_R hu)), h2, bmi_bm (S.Fp_lt (p.M_R hv))]
    rw [← S.gc.left u (p.M_R hu).1, h3, S.gc.left v (p.M_R hv).1]
  sepR u hu v hv hvm he := by
    rw [p.Dtw_of_R (p.M_R hu), S.disk_eq_model hv] at he
    have h1 := p.C.Gt_eq_model_rad p.hr₀ (S.Fp_lt hv) ((Lu_injective (D := D)) he)
    apply hvm
    apply p.mem_M_of hv
    rw [p.mem_A_iff (S.Fp_lt hv)]
    have ha := p.Fp_mem_A hu
    rw [p.mem_A_iff (S.Fp_lt (p.M_R hu))] at ha
    have hψv : rad (p.ψ (Fp D.disk v)) = p.r₀⁻¹ * rad (bm (Fp D.disk v)) := by
      simp only [ψ]; exact rad_smul (inv_nonneg.2 p.hr₀.le) _
    have : rad (p.ψ (Fp D.disk v)) = rad (p.ψ (Fp D.disk u)) := by
      rw [hψv, h1, ← mul_assoc, inv_mul_cancel₀ p.hr₀.ne', one_mul]
    rw [this]; exact ha
  m₁ := S.m₁
  m₂ := S.m₂
  hm₁ := S.hm₁
  hm₂ := S.hm₂
  near u hu := by
    have hR := p.M_R hu
    have hp : nrm (D.disk 0) = 1 := S.hE.p_nrm
    rw [p.Dtw_of_R hR]
    have e : Lu (D.disk 0) (p.C.Gt p.r₀ p.L (p.ψ (Fp D.disk u))) - D.disk 0 =
        Lu (D.disk 0) (p.C.Gt p.r₀ p.L (p.ψ (Fp D.disk u))) - Lu (D.disk 0) p0pt := by
      rw [Lu_apply (D.disk 0) p0pt, LuFun_p0]
    rw [e, SphereFlow.ModData.nrm_Lu_sub _ _ _ hp, CircleLift.Gt_eq]
    refine lt_of_le_of_lt (ν_gq_near _ _) (lt_of_le_of_lt ?_ p.hnear)
    set β := p.ψ (Fp D.disk u)
    have ha := p.Fp_mem_A hu
    rw [p.mem_A_iff (S.Fp_lt hR)] at ha
    have h1 : planeNormSq (p.r₀ • p.C.Ξ p.L β) = p.r₀ ^ 2 * rad β ^ 2 := by
      rw [Rounding.planeNormSq_smul, p.C.planeNormSq_Ξ, planeNormSq_eq_rad_sq]
    have h2 : |p.C.Hh p.L β| ≤ p.MH := p.hMH β ha.2
    have hr0 : 0 ≤ rad β := Real.sqrt_nonneg _
    have hMH0 : 0 ≤ p.MH := (abs_nonneg _).trans h2
    have h3 : (p.C.Hh p.L β) ^ 2 ≤ p.MH ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [h1, mul_pow, show (p.r₀ ^ 2) ^ 2 = p.r₀ ^ 4 by ring]
    have h4 : rad β ^ 2 ≤ (p.L + 2) ^ 2 := pow_le_pow_left₀ hr0 ha.2 2
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg p.r₀)
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ p.r₀ ^ 4)
    linarith
def twisted : PositiveEllipticRationalDisk K := p.localMod.toPERD
lemma twisted_disk : p.twisted.disk = p.Dtw := rfl
end Params
end TwistSetup
end
end Twist
end
section
open BirkhoffGlobalSection Set Filter Topology MeasureTheory SphereFlow Metric
open scoped ContDiff Real
namespace Twist
noncomputable section
open DiskDyn
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K}
lemma exists_L {m : ℝ} (hm : 0 < m) : ∃ L : ℝ, 6 ≤ L ∧ cL L ≤ m / 2 := by
  have h1 : 0 < 18 / m := by positivity
  have hL : 6 ≤ 6 + 18 / m := by linarith
  refine ⟨6 + 18 / m, hL, (cL_le hL).trans ?_⟩
  have h2 : 18 / m ≤ (6 + 18 / m - 1) ^ 2 - 16 := by nlinarith
  rw [div_le_iff₀ (by nlinarith)]
  have : (9 : ℝ) = m / 2 * (18 / m) := by field_simp; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)
lemma exists_MH (C : CircleLift) {L : ℝ} (hL : 6 ≤ L) :
    ∃ MH : ℝ, ∀ β : Plane, rad β ≤ L + 2 → |C.Hh L β| ≤ MH := by
  set B := {β : Plane | rad β ≤ L + 2}
  have hB : IsCompact B := by
    have hc : IsClosed B := isClosed_le TwistSetup.Params.rad_continuous continuous_const
    refine Metric.isCompact_of_isClosed_isBounded hc ?_
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨L + 2, fun β hβ => ?_⟩
    rw [mem_closedBall, dist_zero_right]
    have h1 := Rounding.sq_norm_le_planeNormSq β
    have h2 : rad β ^ 2 = planeNormSq β := Real.sq_sqrt (Rounding.planeNormSq_nonneg β)
    have h4 : 0 ≤ rad β := Real.sqrt_nonneg _
    have h3 : rad β ≤ L + 2 := hβ
    nlinarith [norm_nonneg β]
  have hc : ContinuousOn (fun β => |C.Hh L β|) B := fun β _ =>
    (C.Hh_contDiffAt hL β).continuousAt.abs.continuousWithinAt
  obtain ⟨MH, hMH⟩ := hB.exists_bound_of_continuousOn hc
  exact ⟨MH, fun β hβ => by have := hMH β hβ; simpa using this⟩
namespace TwistSetup
end TwistSetup
end
end Twist
end
section
open BirkhoffGlobalSection Set Filter Topology Planar
open scoped ContDiff NNReal
namespace Planar.LField
noncomputable section
variable {V : LField} (hFl : ContDiff ℝ ∞ fun p : ℝ × ℂ => V.Fl p.1 p.2)
lemma Fl_neg_Fl (t : ℝ) (z : ℂ) : V.Fl (-t) (V.Fl t z) = z := by
  rw [← V.Fl_add, add_neg_cancel, V.Fl_zero]
include hFl in
lemma Fl_t_contDiff (t : ℝ) : ContDiff ℝ ∞ (V.Fl t) :=
  hFl.comp (contDiff_const.prodMk contDiff_id)
include hFl in
lemma Fl_t_hasFDerivAt (t : ℝ) (z : ℂ) : HasFDerivAt (V.Fl t) (fderiv ℝ (V.Fl t) z) z :=
  ((Fl_t_contDiff hFl t).differentiable (by simp) z).hasFDerivAt
include hFl in
lemma Fl_fderiv_injective (t : ℝ) (z : ℂ) : Function.Injective (fderiv ℝ (V.Fl t) z) := by
  have h1 := Fl_t_hasFDerivAt hFl t z
  have h2 := Fl_t_hasFDerivAt hFl (-t) (V.Fl t z)
  have h3 := h2.comp z h1
  have hid : (V.Fl (-t) ∘ V.Fl t) = id := funext fun z => Fl_neg_Fl t z
  rw [hid] at h3
  have heq := h3.unique (hasFDerivAt_id (𝕜 := ℝ) z)
  intro v w hvw
  have := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) heq
  have h4 := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) heq
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.id_apply] at this h4
  rw [← this, ← h4, hvw]
include hFl in
lemma Fl_fderiv_X (t : ℝ) (z : ℂ) : fderiv ℝ (V.Fl t) z (V.X z) = V.X (V.Fl t z) := by
  have h1 := Fl_t_hasFDerivAt hFl t z
  have h1' : HasFDerivAt (V.Fl t) (fderiv ℝ (V.Fl t) z) (V.Fl 0 z) := by rw [V.Fl_zero]; exact h1
  have h3 : HasDerivAt (fun s => V.Fl t (V.Fl s z)) (fderiv ℝ (V.Fl t) z (V.X (V.Fl 0 z))) 0 :=
    h1'.comp_hasDerivAt (0 : ℝ) (V.Fl_deriv z 0)
  have h4 : HasDerivAt (fun s => V.Fl t (V.Fl s z)) (V.X (V.Fl (0 + t) z)) 0 := by
    have := (V.Fl_deriv z (0 + t)).comp_add_const 0 t
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun s => (V.Fl_add s t z).symm)
  have := h3.unique h4
  rwa [V.Fl_zero, zero_add] at this
include hFl in
lemma Fl_curve_hasDerivAt {τ : ℝ → ℝ} {c : ℝ → ℂ} {θ τ' : ℝ} {c' : ℂ}
    (hτ : HasDerivAt τ τ' θ) (hc : HasDerivAt c c' θ) :
    HasDerivAt (fun θ => V.Fl (τ θ) (c θ))
      (τ' • V.X (V.Fl (τ θ) (c θ)) + fderiv ℝ (V.Fl (τ θ)) (c θ) c') θ := by
  set p₀ : ℝ × ℂ := (τ θ, c θ)
  have hJ := ((hFl.differentiable (by simp)) p₀).hasFDerivAt
  have hpath : HasDerivAt (fun θ => ((τ θ, c θ) : ℝ × ℂ)) (τ', c') θ := hτ.prodMk hc
  have h1 := hJ.comp_hasDerivAt θ hpath
  have ht : fderiv ℝ (fun p : ℝ × ℂ => V.Fl p.1 p.2) p₀ ((1 : ℝ), (0 : ℂ)) =
      V.X (V.Fl (τ θ) (c θ)) := by
    have hline : HasDerivAt (fun s : ℝ => ((s, c θ) : ℝ × ℂ)) ((1 : ℝ), (0 : ℂ)) (τ θ) :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h2 := hJ.comp_hasDerivAt (τ θ) hline
    exact h2.unique (V.Fl_deriv (c θ) (τ θ))
  have hz : ∀ v : ℂ, fderiv ℝ (fun p : ℝ × ℂ => V.Fl p.1 p.2) p₀ ((0 : ℝ), v) =
      fderiv ℝ (V.Fl (τ θ)) (c θ) v := by
    intro v
    have hlin : HasFDerivAt (fun z : ℂ => ((τ θ, z) : ℝ × ℂ))
        ((0 : ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℂ)) (c θ) :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have h2 := hJ.comp (c θ) hlin
    have h3 := (Fl_t_hasFDerivAt hFl (τ θ) (c θ))
    have := h2.unique h3
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) this
    simpa using this
  have hsplit : ((τ', c') : ℝ × ℂ) = τ' • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), c') := by
    ext <;> simp
  refine h1.congr_deriv ?_
  rw [hsplit, map_add, map_smul, ht, hz]
include hFl in
theorem exitPt_curve_deriv_ne (S : V.SourceDisk) {c : ℝ → ℂ} {θ : ℝ} {c' : ℂ}
    (hc : HasDerivAt c c' θ) (hcr : ∃ t, ‖V.Fl t (c θ)‖ = S.R)
    (htr : ∀ μ : ℝ, c' ≠ μ • V.X (c θ)) {d : ℂ}
    (hd : HasDerivAt (fun θ => S.exitPt (c θ)) d θ) : d ≠ 0 := by
  have hτ : HasDerivAt (fun θ => S.exitTime (c θ))
      (fderiv ℝ S.exitTime (c θ) c') θ := by
    have := ((S.exitTime_contDiffAt hFl hcr).differentiableAt (by simp)).hasFDerivAt
    exact this.comp_hasDerivAt θ hc
  have h1 := Fl_curve_hasDerivAt hFl hτ hc
  have h2 := hd.unique h1
  intro h0
  rw [h0] at h2
  set τ' := fderiv ℝ S.exitTime (c θ) c'
  rw [← Fl_fderiv_X hFl, ← map_smul, ← map_add] at h2
  have h3 := (injective_iff_map_eq_zero _).1 (Fl_fderiv_injective hFl _ (c θ)) _ h2.symm
  apply htr (-τ')
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right h3
end
end Planar.LField
end
section
open BirkhoffGlobalSection Set Filter Topology Planar
open scoped ContDiff NNReal Real
namespace DiskDyn
noncomputable section
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K}
namespace LeafData
variable (L : LeafData D)
lemma s₀e_hasDerivAt (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => (L.s₀ : ℂ) * Complex.exp (θ * Complex.I))
      ((L.s₀ : ℂ) * (Complex.exp (θ * Complex.I) * Complex.I)) θ := by
  have h0 : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 θ := by
    simpa using (hasDerivAt_id (𝕜 := ℝ) θ).ofReal_comp
  have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * Complex.I) Complex.I θ := by
    simpa using h0.mul_const Complex.I
  exact (h1.cexp).const_mul _
lemma st_hasDerivAt (θ : ℝ) :
    HasDerivAt L.st (fderiv ℝ L.li.g ((L.s₀ : ℂ) * Complex.exp (θ * Complex.I))
      ((L.s₀ : ℂ) * (Complex.exp (θ * Complex.I) * Complex.I))) θ := by
  have hg := ((L.li.smooth ((L.s₀ : ℂ) * Complex.exp (θ * Complex.I))
    (by rw [L.norm_s₀e]; exact L.hs₀s)).differentiableAt (by simp)).hasFDerivAt
  exact hg.comp_hasDerivAt θ (L.s₀e_hasDerivAt θ)
lemma st_transverse (θ : ℝ) (μ : ℝ) :
    fderiv ℝ L.li.g ((L.s₀ : ℂ) * Complex.exp (θ * Complex.I))
      ((L.s₀ : ℂ) * (Complex.exp (θ * Complex.I) * Complex.I)) ≠ μ • L.V.X (L.st θ) := by
  intro h
  have hW : eC (L.st θ) ∈ L.cc.W := (L.li.inW _ (by rw [L.norm_s₀e]; exact L.hs₀s)).1
  have hψ := L.cc.ψ_hasFDerivAt hW
  have h1 := hψ.comp_hasDerivAt θ (L.st_hasDerivAt θ)
  have h2 : (L.cc.ψ ∘ L.st) = fun θ : ℝ => (L.s₀ : ℂ) * Complex.exp (θ * Complex.I) :=
    funext fun θ => L.ψ_st θ
  rw [h2] at h1
  have h3 := h1.unique (L.s₀e_hasDerivAt θ)
  rw [h] at h3
  have hX : L.V.X (L.st θ) = Yc D.disk (L.st θ) :=
    L.Y_eq (by linarith [L.norm_st θ, L.hrl₁, L.hr₁])
  rw [hX] at h3
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, map_smul] at h3
  have hc := L.cc.ψ_char hW
  simp only [ContinuousLinearEquiv.coe_coe] at h3 hc
  rw [hc, L.ψ_st θ] at h3
  set c := (-(1 / 2) * SphereFlow.detP (fderiv ℝ L.cc.φ (eC (L.st θ))) : ℝ)
  have hne : (L.s₀ : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 := by
    have := L.hs₀
    exact mul_ne_zero (by exact_mod_cast this.ne') (Complex.exp_ne_zero _)
  have h4 : ((μ * c : ℝ) : ℂ) = Complex.I := by
    apply mul_right_cancel₀ hne
    rw [Complex.real_smul] at h3
    push_cast
    linear_combination h3
  have := congrArg Complex.im h4
  simp at this
theorem E_deriv_ne (θ : ℝ) : deriv L.E θ ≠ 0 := by
  have hFl := LField.ofSmooth_Fl_contDiff L.sdf.Y L.sdf.smooth L.sdf.supp
  have hd := ((L.E_contDiff.differentiable (by simp)) θ).hasDerivAt
  exact LField.exitPt_curve_deriv_ne hFl L.SB (L.st_hasDerivAt θ)
    (L.outer_cross (L.st_ne θ) (L.st_norm_le θ)) (L.st_transverse θ) hd
end LeafData
end
end DiskDyn
end
section
open BirkhoffGlobalSection Set Filter Topology Planar
open scoped ContDiff NNReal Real
namespace Planar.LField
noncomputable section
variable {V : LField} (O : V.OutCircle)
namespace OutCircle
lemma cross_unique {w : ℂ} {t s : ℝ} (ht : ‖V.Fl t w‖ = O.R) (hs : ‖V.Fl s w‖ = O.R) : t = s := by
  rcases lt_trichotomy t s with h | h | h
  · have := V.stay_out O.hR O.out ht.ge h; linarith
  · exact h
  · have := V.stay_out O.hR O.out hs.ge h; linarith
lemma time_spec {w : ℂ} (h : ∃ t, ‖V.Fl t w‖ = O.R) : ‖V.Fl (O.time w) w‖ = O.R := by
  rw [time, dif_pos h]; exact h.choose_spec
lemma time_eq {w : ℂ} {t : ℝ} (ht : ‖V.Fl t w‖ = O.R) : O.time w = t :=
  O.cross_unique (O.time_spec ⟨t, ht⟩) ht
lemma norm_pt {w : ℂ} (h : ∃ t, ‖V.Fl t w‖ = O.R) : ‖O.pt w‖ = O.R := O.time_spec h
theorem time_contDiffAt (hFl : ContDiff ℝ ∞ fun p : ℝ × ℂ => V.Fl p.1 p.2)
    {w₀ : ℂ} (h : ∃ t, ‖V.Fl t w₀‖ = O.R) : ContDiffAt ℝ ∞ O.time w₀ := by
  set F : ℝ × ℂ → ℝ := fun p => ‖V.Fl p.1 p.2‖ ^ 2
  have hF : ContDiff ℝ ∞ F := (contDiff_norm_sq ℝ).comp hFl
  set t₀ := O.time w₀
  have ht₀ : ‖V.Fl t₀ w₀‖ = O.R := O.time_spec h
  have hd : fderiv ℝ F (t₀, w₀) (1, 0) ≠ 0 := by
    have hpath : HasDerivAt (fun t : ℝ => ((t, w₀) : ℝ × ℂ)) ((1 : ℝ), (0 : ℂ)) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ w₀)
    have h1 := ((hF.differentiable (by simp) (t₀, w₀)).hasFDerivAt).comp_hasDerivAt t₀ hpath
    have h2 := V.nsq_deriv w₀ t₀
    have := h1.unique h2
    rw [this]
    have := O.out _ ht₀
    positivity
  obtain ⟨τ, hτ, hτ0, hev⟩ := implicit_time hF hd
  refine hτ.congr_of_eventuallyEq ?_
  filter_upwards [hev] with w hw
  have : ‖V.Fl (τ w) w‖ = O.R := by
    have h0 : F (t₀, w₀) = O.R ^ 2 := by simp only [F]; rw [ht₀]
    rw [h0] at hw
    have := O.hR
    have hn := norm_nonneg (V.Fl (τ w) w)
    simp only [F] at hw
    nlinarith [sq_nonneg (‖V.Fl (τ w) w‖ - O.R), sq_nonneg (‖V.Fl (τ w) w‖ + O.R)]
  exact O.time_eq this
theorem pt_contDiffAt (hFl : ContDiff ℝ ∞ fun p : ℝ × ℂ => V.Fl p.1 p.2)
    {w₀ : ℂ} (h : ∃ t, ‖V.Fl t w₀‖ = O.R) : ContDiffAt ℝ ∞ O.pt w₀ :=
  hFl.contDiffAt.comp w₀ ((O.time_contDiffAt hFl h).prodMk contDiffAt_id)
theorem pt_curve_deriv_ne (hFl : ContDiff ℝ ∞ fun p : ℝ × ℂ => V.Fl p.1 p.2)
    {c : ℝ → ℂ} {θ : ℝ} {c' : ℂ}
    (hc : HasDerivAt c c' θ) (hcr : ∃ t, ‖V.Fl t (c θ)‖ = O.R)
    (htr : ∀ μ : ℝ, c' ≠ μ • V.X (c θ)) {d : ℂ}
    (hd : HasDerivAt (fun θ => O.pt (c θ)) d θ) : d ≠ 0 := by
  have hτ : HasDerivAt (fun θ => O.time (c θ)) (fderiv ℝ O.time (c θ) c') θ := by
    have := ((O.time_contDiffAt hFl hcr).differentiableAt (by simp)).hasFDerivAt
    exact this.comp_hasDerivAt θ hc
  have h1 := Fl_curve_hasDerivAt hFl hτ hc
  have h2 := hd.unique h1
  intro h0
  rw [h0] at h2
  set τ' := fderiv ℝ O.time (c θ) c'
  rw [← Fl_fderiv_X hFl, ← map_smul, ← map_add] at h2
  have h3 := (injective_iff_map_eq_zero _).1 (Fl_fderiv_injective hFl _ (c θ)) _ h2.symm
  apply htr (-τ')
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right h3
end OutCircle
theorem orbit_corr {W : LField} {Ω : ℂ → ℂ} {h : ℂ → ℝ} {z₀ : ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hΩ : ∀ t ∈ Icc 0 T, HasFDerivAt Ω (fderiv ℝ Ω (V.Fl t z₀)) (V.Fl t z₀))
    (hrel : ∀ t ∈ Icc 0 T, fderiv ℝ Ω (V.Fl t z₀) (V.X (V.Fl t z₀)) =
      h (V.Fl t z₀) • W.X (Ω (V.Fl t z₀)))
    (hh : ContinuousOn (fun t => h (V.Fl t z₀)) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, Ω (V.Fl t z₀) = W.Fl (∫ s in (0 : ℝ)..t, h (V.Fl s z₀)) (Ω z₀) := by
  set k : ℝ → ℝ := fun t => h (V.Fl t z₀)
  set k' : ℝ → ℝ := fun t => k (max 0 (min t T))
  have hk' : Continuous k' := by
    have h1 : Continuous fun t : ℝ => max 0 (min t T) := by fun_prop
    exact ContinuousOn.comp_continuous (g := k) (f := fun t : ℝ => max 0 (min t T)) hh h1
      (fun t => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩)
  have hkk' : ∀ t ∈ Icc 0 T, k' t = k t := fun t ht => by
    simp only [k', min_eq_left ht.2, max_eq_right ht.1]
  set σ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, k' s
  have hσ : ∀ t, HasDerivAt σ (k' t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hk'.intervalIntegrable 0 t)
      hk'.aestronglyMeasurable.stronglyMeasurableAtFilter hk'.continuousAt
  obtain ⟨B, hB⟩ : ∃ B, ∀ t, |k' t| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hh
    refine ⟨B, fun t => ?_⟩
    have := hB (max 0 (min t T)) ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
    simpa [k', Real.norm_eq_abs] using this
  set f : ℝ → ℂ := fun t => Ω (V.Fl t z₀)
  set g : ℝ → ℂ := fun t => W.Fl (σ t) (Ω z₀)
  set v : ℝ → ℂ → ℂ := fun t z => k' t • W.X z
  have hv : ∀ t ∈ Ico (0 : ℝ) T,
      LipschitzOnWith ((max B 0).toNNReal * W.L) (v t) univ := by
    intro t _
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y => ?_)
    simp only [v, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
    have h1 := W.lip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at h1
    have h2 : |k' t| ≤ max B 0 := (hB t).trans (le_max_left _ _)
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (le_max_right _ _)]
    calc |k' t| * ‖W.X x - W.X y‖ ≤ max B 0 * (W.L * ‖x - y‖) :=
          mul_le_mul h2 h1 (norm_nonneg _) (le_max_right _ _)
      _ = _ := by ring
  have hf : ContinuousOn f (Icc 0 T) := fun t ht =>
    (ContinuousAt.comp (g := Ω) (f := fun t => V.Fl t z₀) (hΩ t ht).continuousAt
      (V.Fl_continuous_t z₀).continuousAt).continuousWithinAt
  have hf' : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt f (v t (f t)) (Ici t) t := by
    intro t ht
    have ht' : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    have h1 := (hΩ t ht').comp_hasDerivAt t (V.Fl_deriv z₀ t)
    have h2 : HasDerivAt f (k' t • W.X (f t)) t := by
      refine h1.congr_deriv ?_
      rw [hrel t ht', hkk' t ht']
    exact h2.hasDerivWithinAt
  have hσc : Continuous σ := continuous_iff_continuousAt.2 fun t => (hσ t).continuousAt
  have hg : ContinuousOn g (Icc 0 T) :=
    (W.Fl_continuous.comp (hσc.prodMk continuous_const)).continuousOn
  have hg' : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt g (v t (g t)) (Ici t) t := by
    intro t _
    have := (W.Fl_deriv (Ω z₀) (σ t)).scomp t (hσ t)
    exact this.hasDerivWithinAt
  have h0 : f 0 = g 0 := by
    simp only [f, g, σ, intervalIntegral.integral_same, V.Fl_zero, W.Fl_zero]
  have heq := ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) hv hf hf'
    (fun _ _ => trivial) hg hg' (fun _ _ => trivial) h0
  intro t ht
  have h1 := heq ht
  simp only [f, g] at h1
  rw [h1]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  exact hkk' s ⟨hs.1, hs.2.trans ht.2⟩
end
end Planar.LField
end
section
open BirkhoffGlobalSection Set Filter Topology Planar Metric SphereFlow
open scoped ContDiff NNReal Real
namespace Exit
noncomputable section
open Rounding Rounding.CollarData DiskDyn
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
variable (p : S.Params) (a : ℝ)
theorem outward_annulus : ∃ η c : ℝ, 0 < η ∧ η < 1 / 2 ∧ 0 < c ∧
    ∀ w : ℂ, 1 - η ≤ ‖w‖ → ‖w‖ ≤ 1 + η → c ≤ ip (Yc (Bd p a) w) w := by
  set g := fun w : ℂ => ip (Yc (Bd p a) w) w
  set A := {w : ℂ | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2}
  have hA : IsCompact A := by
    have hc : IsClosed A :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    exact Metric.isCompact_of_isClosed_isBounded hc
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 3 / 2)).subset fun w hw => by
        rw [mem_closedBall, dist_zero_right]; exact hw.2)
  have hgc : ContinuousOn g A := fun w hw => by
    have hw0 : w ≠ 0 := by
      rintro rfl; have := hw.1; norm_num at this
    exact (ip_continuous.continuousAt.comp ((Yc_Bd_contDiffAt p a hw0).continuousAt.prodMk
      continuousAt_id)).continuousWithinAt
  have hcpt : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  have hsA : Metric.sphere (0 : ℂ) 1 ⊆ A := fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw; exact ⟨by rw [hw]; norm_num, by rw [hw]; norm_num⟩
  obtain ⟨y₀, hy₀, hmin⟩ := hcpt.exists_isMinOn hne (hgc.mono hsA)
  have hm : 0 < g y₀ := ip_Yc_Bd_pos p a (by simpa using hy₀)
  have huc := hA.uniformContinuousOn_of_continuous hgc
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ε, hε, hεc⟩ := huc (g y₀ / 2) (half_pos hm)
  set η := min (ε / 2) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  refine ⟨η, g y₀ / 2, hη, lt_of_le_of_lt (min_le_right _ _) (by norm_num), half_pos hm,
    fun w hw1 hw2 => ?_⟩
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hηε : η ≤ ε / 2 := min_le_left _ _
  have hny : 0 < ‖w‖ := by linarith
  set w' := ((‖w‖)⁻¹ : ℝ) • w
  have hw' : ‖w'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hny.ne']
  have hwA : w ∈ A := ⟨by linarith, by linarith⟩
  have hw'A : w' ∈ A := ⟨by rw [hw']; norm_num, by rw [hw']; norm_num⟩
  have hd : dist w w' < ε := by
    rw [dist_eq_norm]
    have e : w - w' = ((1 - (‖w‖)⁻¹ : ℝ)) • w := by simp only [w', sub_smul, one_smul]
    have h2 : ‖w - w'‖ = |‖w‖ - 1| := by
      rw [e, norm_smul, Real.norm_eq_abs,
        show (1 - (‖w‖)⁻¹) = (‖w‖ - 1) / ‖w‖ by field_simp, abs_div, abs_norm,
        div_mul_cancel₀ _ hny.ne']
    rw [h2, abs_lt]; constructor <;> linarith
  have h1 := hεc w hwA w' hw'A hd
  have h2 : g y₀ ≤ g w' := isMinOn_iff.1 hmin w' (by rw [mem_sphere_zero_iff_norm]; exact hw')
  rw [Real.dist_eq, abs_lt] at h1
  show g y₀ / 2 ≤ g w
  linarith [h1.1]
end
end Exit
end
section
open BirkhoffGlobalSection Set Filter Topology Planar Metric SphereFlow
open scoped ContDiff NNReal Real
namespace Exit
noncomputable section
open Rounding Rounding.CollarData DiskDyn
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
theorem BdData.exists' (p : S.Params) {a : ℝ} (ha : 0 < a) : ∃ B : BdData p, B.a = a := by
  obtain ⟨η, c, hη, hη2, hc, h⟩ := outward_annulus p a
  exact ⟨⟨a, ha, η, c, hη, hη2, hc, h⟩, rfl⟩
namespace BdData
variable {p : S.Params} (B : BdData p)
lemma Fl_contDiff : ContDiff ℝ ∞ fun q : ℝ × ℂ => B.V.Fl q.1 q.2 :=
  LField.ofSmooth_Fl_contDiff B.Y B.Y_contDiff B.Y_supp
lemma ip_ge {w : ℂ} (h1 : 1 - B.η ≤ ‖w‖) (h2 : ‖w‖ ≤ 1 + B.η) : B.c ≤ ip (B.V.X w) w := by
  rw [V_X, B.Y_eq h1 h2]; exact B.outw w h1 h2
theorem cross {w : ℂ} (h1 : 1 - B.η ≤ ‖w‖) (h2 : ‖w‖ ≤ 1) :
    ∃ t ≥ 0, ‖B.V.Fl t w‖ = 1 := by
  set V := B.V
  have hreach : ∃ t₁ ≥ 0, 1 ≤ ‖V.Fl t₁ w‖ := by
    by_contra hno
    push Not at hno
    have hout : ∀ y : ℂ, ‖y‖ = 1 - B.η → 0 < ip (V.X y) y := fun y hy =>
      lt_of_lt_of_le B.hc (B.ip_ge (le_of_eq hy.symm) (by rw [hy]; linarith [B.hη]))
    have hin : ∀ t ≥ 0, 1 - B.η ≤ ‖V.Fl t w‖ := by
      intro t ht
      rcases eq_or_lt_of_le ht with h | h
      · rw [← h, V.Fl_zero]; exact h1
      · have := V.stay_out (by linarith [B.hη2]) hout (s := 0) (by rw [V.Fl_zero]; exact h1) h
        exact this.le
    set T := 1 / B.c
    have hT : 0 < T := by have := B.hc; positivity
    set g : ℝ → ℝ := fun t => ‖V.Fl t w‖ ^ 2 - 2 * B.c * t
    have hg : ∀ t, HasDerivAt g (2 * ip (V.X (V.Fl t w)) (V.Fl t w) - 2 * B.c) t := fun t => by
      have := (V.nsq_deriv w t).sub ((hasDerivAt_id t).const_mul (2 * B.c))
      exact this.congr_deriv (by simp)
    have hmono : MonotoneOn g (Icc 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => (hg t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hg t).deriv]
      have := B.ip_ge (hin t ht.1.le) (by linarith [hno t ht.1.le, B.hη])
      linarith
    have hgT := hmono ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
    simp only [g, V.Fl_zero, mul_zero, sub_zero] at hgT
    have hcT : 2 * B.c * T = 2 := by
      simp only [T]; have := B.hc.ne'; field_simp
    have hlt := hno T hT.le
    have hnn := norm_nonneg (V.Fl T w)
    have : ‖V.Fl T w‖ ^ 2 < 1 := by nlinarith
    have h0 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
    linarith
  obtain ⟨t₁, ht₁, ht₁1⟩ := hreach
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc ht₁
    ((continuous_norm.comp (V.Fl_continuous_t w)).continuousOn)
    (show (1 : ℝ) ∈ Icc ‖V.Fl 0 w‖ ‖V.Fl t₁ w‖ from ⟨by rw [V.Fl_zero]; exact h2, ht₁1⟩)
  exact ⟨t, ht.1, hte⟩
end BdData
end
end Exit
end
section
open BirkhoffGlobalSection Set Filter Topology Planar Metric SphereFlow
open scoped ContDiff NNReal Real ComplexConjugate
namespace Exit
noncomputable section
open Rounding Rounding.CollarData DiskDyn
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
variable (p : S.Params)
lemma ρc_le_norm {x n : Plane} (hx : x ∈ unitCircle) : |S.ρc p.σr x n| ≤ ‖cz n‖ := by
  have hτ : ‖S.τS p.σr x‖ = 1 := S.norm_τS hx ⟨p.hσr.1, p.hσr.2.le⟩
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_conj, hτ, one_mul, mul_one]
lemma ρcf_contDiffAt {x₀ n₀ : Plane} (hx₀ : x₀ ∈ unitCircle) :
    ContDiffAt ℝ ∞ (fun q : Plane × Plane => S.ρc p.σr q.1 q.2) (x₀, n₀) := by
  have hΓ : ContDiffAt ℝ ∞ (fun q : Plane × Plane => S.ΓS p.σr q.1) (x₀, n₀) :=
    ContDiffAt.comp (g := S.ΓS p.σr) (x₀, n₀) (S.ΓS_contDiffAt p.hσr hx₀) contDiffAt_fst
  have hτ : ContDiffAt ℝ ∞ (fun q : Plane × Plane => S.τS p.σr q.1) (x₀, n₀) :=
    ContDiffAt.comp (g := S.τS p.σr) (x₀, n₀) (S.τS_contDiffAt p.hσr hx₀) contDiffAt_fst
  have hofR : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  have hcz : ContDiff ℝ ∞ cz := DiskDyn.eC.symm.contDiff
  have hexp : ContDiffAt ℝ ∞ (fun q : Plane × Plane =>
      Complex.exp (((S.ΓS p.σr q.1 / 2 : ℝ) : ℂ) * Complex.I)) (x₀, n₀) :=
    Complex.contDiff_exp.contDiffAt.comp _
      ((hofR.contDiffAt.comp _ (hΓ.div_const 2)).mul contDiffAt_const)
  have hm := (hexp.mul (hcz.contDiffAt.comp _ contDiffAt_snd)).mul
    (Complex.conjCLE.contDiff.contDiffAt.comp _ hτ)
  exact Complex.reCLM.contDiff.contDiffAt.comp _ hm
namespace ΩData
variable {p} {B : BdData p} (O : ΩData p B)
lemma Rg_open : IsOpen O.Rg :=
  (isOpen_lt continuous_const planeNormSq_contDiff.continuous).inter
    (isOpen_lt planeNormSq_contDiff.continuous continuous_const)
lemma mem_collar {u : Plane} (hu : u ∈ O.Rg) : planeNormSq u ∈ Icc (1 - S.δ) 1 :=
  ⟨by linarith [hu.1, O.hδΩS], hu.2.le⟩
lemma ρu_pos {u : Plane} (hu : u ∈ O.Rg) : 0 < ρu p u := by
  obtain ⟨hx, -, -, hN, -⟩ := S.polar (O.mem_collar hu)
  have hσr : p.σr ∈ Ioc 0 S.σmax := ⟨p.hσr.1, p.hσr.2.le⟩
  rw [ρu, hN, S.ρc_eq hx]
  exact div_pos (S.hs_pos hx hσr ⟨(O.mem_collar hu).1, hu.2⟩)
    (norm_pos_iff.2 (S.cb_ne hx hσr))
lemma coef_pos {u : Plane} (hu : u ∈ O.Rg) : 0 < 1 - ρu p u / B.a := by
  have h := (O.zone u hu.1 hu.2.le).2
  have hη : B.η < 1 := by linarith [B.hη2]
  rw [sub_pos, div_lt_one B.ha]
  nlinarith [B.ha]
lemma P_circle {u : Plane} (hu : u ∈ O.Rg) : P D u ∈ unitCircle := (S.polar (O.mem_collar hu)).1
lemma nz_Ω {u : Plane} (hu : u ∈ O.Rg) : nz (Ω p B.a u) = P D u := by
  have hc := O.coef_pos hu
  have hx := O.P_circle hu
  rw [Ω, nz, Rounding.planeNormSq_smul, show planeNormSq (P D u) = 1 from hx, mul_one,
    Real.sqrt_sq hc.le, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
lemma rad_Ω {u : Plane} (hu : u ∈ O.Rg) : Twist.rad (Ω p B.a u) = 1 - ρu p u / B.a := by
  have hc := O.coef_pos hu
  have hx := O.P_circle hu
  rw [Ω, Twist.rad_smul hc.le, rad_circle hx, mul_one]
lemma Ω_ne {u : Plane} (hu : u ∈ O.Rg) : Ω p B.a u ≠ 0 := by
  intro h
  have := O.rad_Ω hu
  rw [h] at this
  simp [Twist.rad, planeNormSq] at this
  linarith [O.coef_pos hu]
lemma norm_Ω {u : Plane} (hu : u ∈ O.Rg) :
    1 - B.η < ‖eC.symm (Ω p B.a u)‖ ∧ ‖eC.symm (Ω p B.a u)‖ < 1 := by
  have h1 : ‖eC.symm (Ω p B.a u)‖ = Twist.rad (Ω p B.a u) := by
    rw [Twist.rad, ← CollarData.cz_normSq, Complex.normSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]; rfl
  rw [h1, O.rad_Ω hu]
  have h2 := (O.zone u hu.1 hu.2.le).2
  have h3 := O.ρu_pos hu
  have := B.ha
  constructor
  · rw [sub_lt_sub_iff_left, div_lt_iff₀ B.ha]; linarith
  · have : 0 < ρu p u / B.a := by positivity
    linarith
lemma rounded_eq_Bd {u : Plane} (hu : u ∈ O.Rg) :
    (S.rounded p).disk u = Bd p B.a (Ω p B.a u) := by
  have hd : u ∈ closedUnitDisk := hu.2.le
  have h1 : 1 - S.δ < planeNormSq u := by linarith [hu.1, O.hδΩS]
  rw [S.rounded_eq_rib p hd h1 (O.zone u hu.1 hu.2.le).1, Bd, O.nz_Ω hu, O.rad_Ω hu,
    show B.a * (1 - (1 - ρu p u / B.a)) = ρu p u by field_simp [B.ha.ne']; ring]
  rfl
lemma rounded_eventually {u : Plane} (hu : u ∈ O.Rg) :
    (S.rounded p).disk =ᶠ[𝓝 u] fun v => Bd p B.a (Ω p B.a v) := by
  filter_upwards [O.Rg_open.mem_nhds hu] with v hv
  exact O.rounded_eq_Bd hv
lemma Ω_contDiffAt {u : Plane} (hu : u ∈ O.Rg) : ContDiffAt ℝ ∞ (Ω p B.a) u := by
  obtain ⟨hx, -, -, -, hd, hW, -⟩ := S.polar (O.mem_collar hu)
  have hP := P_contDiffAt_int hd hW
  have hQ := Q_contDiffAt_int hd hW
  have hN : ContDiffAt ℝ ∞ (N D) u := nP_contDiff.contDiffAt.comp u hQ
  have hρ : ContDiffAt ℝ ∞ (ρu p) u := by
    have h1 := ρcf_contDiffAt p (n₀ := N D u) hx
    have h2 : ContDiffAt ℝ ∞ (fun v => ((P D v, N D v) : Plane × Plane)) u := hP.prodMk hN
    exact ContDiffAt.comp (g := fun q : Plane × Plane => S.ρc p.σr q.1 q.2)
      (f := fun v => ((P D v, N D v) : Plane × Plane)) u h1 h2
  exact (contDiffAt_const.sub (hρ.div_const _)).smul hP
lemma Ω_fderiv_injective {u : Plane} (hu : u ∈ O.Rg) :
    Function.Injective (fderiv ℝ (Ω p B.a) u) := by
  have hΩ := (O.Ω_contDiffAt hu).differentiableAt (by simp)
  have hB := (Bd_contDiffAt p B.a (O.Ω_ne hu)).differentiableAt (by simp)
  have hd : fderiv ℝ (S.rounded p).disk u =
      (fderiv ℝ (Bd p B.a) (Ω p B.a u)).comp (fderiv ℝ (Ω p B.a) u) := by
    rw [(O.rounded_eventually hu).fderiv_eq]
    exact fderiv_comp u hB hΩ
  have himm := (S.rounded p).immersion u hu.2.le
  rw [hd] at himm
  exact Function.Injective.of_comp himm
lemma char_transport {u : Plane} (hu : u ∈ O.Rg) :
    fderiv ℝ (Ω p B.a) u (diskCharacteristic (S.rounded p).disk u) =
      detP (fderiv ℝ (Ω p B.a) u) • diskCharacteristic (Bd p B.a) (Ω p B.a u) := by
  have hΩ := (O.Ω_contDiffAt hu).differentiableAt (by simp)
  have hB := (Bd_contDiffAt p B.a (O.Ω_ne hu)).differentiableAt (by simp)
  rw [Rounding.diskChar_congr' (O.rounded_eventually hu)]
  have := diskChar_comp (f := Bd p B.a) (ψ := Ω p B.a) hB hΩ
  rw [show (fun v => Bd p B.a (Ω p B.a v)) = Bd p B.a ∘ Ω p B.a from rfl, this, map_adjv]
lemma Ω_injOn : InjOn (Ω p B.a) O.Rg := by
  intro u hu v hv he
  have hσr : p.σr ∈ Ioc 0 S.σmax := ⟨p.hσr.1, p.hσr.2.le⟩
  have hP : P D u = P D v := by rw [← O.nz_Ω hu, ← O.nz_Ω hv, he]
  have hρ : ρu p u = ρu p v := by
    have h1 := O.rad_Ω hu
    have h2 := O.rad_Ω hv
    rw [he] at h1
    have := B.ha.ne'
    have h3 : ρu p u / B.a = ρu p v / B.a := by linarith
    field_simp at h3; linarith
  obtain ⟨hx, -, hinvu, hNu, -⟩ := S.polar (O.mem_collar hu)
  obtain ⟨-, -, hinvv, hNv, -⟩ := S.polar (O.mem_collar hv)
  rw [ρu, ρu, hNu, hNv, ← hP, S.ρc_eq hx, S.ρc_eq hx] at hρ
  have hc : ‖S.cb p.σr (P D u)‖ ≠ 0 := norm_ne_zero_iff.2 (S.cb_ne hx hσr)
  have hhs : S.hs p.σr (P D u) (planeNormSq u) = S.hs p.σr (P D u) (planeNormSq v) := by
    field_simp at hρ; linarith
  have hr := (S.hs_strictAnti hx hσr).injOn (O.mem_collar hu) (O.mem_collar hv) hhs
  rw [← hinvu, ← hinvv, hr, hP]
end ΩData
theorem ΩData.exists' (B : BdData p) : Nonempty (ΩData p B) := by
  obtain ⟨Mw, hMw⟩ := unitCircle_isCompact.exists_bound_of_continuousOn (wdir_continuousOn C)
  set M := max Mw 0 / 2 + S.η + 1
  have hM : 0 < M := by have := S.hη; positivity
  set ε := min (p.s / 8) ((B.a * B.η) ^ 2 / 2)
  have hε : 0 < ε := lt_min (by have := p.cd.hs; positivity)
    (by have := B.ha; have := B.hη; positivity)
  set δΩ := min S.δ (Real.sqrt (ε / 2) / M)
  have hδΩ : 0 < δΩ := lt_min S.hδ (by positivity)
  refine ⟨⟨δΩ, hδΩ, min_le_left _ _, fun u hu1 hu2 => ?_⟩⟩
  have hu' : planeNormSq u ∈ Icc (1 - S.δ) 1 := ⟨by linarith [min_le_left S.δ (Real.sqrt (ε / 2) / M)], hu2⟩
  obtain ⟨hx, -, -, hN, -⟩ := S.polar hu'
  set r := planeNormSq u
  have hF := S.tay1 _ hx r hu'
  have hw := hMw _ hx
  have h1r : 0 ≤ 1 - r := by linarith
  have hnorm : ‖N D u‖ ≤ (1 - r) * M := by
    rw [hN]
    have e : C.F (r • P D u) = (C.F (r • P D u) - (1 - r) • ((1 / 2 : ℝ) • wdir D (P D u))) +
        (1 - r) • ((1 / 2 : ℝ) • wdir D (P D u)) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1r]
    have : ‖wdir D (P D u)‖ ≤ max Mw 0 := hw.trans (le_max_left _ _)
    have hη := S.hη
    simp only [M]
    norm_num
    nlinarith [norm_nonneg (wdir D (P D u))]
  have hsmall : (1 - r) * M ≤ Real.sqrt (ε / 2) := by
    have : 1 - r < δΩ := by linarith
    have h2 : δΩ ≤ Real.sqrt (ε / 2) / M := min_le_right _ _
    rw [le_div_iff₀ hM] at h2
    nlinarith
  have hσ : planeNormSq (N D u) ≤ ε := by
    have h1 := Rounding.planeNormSq_le_two_sq_norm (N D u)
    have h2 : ‖N D u‖ ^ 2 ≤ ε / 2 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ ε / 2 by positivity)
      nlinarith [norm_nonneg (N D u), Real.sqrt_nonneg (ε / 2)]
    linarith
  refine ⟨hσ.trans (min_le_left _ _), ?_⟩
  have hρ := ρc_le_norm p (n := N D u) hx
  have hcz : ‖cz (N D u)‖ ^ 2 = planeNormSq (N D u) := norm_cz_sq _
  have h2 : planeNormSq (N D u) ≤ (B.a * B.η) ^ 2 / 2 := hσ.trans (min_le_right _ _)
  have hpos : 0 < B.a * B.η := by have := B.ha; have := B.hη; positivity
  have : ‖cz (N D u)‖ < B.a * B.η := by nlinarith [norm_nonneg (cz (N D u))]
  exact lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt hρ this)
end
end Exit
end
section
open BirkhoffGlobalSection Set Filter Topology Planar Metric SphereFlow
open scoped ContDiff NNReal Real ComplexConjugate
namespace DiskDyn
noncomputable section
variable {K : Set Phase}
theorem LeafData.ofSdf {D : PositiveEllipticRationalDisk K} (cc : CenterChart D)
    (sdf : SmoothDiskFlow D) : ∃ L : LeafData D, L.cc = cc ∧ L.sdf = sdf := by
  obtain ⟨li⟩ := CenterChart.LocalInv.exists' cc
  obtain ⟨rW, hrW, hball⟩ := Metric.isOpen_iff.1 (cc.Wn_open.preimage eC.continuous) 0
    (by simp; exact cc.zero_mem_Wn)
  set r₁ := min sdf.S.r₀ (rW / 2)
  have hr₁ : 0 < r₁ := lt_min sdf.S.hr₀ (by positivity)
  have hr₁W : ∀ w : ℂ, ‖w‖ ≤ r₁ → eC w ∈ cc.Wn := fun w hw =>
    hball (by rw [Metric.mem_ball, dist_zero_right]; linarith [min_le_right sdf.S.r₀ (rW / 2)])
  obtain ⟨rL, hrL, hleft⟩ := li.left
  set rl := min rL (r₁ / 2)
  have hrl : 0 < rl := lt_min hrL (by positivity)
  obtain ⟨m, hm, hlow⟩ := cc.ψ_lower hrl (R := r₁) (fun w hw => (hr₁W w hw).1)
  have hgc : ContinuousAt li.g 0 := (li.smooth 0 (by simp; exact li.hs)).continuousAt
  obtain ⟨s', hs', hs'b⟩ := Metric.continuousAt_iff.1 hgc rl hrl
  set s₀ := min (min (m / 2) (li.s / 2)) (s' / 2)
  have hs₀ : 0 < s₀ := lt_min (lt_min (by positivity) (by linarith [li.hs])) (by positivity)
  refine ⟨⟨cc, sdf, li, r₁, hr₁, min_le_left _ _, hr₁W, rl, hrl, min_le_right _ _,
    fun w hw hψ => hleft w (lt_of_lt_of_le hw (min_le_left _ _)) hψ, m, hm, hlow, s₀, hs₀,
    ?_, ?_, fun a ha => ?_⟩, rfl, rfl⟩
  · have : s₀ ≤ m / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
  · have : s₀ ≤ li.s / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith [li.hs]
  · have : s₀ ≤ s' / 2 := min_le_right _ _
    have := hs'b (x := a) (by rw [dist_zero_right]; linarith)
    rwa [li.g0, dist_zero_right] at this
lemma hasDerivAt_normSq_complex {f : ℝ → ℂ} {f' : ℂ} {θ : ℝ} (hf : HasDerivAt f f' θ) :
    HasDerivAt (fun θ => ‖f θ‖ ^ 2) (2 * ip f' (f θ)) θ := by
  have hre : HasDerivAt (fun t => (f t).re) f'.re θ := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hf
    rwa [Complex.reCLM_apply] at this
  have him : HasDerivAt (fun t => (f t).im) f'.im θ := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hf
    rwa [Complex.imCLM_apply] at this
  have e : (fun t => ‖f t‖ ^ 2) = fun t => (f t).re ^ 2 + (f t).im ^ 2 := by
    funext t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [e]
  have := (hre.pow 2).add (him.pow 2)
  refine this.congr_deriv ?_
  simp [ip]; ring
end
end DiskDyn
namespace Exit
noncomputable section
open Rounding Rounding.CollarData DiskDyn
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
variable {p : S.Params} (X : ExitSetup p)
namespace ExitSetup
lemma E_Rg (θ : ℝ) : eC (X.L.E θ) ∈ X.O.Rg := by
  have h := X.L.norm_E θ
  have h2 : planeNormSq (eC (X.L.E θ)) = X.L.sdf.ρ₁ ^ 2 := by rw [planeNormSq_eC, h]
  refine ⟨by rw [h2]; exact X.hρ₁, ?_⟩
  rw [h2]; nlinarith [X.L.sdf.hρ₁, X.L.sdf.hρ₁₂, X.L.sdf.hρ₂]
lemma Ωc_annulus (θ : ℝ) :
    1 - X.B.η < ‖X.Ωc (X.L.E θ)‖ ∧ ‖X.Ωc (X.L.E θ)‖ < 1 := X.O.norm_Ω (X.E_Rg θ)
lemma cross (θ : ℝ) : ∃ t, ‖X.B.V.Fl t (X.Ωc (X.L.E θ))‖ = 1 := by
  obtain ⟨t, -, ht⟩ := X.B.cross (X.Ωc_annulus θ).1.le (X.Ωc_annulus θ).2.le
  exact ⟨t, ht⟩
lemma norm_e (θ : ℝ) : ‖X.e θ‖ = 1 := X.B.OC.norm_pt (X.cross θ)
lemma e_periodic (θ : ℝ) : X.e (θ + 2 * π) = X.e θ := by
  simp only [e, X.L.E_periodic]
lemma Ωc_contDiffAt {w : ℂ} (hw : eC w ∈ X.O.Rg) : ContDiffAt ℝ ∞ X.Ωc w :=
  eC.symm.contDiff.contDiffAt.comp w ((X.O.Ω_contDiffAt hw).comp w eC.contDiff.contDiffAt)
lemma e_contDiff : ContDiff ℝ ∞ X.e := by
  rw [contDiff_iff_contDiffAt]; intro θ
  have h1 := X.B.OC.pt_contDiffAt X.B.Fl_contDiff (X.cross θ)
  have h2 := X.Ωc_contDiffAt (X.E_Rg θ)
  have h3 := (X.L.E_contDiff).contDiffAt (x := θ)
  exact h1.comp θ (h2.comp θ h3)
lemma D₂_eventually {u : Plane} (hu : u ∈ X.O.Rg) : X.D₂.disk =ᶠ[𝓝 u] (S.rounded p).disk := by
  filter_upwards [X.O.Rg_open.mem_nhds hu] with v hv
  exact X.hD₂ v hv
lemma Yc_D₂ {w : ℂ} (hw : eC w ∈ X.O.Rg) : Yc X.D₂.disk w = Yc (S.rounded p).disk w := by
  simp only [Yc, Rounding.diskChar_congr' (X.D₂_eventually hw)]
lemma Ωc_char {w : ℂ} (hw : eC w ∈ X.O.Rg) :
    fderiv ℝ X.Ωc w (Yc X.D₂.disk w) =
      detP (fderiv ℝ (Ω p X.B.a) (eC w)) • Yc (Bd p X.B.a) (X.Ωc w) := by
  rw [X.Yc_D₂ hw]
  have hΩ := (X.O.Ω_contDiffAt hw).differentiableAt (by simp)
  have hd : fderiv ℝ X.Ωc w = (eC.symm : Plane →L[ℝ] ℂ).comp
      ((fderiv ℝ (Ω p X.B.a) (eC w)).comp (eC : ℂ →L[ℝ] Plane)) :=
    (eC.symm.hasFDerivAt.comp w (hΩ.hasFDerivAt.comp w eC.hasFDerivAt)).fderiv
  rw [hd]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe, Yc,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [X.O.char_transport hw, map_smul]
  simp [Ωc]
lemma Ωc_fderiv_injective {w : ℂ} (hw : eC w ∈ X.O.Rg) : Function.Injective (fderiv ℝ X.Ωc w) := by
  have hΩ := (X.O.Ω_contDiffAt hw).differentiableAt (by simp)
  have hd : fderiv ℝ X.Ωc w = (eC.symm : Plane →L[ℝ] ℂ).comp
      ((fderiv ℝ (Ω p X.B.a) (eC w)).comp (eC : ℂ →L[ℝ] Plane)) :=
    (eC.symm.hasFDerivAt.comp w (hΩ.hasFDerivAt.comp w eC.hasFDerivAt)).fderiv
  rw [hd]
  intro v v' h
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe] at h
  exact eC.injective (X.O.Ω_fderiv_injective hw (eC.symm.injective h))
theorem e_deriv_ne (θ : ℝ) : deriv X.e θ ≠ 0 := by
  have hw := X.E_Rg θ
  have hE := ((X.L.E_contDiff.differentiable (by simp)) θ).hasDerivAt
  have hΩ := ((X.Ωc_contDiffAt hw).differentiableAt (by simp)).hasFDerivAt
  have hc := hΩ.comp_hasDerivAt θ hE
  have hd := ((X.e_contDiff.differentiable (by simp)) θ).hasDerivAt
  refine X.B.OC.pt_curve_deriv_ne X.B.Fl_contDiff hc (X.cross θ) (fun μ hμ => ?_) hd
  set det := detP (fderiv ℝ (Ω p X.B.a) (eC (X.L.E θ)))
  have hdet : det ≠ 0 := Twist.detP_ne_of_injective (X.O.Ω_fderiv_injective hw)
  have hX : X.B.V.X (X.Ωc (X.L.E θ)) = Yc (Bd p X.B.a) (X.Ωc (X.L.E θ)) :=
    X.B.Y_eq (X.Ωc_annulus θ).1.le (by linarith [(X.Ωc_annulus θ).2, X.B.hη])
  have hμ' : fderiv ℝ X.Ωc (X.L.E θ) (deriv X.L.E θ) =
      μ • Yc (Bd p X.B.a) (X.Ωc (X.L.E θ)) := by
    rw [← hX]; exact hμ
  have hrel := X.Ωc_char hw
  have h1 : fderiv ℝ X.Ωc (X.L.E θ) (deriv X.L.E θ) =
      fderiv ℝ X.Ωc (X.L.E θ) ((μ / det) • Yc X.D₂.disk (X.L.E θ)) := by
    rw [map_smul, hrel, smul_smul, div_mul_cancel₀ _ hdet]
    exact hμ'
  have h2 := X.Ωc_fderiv_injective hw h1
  have hn : HasDerivAt (fun θ => ‖X.L.E θ‖ ^ 2) (2 * ip (deriv X.L.E θ) (X.L.E θ)) θ :=
    hasDerivAt_normSq_complex hE
  have hconst : (fun θ => ‖X.L.E θ‖ ^ 2) = fun _ => X.L.sdf.ρ₁ ^ 2 :=
    funext fun θ => by rw [X.L.norm_E]
  rw [hconst] at hn
  have h0 := hn.unique (hasDerivAt_const θ _)
  have hout : 0 < ip (Yc X.D₂.disk (X.L.E θ)) (X.L.E θ) := by
    have := X.L.SB.out (X.L.E θ) (by rw [X.L.SB_R]; exact X.L.norm_E θ)
    rwa [show X.L.V.X (X.L.E θ) = Yc X.D₂.disk (X.L.E θ) from
      X.L.sdf.agree _ (by rw [X.L.norm_E]; exact X.L.sdf.hρ₁₂.le)] at this
  rw [h2] at h0
  have h3 : ip ((μ / det) • Yc X.D₂.disk (X.L.E θ)) (X.L.E θ) =
      (μ / det) * ip (Yc X.D₂.disk (X.L.E θ)) (X.L.E θ) := by
    simp [ip]; ring
  rw [h3] at h0
  have hμ0 : μ / det = 0 := by
    rcases mul_eq_zero.1 (by linarith : (μ / det) * ip (Yc X.D₂.disk (X.L.E θ))
      (X.L.E θ) = 0) with h | h
    · exact h
    · linarith
  have := X.L.E_deriv_ne θ
  rw [h2, hμ0, zero_smul] at this
  exact this rfl
end ExitSetup
end
end Exit
end
section
open BirkhoffGlobalSection Set Filter Topology Planar Metric SphereFlow
open scoped ContDiff NNReal Real ComplexConjugate
namespace Planar.LField
noncomputable section
theorem reach {V : LField} {r₁ r₂ c : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hc : 0 < c)
    (hout : ∀ y : ℂ, r₁ ≤ ‖y‖ → ‖y‖ ≤ r₂ → c ≤ ip (V.X y) y) {w : ℂ} (h1 : r₁ ≤ ‖w‖)
    (h2 : ‖w‖ ≤ r₂) : ∃ T ≥ 0, ‖V.Fl T w‖ = r₂ ∧ ∀ t ∈ Icc 0 T, r₁ ≤ ‖V.Fl t w‖ ∧ ‖V.Fl t w‖ ≤ r₂ := by
  have hout1 : ∀ y : ℂ, ‖y‖ = r₁ → 0 < ip (V.X y) y := fun y hy =>
    lt_of_lt_of_le hc (hout y hy.ge (by rw [hy]; exact hr.le))
  have hin : ∀ t ≥ 0, r₁ ≤ ‖V.Fl t w‖ := by
    intro t ht
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h, V.Fl_zero]; exact h1
    · exact (V.stay_out hr₁ hout1 (s := 0) (by rw [V.Fl_zero]; exact h1) h).le
  have hreach : ∃ t₁ ≥ 0, r₂ ≤ ‖V.Fl t₁ w‖ := by
    by_contra hno
    push Not at hno
    set T := r₂ ^ 2 / c
    have hT : 0 < T := by have := lt_trans hr₁ hr; positivity
    set g : ℝ → ℝ := fun t => ‖V.Fl t w‖ ^ 2 - 2 * c * t
    have hg : ∀ t, HasDerivAt g (2 * ip (V.X (V.Fl t w)) (V.Fl t w) - 2 * c) t := fun t => by
      have := (V.nsq_deriv w t).sub ((hasDerivAt_id t).const_mul (2 * c))
      exact this.congr_deriv (by simp)
    have hmono : MonotoneOn g (Icc 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t _ => (hg t).continuousAt.continuousWithinAt)
        (fun t _ => (hg t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hg t).deriv]
      have := hout _ (hin t ht.1.le) (hno t ht.1.le).le
      linarith
    have hgT := hmono ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
    simp only [g, V.Fl_zero, mul_zero, sub_zero] at hgT
    have hcT : 2 * c * T = 2 * r₂ ^ 2 := by simp only [T]; field_simp
    have hlt := hno T hT.le
    have hnn := norm_nonneg (V.Fl T w)
    have : ‖V.Fl T w‖ ^ 2 < r₂ ^ 2 := by nlinarith
    have h0 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
    nlinarith
  obtain ⟨t₁, ht₁, ht₁2⟩ := hreach
  set A := {t : ℝ | 0 ≤ t ∧ r₂ ≤ ‖V.Fl t w‖}
  have hA : A.Nonempty := ⟨t₁, ht₁, ht₁2⟩
  have hAb : BddBelow A := ⟨0, fun t ht => ht.1⟩
  set T := sInf A
  have hAc : IsClosed A :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_le continuous_const (continuous_norm.comp (V.Fl_continuous_t w)))
  have hTA : T ∈ A := hAc.csInf_mem hA hAb
  have hT0 : 0 ≤ T := hTA.1
  have hbefore : ∀ t ∈ Icc 0 T, t < T → ‖V.Fl t w‖ < r₂ := by
    intro t ht htT
    by_contra hc'
    push Not at hc'
    have := csInf_le hAb ⟨ht.1, hc'⟩
    linarith
  have hTeq : ‖V.Fl T w‖ = r₂ := by
    refine le_antisymm ?_ hTA.2
    rcases eq_or_lt_of_le hT0 with h | h
    · rw [← h, V.Fl_zero]; exact h2
    · by_contra hc'
      push Not at hc'
      have hcont := (continuous_norm.comp (V.Fl_continuous_t w)).continuousAt (x := T)
      have hev := hcont.eventually (lt_mem_nhds hc')
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
      set t := max 0 (T - ε / 2)
      have ht0 : 0 ≤ t := le_max_left _ _
      have htT : t < T := max_lt h (by linarith)
      have h3 : r₂ < ‖V.Fl t w‖ := hball (y := t) (by
        rw [Real.dist_eq, abs_lt]; constructor
        · have := le_max_right 0 (T - ε / 2); linarith
        · linarith)
      have := hbefore t ⟨ht0, htT.le⟩ htT
      linarith
  refine ⟨T, hT0, hTeq, fun t ht => ⟨hin t ht.1, ?_⟩⟩
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h, hTeq]
  · exact (hbefore t ht h).le
end
end Planar.LField
namespace Exit
noncomputable section
open Rounding Rounding.CollarData DiskDyn
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
variable {p : S.Params} (X : ExitSetup p)
namespace ExitSetup
lemma Ωc_injOn {w w' : ℂ} (hw : eC w ∈ X.O.Rg) (hw' : eC w' ∈ X.O.Rg) (h : X.Ωc w = X.Ωc w') :
    w = w' :=
  eC.injective (X.O.Ω_injOn hw hw' (eC.symm.injective h))
lemma Bd_out {r : ℝ} (hr1 : 1 - X.B.η ≤ r) (hr2 : r ≤ 1) (y : ℂ) (hy : ‖y‖ = r) :
    0 < ip (X.B.V.X y) y :=
  lt_of_lt_of_le X.B.hc (X.B.ip_ge (by rw [hy]; exact hr1) (by rw [hy]; linarith [X.B.hη]))
lemma Bd_same_norm {z : ℂ} {s s' : ℝ} (hz1 : 1 - X.B.η ≤ ‖X.B.V.Fl s z‖)
    (hz2 : ‖X.B.V.Fl s z‖ ≤ 1) (he : ‖X.B.V.Fl s z‖ = ‖X.B.V.Fl s' z‖) : s = s' := by
  set O : X.B.V.OutCircle := ⟨‖X.B.V.Fl s z‖, by linarith [X.B.hη2],
    X.Bd_out hz1 hz2⟩
  exact O.cross_unique (w := z) rfl he.symm
lemma e_inj_aux {θ θ' : ℝ} (he : X.e θ = X.e θ')
    (hle : ‖X.Ωc (X.L.E θ)‖ ≤ ‖X.Ωc (X.L.E θ')‖) : X.L.E θ = X.L.E θ' := by
  set z := X.Ωc (X.L.E θ)
  set z' := X.Ωc (X.L.E θ')
  set W := X.B.V
  set V := X.L.V
  set τ := X.B.OC.time z
  set τ' := X.B.OC.time z'
  have hz' : z' = W.Fl (τ - τ') z := by
    have h1 : W.Fl τ z = W.Fl τ' z' := he
    rw [show τ - τ' = τ + -τ' by ring, W.Fl_add, h1, ← W.Fl_add, add_neg_cancel, W.Fl_zero]
  have hzA := X.Ωc_annulus θ
  have hz'A := X.Ωc_annulus θ'
  have hs : 0 ≤ τ - τ' := by
    by_contra hneg
    push Not at hneg
    have hout : ∀ y : ℂ, ‖y‖ = ‖z‖ → 0 < ip (W.X y) y :=
      X.Bd_out hzA.1.le hzA.2.le
    have := W.stay_in_back (lt_of_lt_of_le (by linarith [X.B.hη2]) hzA.1.le) hout (s := 0)
      (by rw [W.Fl_zero]) hneg
    rw [← hz'] at this
    linarith
  have hρ₁ := X.L.sdf.hρ₁
  have hρ₁₂ := X.L.sdf.hρ₁₂
  have hVX : ∀ y : ℂ, ‖y‖ ≤ X.L.sdf.ρ₂ → V.X y = Yc X.D₂.disk y :=
    fun y hy => X.L.sdf.agree y hy
  have hout : ∀ y : ℂ, X.L.sdf.ρ₁ ≤ ‖y‖ → ‖y‖ ≤ X.L.sdf.ρ₂ → X.c₁ ≤ ip (V.X y) y :=
    fun y h1 h2 => by rw [hVX y h2]; exact X.hout y h1 h2
  obtain ⟨T, hT0, hTn, hTin⟩ := LField.reach hρ₁ hρ₁₂ X.hc₁ hout
    (w := X.L.E θ) (by rw [X.L.norm_E]) (by rw [X.L.norm_E]; exact hρ₁₂.le)
  have hRg : ∀ t ∈ Icc 0 T, eC (V.Fl t (X.L.E θ)) ∈ X.O.Rg := by
    intro t ht
    obtain ⟨h1, h2⟩ := hTin t ht
    have e1 : planeNormSq (eC (V.Fl t (X.L.E θ))) = ‖V.Fl t (X.L.E θ)‖ ^ 2 := planeNormSq_eC _
    refine ⟨?_, ?_⟩
    · rw [e1]; nlinarith [X.hρ₁]
    · rw [e1]; nlinarith [X.hρ₂]
  set h : ℂ → ℝ := fun w => detP (fderiv ℝ (Ω p X.B.a) (eC w))
  have hcorr := LField.orbit_corr (V := V) (W := W) (Ω := X.Ωc) (h := h) (z₀ := X.L.E θ) hT0
    (fun t ht => ((X.Ωc_contDiffAt (hRg t ht)).differentiableAt (by simp)).hasFDerivAt)
    (fun t ht => by
      rw [hVX _ (hTin t ht).2, X.Ωc_char (hRg t ht)]
      congr 1
      exact (X.B.Y_eq (X.O.norm_Ω (hRg t ht)).1.le
        (by linarith [(X.O.norm_Ω (hRg t ht)).2, X.B.hη])).symm)
    (by
      intro t ht
      have hc1 : ContinuousAt (fun w : ℂ => detP (fderiv ℝ (Ω p X.B.a) (eC w)))
          (V.Fl t (X.L.E θ)) := by
        have hd := ((X.O.Ω_contDiffAt (hRg t ht)).fderiv_right (m := 0) (by simp)).continuousAt
        exact (DiskDyn.CenterChart.detP_continuous.continuousAt.comp hd).comp
          eC.continuous.continuousAt
      exact (ContinuousAt.comp (f := fun s => V.Fl s (X.L.E θ)) hc1
        (V.Fl_continuous_t _).continuousAt).continuousWithinAt)
  have hgc : ContinuousOn (fun t => ‖X.Ωc (V.Fl t (X.L.E θ))‖) (Icc 0 T) := fun t ht =>
    (continuous_norm.continuousAt.comp (ContinuousAt.comp (f := fun s => V.Fl s (X.L.E θ))
      (X.Ωc_contDiffAt (hRg t ht)).continuousAt
      (V.Fl_continuous_t _).continuousAt)).continuousWithinAt
  have hendT : ‖z'‖ ≤ ‖X.Ωc (V.Fl T (X.L.E θ))‖ := by
    have hrad : ∀ w : ℂ, eC w ∈ X.O.Rg → ‖X.Ωc w‖ = 1 - ρu p (eC w) / X.B.a := by
      intro w hw
      rw [Ωc, show ‖eC.symm (Ω p X.B.a (eC w))‖ = Twist.rad (Ω p X.B.a (eC w)) by
        rw [Twist.rad, ← CollarData.cz_normSq, Complex.normSq_eq_norm_sq,
          Real.sqrt_sq (norm_nonneg _)]; rfl, X.O.rad_Ω hw]
    rw [hrad _ (X.E_Rg θ'), hrad _ (hRg T ⟨hT0, le_rfl⟩)]
    have hsep := X.hsep (eC (X.L.E θ')) (eC (V.Fl T (X.L.E θ)))
      (by rw [planeNormSq_eC, X.L.norm_E]) (by rw [planeNormSq_eC, hTn])
    have := X.B.ha
    have : ρu p (eC (V.Fl T (X.L.E θ))) / X.B.a ≤ ρu p (eC (X.L.E θ')) / X.B.a :=
      div_le_div_of_nonneg_right hsep this.le
    linarith
  have hstart : ‖X.Ωc (V.Fl 0 (X.L.E θ))‖ ≤ ‖z'‖ := by rw [V.Fl_zero]; exact hle
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc hT0 hgc ⟨hstart, hendT⟩
  simp only at hteq
  rw [hcorr t ht] at hteq
  set σ := ∫ s in (0 : ℝ)..t, h (V.Fl s (X.L.E θ))
  have hσ0 : 0 ≤ σ := by
    by_contra hneg
    push Not at hneg
    have hout' : ∀ y : ℂ, ‖y‖ = ‖z‖ → 0 < ip (W.X y) y := X.Bd_out hzA.1.le hzA.2.le
    have := W.stay_in_back (lt_of_lt_of_le (by linarith [X.B.hη2]) hzA.1.le) hout' (s := 0)
      (by rw [W.Fl_zero]) hneg
    rw [hteq] at this
    linarith
  have hst : σ = τ - τ' := by
    refine X.Bd_same_norm (z := z) ?_ ?_ ?_
    · rw [hteq]; exact hz'A.1.le
    · rw [hteq]; exact hz'A.2.le
    · rw [hteq, ← hz']
  have hpt : X.Ωc (V.Fl t (X.L.E θ)) = z' := by
    rw [hcorr t ht]
    show W.Fl σ z = z'
    rw [hst, ← hz']
  have hu := X.Ωc_injOn (hRg t ht) (X.E_Rg θ') hpt
  have h1 : ‖V.Fl 0 (X.L.E θ)‖ = X.L.SB.R := by rw [V.Fl_zero, X.L.SB_R, X.L.norm_E]
  have h2 : ‖V.Fl t (X.L.E θ)‖ = X.L.SB.R := by rw [hu, X.L.SB_R, X.L.norm_E]
  have := X.L.SB.cross_unique h1 h2
  rw [← this, V.Fl_zero] at hu
  exact hu
theorem e_inj {θ θ' : ℝ} (he : X.e θ = X.e θ') :
    Complex.exp (θ * Complex.I) = Complex.exp (θ' * Complex.I) := by
  rcases le_total ‖X.Ωc (X.L.E θ)‖ ‖X.Ωc (X.L.E θ')‖ with h | h
  · exact X.L.E_inj (X.e_inj_aux he h)
  · exact X.L.E_inj (X.e_inj_aux he.symm h).symm
end ExitSetup
end
end Exit
end
section
open Set Filter Topology Complex
open scoped ContDiff Real ComplexConjugate
namespace Lift
noncomputable section
lemma sign_const {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) :
    (∀ x, 0 < f x) ∨ (∀ x, f x < 0) := by
  rcases lt_or_gt_of_ne (h0 0) with h | h
  · right; intro x; by_contra hx; push Not at hx
    obtain ⟨c, _, hc⟩ := intermediate_value_uIcc (a := 0) (b := x) hf.continuousOn
      (Set.mem_uIcc.2 (Or.inl ⟨h.le, hx⟩))
    exact h0 c hc
  · left; intro x; by_contra hx; push Not at hx
    obtain ⟨c, _, hc⟩ := intermediate_value_uIcc (a := 0) (b := x) hf.continuousOn
      (Set.mem_uIcc.2 (Or.inr ⟨hx, h.le⟩))
    exact h0 c hc
lemma deriv_bounds {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hpos : ∀ θ, 0 < deriv L θ)
    (hper : Function.Periodic (deriv L) (2 * π)) :
    ∃ m M : ℝ, 0 < m ∧ ∀ θ, m ≤ deriv L θ ∧ deriv L θ ≤ M := by
  have hc : Continuous (deriv L) := hL.continuous_deriv (by simp)
  have hK : IsCompact (Icc 0 (2 * π)) := isCompact_Icc
  have hne : (Icc 0 (2 * π)).Nonempty := ⟨0, le_rfl, by positivity⟩
  obtain ⟨a, _, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  obtain ⟨b, _, hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
  refine ⟨deriv L a, deriv L b, hpos a, fun θ => ?_⟩
  obtain ⟨y, hy, hθy⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  rw [hθy]
  exact ⟨isMinOn_iff.1 hmin y (Ico_subset_Icc_self hy), isMaxOn_iff.1 hmax y (Ico_subset_Icc_self hy)⟩
lemma lower_line {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) {m : ℝ} (hm : ∀ θ, m ≤ deriv L θ) :
    Monotone fun θ => L θ - m * θ := by
  have hd : ∀ θ, HasDerivAt (fun θ => L θ - m * θ) (deriv L θ - m) θ := fun θ => by
    have := ((hL.differentiable (by simp)) θ).hasDerivAt.sub ((hasDerivAt_id θ).const_mul m)
    exact this.congr_deriv (by simp)
  exact monotone_of_deriv_nonneg (fun θ => (hd θ).differentiableAt)
    (fun θ => by rw [(hd θ).deriv]; linarith [hm θ])
theorem exists_circleLift {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hpos : ∀ θ, 0 < deriv L θ)
    (hper : Function.Periodic (deriv L) (2 * π))
    (hn : ∃ n : ℤ, ∀ θ, L (θ + 2 * π) = L θ + 2 * π * n)
    (hinj : ∀ θ θ' : ℝ, exp (L θ * I) = exp (L θ' * I) → exp (θ * I) = exp (θ' * I)) :
    ∃ C : Twist.CircleLift, ∀ ϑ, L (C.T ϑ) = ϑ := by
  obtain ⟨m, M, hm, hmM⟩ := deriv_bounds hL hpos hper
  have hcont : Continuous L := hL.continuous
  have hdiff : Differentiable ℝ L := hL.differentiable (by simp)
  have hmono : StrictMono L := strictMono_of_deriv_pos hpos
  obtain ⟨n, hn⟩ := hn
  have hn1 : n = 1 := by
    have h2π := Real.two_pi_pos
    have hpos' : 0 < (n : ℝ) := by
      have := hmono (show (0 : ℝ) < 0 + 2 * π by linarith)
      rw [hn 0] at this
      nlinarith
    have hn0 : 1 ≤ n := by exact_mod_cast hpos'
    by_contra hne
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hL2 : L (2 * π) = L 0 + 2 * π * n := by rw [← hn 0, zero_add]
    obtain ⟨θ', hθ', hLθ'⟩ := intermediate_value_Icc h2π.le hcont.continuousOn
      (show L 0 + 2 * π ∈ Icc (L 0) (L (2 * π)) from ⟨by linarith, by rw [hL2]; nlinarith⟩)
    have hex : exp (L θ' * I) = exp (L 0 * I) := by
      rw [hLθ', Complex.exp_eq_exp_iff_exists_int]
      exact ⟨1, by push_cast; ring⟩
    have h1 := hinj θ' 0 hex
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hk' : θ' = k * (2 * π) := by
      have := congrArg Complex.im hk
      simpa using this
    have hθ0 : θ' ≠ 0 := by
      rintro rfl; linarith
    have hθ2 : θ' ≠ 2 * π := by
      rintro rfl
      rw [hL2] at hLθ'
      have : (n : ℝ) = 1 := by nlinarith
      exact hne (by exact_mod_cast this)
    have hk0 : (0 : ℝ) < k := by
      have : 0 < θ' := lt_of_le_of_ne hθ'.1 (Ne.symm hθ0)
      rw [hk'] at this; nlinarith
    have hk1 : (k : ℝ) < 1 := by
      have : θ' < 2 * π := lt_of_le_of_ne hθ'.2 hθ2
      rw [hk'] at this; nlinarith
    have : (0 : ℤ) < k := by exact_mod_cast hk0
    have : k < (1 : ℤ) := by exact_mod_cast hk1
    omega
  subst hn1
  have htop : Tendsto L atTop atTop := by
    have hlow := lower_line hL (fun θ => (hmM θ).1)
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left atTop (L 0)
      (tendsto_id.const_mul_atTop hm))
    filter_upwards [eventually_ge_atTop 0] with θ hθ
    have := hlow hθ
    simp only [mul_zero, sub_zero] at this
    simp only [id]; linarith
  have hbot : Tendsto L atBot atBot := by
    have hlow := lower_line hL (fun θ => (hmM θ).1)
    refine tendsto_atBot_mono' atBot ?_ (tendsto_atBot_add_const_left atBot (L 0)
      (tendsto_id.const_mul_atBot hm))
    filter_upwards [eventually_le_atBot 0] with θ hθ
    have := hlow hθ
    simp only [mul_zero, sub_zero] at this
    simp only [id]; linarith
  have hsurj : Function.Surjective L := hcont.surjective htop hbot
  set Φ := (StrictMono.orderIsoOfSurjective L hmono hsurj).toHomeomorph
  have hΦ : (Φ : ℝ → ℝ) = L := rfl
  have hLT : ∀ ϑ, L (Φ.symm ϑ) = ϑ := fun ϑ => by
    have := Φ.apply_symm_apply ϑ
    rwa [hΦ] at this
  have hsmooth : ContDiff ℝ ∞ (Φ.symm : ℝ → ℝ) :=
    Φ.contDiff_symm_deriv (f' := deriv L) (fun x => (hpos x).ne')
      (fun x => (hdiff x).hasDerivAt) hL
  have hTd : ∀ ϑ, HasDerivAt (Φ.symm : ℝ → ℝ) (deriv L (Φ.symm ϑ))⁻¹ ϑ := fun ϑ =>
    HasDerivAt.of_local_left_inverse Φ.symm.continuous.continuousAt
      (hdiff _).hasDerivAt (hpos _).ne' (Eventually.of_forall hLT)
  have hM : 0 < M := lt_of_lt_of_le (hpos 0) (hmM 0).2
  refine ⟨⟨Φ.symm, hsmooth, fun ϑ => ?_, min 1 M⁻¹, lt_min one_pos (inv_pos.2 hM),
    min_le_left _ _, fun ϑ => ?_⟩, hLT⟩
  · apply hmono.injective
    rw [hLT, hn, hLT]; push_cast; ring
  · rw [(hTd ϑ).deriv]
    refine le_trans (min_le_right _ _) ?_
    exact inv_anti₀ (hpos _) (hmM _).2
def w (e : ℝ → ℂ) (θ : ℝ) : ℝ := (conj (e θ) * deriv e θ).im
def ℓ (e : ℝ → ℂ) (θ : ℝ) : ℝ := arg (e 0) + ∫ t in (0 : ℝ)..θ, w e t
variable {e : ℝ → ℂ}
lemma deriv_e (he : ContDiff ℝ ∞ e) (hn : ∀ θ, ‖e θ‖ = 1) (θ : ℝ) :
    deriv e θ = (w e θ * I) * e θ := by
  have hd := ((he.differentiable (by simp)) θ).hasDerivAt
  have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (2 * Planar.ip (deriv e θ) (e θ)) θ := by
    have := DiskDyn.hasDerivAt_normSq_complex hd
    simp only [hn, one_pow] at this
    exact this
  have hip : Planar.ip (deriv e θ) (e θ) = 0 := by
    have := h1.unique (hasDerivAt_const θ (1 : ℝ)); linarith
  have hnorm : (e θ).re ^ 2 + (e θ).im ^ 2 = 1 := by
    have := Complex.sq_norm (e θ)
    rw [hn θ, Complex.normSq_apply] at this
    nlinarith
  simp only [Planar.ip] at hip
  apply Complex.ext
  · simp [w]; linear_combination (-(deriv e θ).re) * hnorm + (e θ).re * hip
  · simp [w]; linear_combination (-(deriv e θ).im) * hnorm + (e θ).im * hip
lemma w_contDiff (he : ContDiff ℝ ∞ e) : ContDiff ℝ ∞ (w e) := by
  have h1 : ContDiff ℝ ∞ (fun θ => conj (e θ)) := Complex.conjCLE.contDiff.comp he
  have h2 : ContDiff ℝ ∞ (deriv e) := (contDiff_infty_iff_deriv.1 he).2
  have h3 := Complex.imCLM.contDiff.comp (h1.mul h2)
  exact h3
lemma ℓ_hasDerivAt (he : ContDiff ℝ ∞ e) (θ : ℝ) : HasDerivAt (ℓ e) (w e θ) θ :=
  (((w_contDiff he).continuous.integral_hasStrictDerivAt 0 θ).hasDerivAt).const_add _
lemma ℓ_deriv (he : ContDiff ℝ ∞ e) : deriv (ℓ e) = w e :=
  funext fun θ => (ℓ_hasDerivAt he θ).deriv
lemma ℓ_contDiff (he : ContDiff ℝ ∞ e) : ContDiff ℝ ∞ (ℓ e) :=
  contDiff_infty_iff_deriv.2 ⟨fun θ => (ℓ_hasDerivAt he θ).differentiableAt, by
    rw [ℓ_deriv he]; exact w_contDiff he⟩
lemma exp_ℓ (he : ContDiff ℝ ∞ e) (hn : ∀ θ, ‖e θ‖ = 1) (θ : ℝ) :
    exp (ℓ e θ * I) = e θ := by
  set g : ℝ → ℂ := fun θ => exp (-(ℓ e θ : ℂ) * I) * e θ
  have hg : ∀ θ, HasDerivAt g 0 θ := fun θ => by
    have hd := ((he.differentiable (by simp)) θ).hasDerivAt
    have h1 : HasDerivAt (fun θ => -(ℓ e θ : ℂ) * I) (-(w e θ : ℂ) * I) θ :=
      ((ℓ_hasDerivAt he θ).ofReal_comp.neg).mul_const I
    have h3 := h1.cexp.mul hd
    refine h3.congr_deriv ?_
    rw [deriv_e he hn θ]; ring
  have hc := is_const_of_deriv_eq_zero (fun θ => (hg θ).differentiableAt) (fun θ => (hg θ).deriv)
    θ 0
  have hg0 : g 0 = 1 := by
    simp only [g, ℓ, intervalIntegral.integral_same, add_zero]
    set a := arg (e 0) with ha
    have h0 : e 0 = exp (a * I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (e 0)]
      rw [hn 0, Complex.ofReal_one, one_mul]
    rw [h0, ← Complex.exp_add]
    simp
  have : exp (ℓ e θ * I) * g θ = e θ := by
    simp only [g]; rw [← mul_assoc, ← Complex.exp_add]; simp
  rw [hc, hg0, mul_one] at this
  exact this
lemma deriv_periodic (hp : ∀ θ, e (θ + 2 * π) = e θ) (θ : ℝ) :
    deriv e (θ + 2 * π) = deriv e θ := by
  have hpe : (fun θ => e (θ + 2 * π)) = e := funext hp
  have := deriv_comp_add_const (f := e) (a := 2 * π) (x := θ)
  rw [hpe] at this; exact this.symm
lemma w_periodic (hp : ∀ θ, e (θ + 2 * π) = e θ) : Function.Periodic (w e) (2 * π) := fun θ => by
  simp only [w, hp, deriv_periodic hp]
lemma degree (he : ContDiff ℝ ∞ e) (hn : ∀ θ, ‖e θ‖ = 1) (hp : ∀ θ, e (θ + 2 * π) = e θ) :
    ∃ n : ℤ, ∀ θ, ℓ e (θ + 2 * π) = ℓ e θ + 2 * π * n := by
  set k : ℝ → ℝ := fun θ => ℓ e (θ + 2 * π) - ℓ e θ
  have hk : ∀ θ, HasDerivAt k 0 θ := fun θ => by
    have h1 := ((ℓ_hasDerivAt he (θ + 2 * π)).comp_add_const θ (2 * π)).sub (ℓ_hasDerivAt he θ)
    refine h1.congr_deriv ?_
    rw [w_periodic hp θ, sub_self]
  have hc := is_const_of_deriv_eq_zero (fun θ => (hk θ).differentiableAt) (fun θ => (hk θ).deriv)
  have hex : exp (ℓ e (0 + 2 * π) * I) = exp (ℓ e 0 * I) := by
    rw [exp_ℓ he hn, exp_ℓ he hn, hp]
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 hex
  have hn'' : ℓ e (0 + 2 * π) = ℓ e 0 + 2 * π * n := by
    have := congrArg Complex.im hn'
    simp at this; rw [zero_add]; linarith
  refine ⟨n, fun θ => ?_⟩
  have := hc θ 0
  simp only [k] at this
  linarith
theorem exists_twist (he : ContDiff ℝ ∞ e) (hn : ∀ θ, ‖e θ‖ = 1)
    (hp : ∀ θ, e (θ + 2 * π) = e θ) (hd : ∀ θ, deriv e θ ≠ 0)
    (hi : ∀ θ θ' : ℝ, e θ = e θ' → exp (θ * I) = exp (θ' * I)) :
    ∃ (C : Twist.CircleLift) (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ ϑ, e (C.T ϑ) = exp (s * ϑ * I) := by
  have hw0 : ∀ θ, w e θ ≠ 0 := fun θ h => hd θ (by rw [deriv_e he hn θ, h]; simp)
  obtain ⟨n, hdeg⟩ := degree he hn hp
  rcases sign_const (w_contDiff he).continuous hw0 with hpos | hneg
  · obtain ⟨C, hC⟩ := exists_circleLift (ℓ_contDiff he) (fun θ => by rw [ℓ_deriv he]; exact hpos θ)
      (by rw [ℓ_deriv he]; exact w_periodic hp) ⟨n, hdeg⟩
      (fun θ θ' h => hi θ θ' (by rwa [exp_ℓ he hn, exp_ℓ he hn] at h))
    refine ⟨C, 1, Or.inl rfl, fun ϑ => ?_⟩
    rw [← exp_ℓ he hn, hC]; simp
  · set L : ℝ → ℝ := fun θ => -ℓ e θ
    have hLd : deriv L = fun θ => -w e θ := by
      funext θ; exact ((ℓ_hasDerivAt he θ).neg).deriv
    have hexpL : ∀ θ, exp (L θ * I) = (exp (ℓ e θ * I))⁻¹ := fun θ => by
      rw [← Complex.exp_neg]; simp [L]
    obtain ⟨C, hC⟩ := exists_circleLift (L := L) (ℓ_contDiff he).neg
      (fun θ => by rw [hLd]; linarith [hneg θ])
      (by rw [hLd]; exact fun θ => by show -w e (θ + 2 * π) = -w e θ; rw [w_periodic hp θ]) ⟨-n, fun θ => by simp only [L, hdeg]; push_cast; ring⟩
      (fun θ θ' h => hi θ θ' (by rwa [hexpL, hexpL, inv_inj, exp_ℓ he hn, exp_ℓ he hn] at h))
    refine ⟨C, -1, Or.inr rfl, fun ϑ => ?_⟩
    have h1 := hC ϑ
    simp only [L] at h1
    rw [← exp_ℓ he hn, show ℓ e (C.T ϑ) = -ϑ by linarith]; simp
end
end Lift
namespace Exit.ExitSetup
open Rounding BirkhoffGlobalSection
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Rounding.Collar D}
  {S : Rounding.RoundSetup C} {p : S.Params} (X : ExitSetup p)
theorem exists_untwist :
    ∃ (T : Twist.CircleLift) (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ ϑ, X.e (T.T ϑ) = exp (s * ϑ * I) :=
  Lift.exists_twist X.e_contDiff X.norm_e X.e_periodic X.e_deriv_ne fun _ _ h => X.e_inj h
end Exit.ExitSetup
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric
open scoped ContDiff Real
namespace Twist
noncomputable section
open DiskDyn Rounding
lemma radial_of_pdot_Jp {x b : Plane} (hb : planeNormSq b ≠ 0) (h : pdot x (Jp b) = 0) :
    x = (pdot x b / planeNormSq b) • b := by
  have h' : -(x 0 * b 1) + x 1 * b 0 = 0 := by
    simp only [pdot, Jp, Matrix.cons_val_zero, Matrix.cons_val_one] at h; linarith
  have hb' : b 0 ^ 2 + b 1 ^ 2 ≠ 0 := hb
  ext i; fin_cases i
  · show x 0 = (pdot x b / planeNormSq b) * b 0
    simp only [pdot, planeNormSq]
    field_simp
    linear_combination (-(b 1)) * h'
  · show x 1 = (pdot x b / planeNormSq b) * b 1
    simp only [pdot, planeNormSq]
    field_simp
    linear_combination (b 0) * h'
lemma fderiv_radial_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Plane → E}
    {b : Plane} (hG : DifferentiableAt ℝ G b) (hinv : ∀ᶠ s in 𝓝 (1 : ℝ), G (s • b) = G b) :
    fderiv ℝ G b b = 0 := by
  have hc : HasDerivAt (fun s : ℝ => s • b) b 1 := by
    have := (hasDerivAt_id (1 : ℝ)).smul_const b
    simpa using this
  have h1 : HasDerivAt (fun s : ℝ => G (s • b)) (fderiv ℝ G b b) 1 := by
    have hG' : HasFDerivAt G (fderiv ℝ G b) ((1 : ℝ) • b) := by rw [one_smul]; exact hG.hasFDerivAt
    exact hG'.comp_hasDerivAt 1 hc
  have h2 : HasDerivAt (fun s : ℝ => G (s • b)) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (G b)).congr_of_eventuallyEq hinv
  exact h1.unique h2
lemma fderiv_kills {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Plane → E}
    {b x : Plane} (hb : planeNormSq b ≠ 0) (hG : DifferentiableAt ℝ G b)
    (hinv : ∀ᶠ s in 𝓝 (1 : ℝ), G (s • b) = G b) (hx : pdot x (Jp b) = 0) :
    fderiv ℝ G b x = 0 := by
  rw [radial_of_pdot_Jp hb hx, map_smul, fderiv_radial_zero hG hinv, smul_zero]
lemma nz_smul {s : ℝ} (hs : 0 < s) (b : Plane) : nz (s • b) = nz b := by
  by_cases hb : planeNormSq b = 0
  · have : b = 0 := Exit.nz_ne_zero_iff.not_left.1 (by simpa using hb)
    subst this; simp
  · simp only [nz, Rounding.planeNormSq_smul, smul_smul]
    congr 1
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le, mul_inv]
    field_simp
lemma nz_inv : ∀ᶠ s in 𝓝 (1 : ℝ), ∀ b : Plane, nz (s • b) = nz b := by
  filter_upwards [lt_mem_nhds one_pos] with s hs b using nz_smul hs b
lemma Pg0_differentiableAt (b : Plane) : DifferentiableAt ℝ (Pg fun _ => (0 : ℝ)) b := by
  have hg := gq_hasFDerivAt (h := fun _ : Plane => (0 : ℝ)) (b := b) (differentiableAt_const _)
  have hν := (ν_contDiffAt (nrm_gq_pos b 0).ne').differentiableAt (by simp)
  exact hν.comp b hg.differentiableAt
lemma char_Pg0_radial (b : Plane) :
    pdot (diskCharacteristic (Pg fun _ => (0 : ℝ)) b) (Jp b) = 0 := by
  rw [diskChar_Pg (differentiableAt_const _)]
  simp [pdot, Jp]; ring
lemma char_radial_Pg0 {f : Plane → Phase} {Φ : Plane → Plane} {u : Plane} {c : Phase}
    (hc : nrm c = 1) (hΦ : DifferentiableAt ℝ Φ u)
    (hf : f =ᶠ[𝓝 u] fun v => Lu c (Pg (fun _ => (0 : ℝ)) (Φ v))) :
    pdot (fderiv ℝ Φ u (diskCharacteristic f u)) (Jp (Φ u)) = 0 := by
  have hP := Pg0_differentiableAt (Φ u)
  have hcomp : DifferentiableAt ℝ (fun v => Pg (fun _ => (0 : ℝ)) (Φ v)) u :=
    DifferentiableAt.comp (g := Pg fun _ => (0 : ℝ)) (f := Φ) u hP hΦ
  rw [Rounding.diskChar_congr' hf, diskChar_Lu hc hcomp]
  have := diskChar_comp (f := Pg fun _ => (0 : ℝ)) (ψ := Φ) hP hΦ
  rw [show (fun v => Pg (fun _ => (0 : ℝ)) (Φ v)) = (Pg fun _ => (0 : ℝ)) ∘ Φ from rfl, this,
    map_adjv]
  have h0 := char_Pg0_radial (Φ u)
  simp only [pdot, Pi.smul_apply, smul_eq_mul] at h0 ⊢
  linear_combination (detP (fderiv ℝ Φ u)) * h0
lemma char_radial_Gt (C : CircleLift) {r₀ L : ℝ} (hL : 6 ≤ L) {f : Plane → Phase} {Φ : Plane → Plane}
    {u : Plane} {c : Phase} (hc : nrm c = 1) (hΦ : DifferentiableAt ℝ Φ u)
    (hf : f =ᶠ[𝓝 u] fun v => Lu c (C.Gt r₀ L (Φ v))) (hR : rad (Φ u) < L + 1) :
    pdot (fderiv ℝ Φ u (diskCharacteristic f u)) (Jp (Φ u)) = 0 := by
  have hP := (C.Gt_contDiffAt (r₀ := r₀) hL (Φ u)).differentiableAt (by simp)
  have hcomp : DifferentiableAt ℝ (fun v => C.Gt r₀ L (Φ v)) u :=
    DifferentiableAt.comp (g := C.Gt r₀ L) (f := Φ) u hP hΦ
  rw [Rounding.diskChar_congr' hf, diskChar_Lu hc hcomp]
  have := diskChar_comp (f := C.Gt r₀ L) (ψ := Φ) hP hΦ
  rw [show (fun v => C.Gt r₀ L (Φ v)) = C.Gt r₀ L ∘ Φ from rfl, this, map_adjv]
  have h0 := C.Gt_char_radial (r₀ := r₀) hL hR
  simp only [pdot, Pi.smul_apply, smul_eq_mul] at h0 ⊢
  linear_combination (detP (fderiv ℝ Φ u)) * h0
end
end Twist
namespace Planar.LField
lemma const_of_firstIntegral {V : LField} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℂ → E} {z : ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hF : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ F (V.Fl t z) ∧
      fderiv ℝ F (V.Fl t z) (V.X (V.Fl t z)) = 0) :
    F (V.Fl T z) = F z := by
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => F (V.Fl t z)) 0 t := fun t ht => by
    have := (hF t ht).1.hasFDerivAt.comp_hasDerivAt t (V.Fl_deriv z t)
    rw [(hF t ht).2] at this; exact this
  have hc : ContinuousOn (fun t => F (V.Fl t z)) (Icc 0 T) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have := constant_of_has_deriv_right_zero hc (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    T ⟨hT, le_rfl⟩
  simpa [V.Fl_zero] using this
end Planar.LField
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric
open scoped ContDiff Real
namespace Twist
noncomputable section
open DiskDyn Rounding
open BirkhoffGlobalSection.Rounding.CollarData (cz)
namespace CircleLift
variable (C : CircleLift)
def Ξt (L : ℝ) (b : Plane) : Plane := rot ((1 - stp (L + 1) (rad b)) * C.δ (Complex.arg (cz b))) b
lemma Ξt_contDiffAt (L : ℝ) {b : Plane} (hb : b ≠ 0) : ContDiffAt ℝ ∞ (C.Ξt L) b := by
  have hδ : ContDiffAt ℝ ∞ (fun b => C.δ (Complex.arg (cz b))) b :=
    periodic_arg_contDiffAt C.δ_contDiff (fun θ k => C.δ_int θ k) hb
  have hs : ContDiffAt ℝ ∞ (fun b => 1 - stp (L + 1) (rad b)) b :=
    contDiffAt_const.sub ((stp_contDiff (L + 1)).contDiffAt.comp b (rad_contDiffAt hb))
  have hα : ContDiffAt ℝ ∞ (fun b => (1 - stp (L + 1) (rad b)) * C.δ (Complex.arg (cz b))) b :=
    hs.mul hδ
  exact rot_contDiff.contDiffAt.comp
    (f := fun b => (((1 - stp (L + 1) (rad b)) * C.δ (Complex.arg (cz b)), b) : ℝ × Plane)) b
    (hα.prodMk contDiffAt_id)
lemma Ξt_eq_Ξ {L : ℝ} (hL : 6 ≤ L) {b : Plane} (h : L ≤ rad b) : C.Ξt L b = C.Ξ L b := by
  simp only [Ξt, Ξ, sh, Sp_one (by linarith) h, one_mul]
lemma Ξt_inner {L : ℝ} {b : Plane} (h : rad b ≤ L + 1) :
    C.Ξt L b = rot (C.δ (Complex.arg (cz b))) b := by
  simp [Ξt, stp_zero h]
lemma Ξt_outer {L : ℝ} {b : Plane} (h : L + 2 ≤ rad b) : C.Ξt L b = b := by
  simp [Ξt, stp_one (show L + 1 + 1 ≤ rad b by linarith), rot_zero]
lemma planeNormSq_Ξt (L : ℝ) (b : Plane) : planeNormSq (C.Ξt L b) = planeNormSq b :=
  planeNormSq_rot _ _
end CircleLift
namespace TwistSetup.Params
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {S : TwistSetup D} (p : Params S)
def bt (u : Plane) : Plane := p.ψ (Fp D.disk u)
def Ft (u : Plane) : Plane := nz (p.C.Ξt p.L (p.bt u))
lemma bt_contDiffAt {u : Plane} (hu : u ∈ S.R) : ContDiffAt ℝ ∞ p.bt u := p.ψFp_contDiffAt hu
lemma eventually_rad_gt {u : Plane} (hu : u ∈ S.R) {c : ℝ} (h : c < rad (p.bt u)) :
    ∀ᶠ v in 𝓝 u, c < rad (p.bt v) :=
  ((rad_continuous.continuousAt.comp (p.bt_contDiffAt hu).continuousAt)).eventually
    (lt_mem_nhds h)
lemma eventually_smul_lt {b : Plane} {c : ℝ} (h : rad b < c) :
    ∀ᶠ s in 𝓝 (1 : ℝ), 0 < s ∧ rad (s • b) < c := by
  have ht : Tendsto (fun s : ℝ => s * rad b) (𝓝 1) (𝓝 (1 * rad b)) := tendsto_id.mul_const _
  rw [one_mul] at ht
  filter_upwards [lt_mem_nhds one_pos, ht.eventually (gt_mem_nhds h)] with s hs hs'
  exact ⟨hs, by rw [rad_smul hs.le]; exact hs'⟩
theorem Ft_char {u : Plane} (hu : u ∈ S.R) (hb : p.bt u ≠ 0) :
    DifferentiableAt ℝ p.Ft u ∧ fderiv ℝ p.Ft u (diskCharacteristic p.Dtw u) = 0 := by
  have hβ := (p.bt_contDiffAt hu).differentiableAt (by simp)
  have hΞ := (p.C.Ξt_contDiffAt p.L hb).differentiableAt (by simp)
  have hn0 : planeNormSq (p.C.Ξt p.L (p.bt u)) ≠ 0 := by
    rw [p.C.planeNormSq_Ξt]; exact Exit.nz_ne_zero_iff.2 hb
  have hnz := (nz_contDiffAt hn0).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (fun b => nz (p.C.Ξt p.L b)) (p.bt u) :=
    DifferentiableAt.comp (g := nz) (f := p.C.Ξt p.L) _ hnz hΞ
  have hF : DifferentiableAt ℝ p.Ft u :=
    DifferentiableAt.comp (g := fun b => nz (p.C.Ξt p.L b)) (f := p.bt) u hG hβ
  have hc : nrm (D.disk 0) = 1 := S.hE.p_nrm
  refine ⟨hF, ?_⟩
  rcases lt_or_ge (rad (p.bt u)) (p.L + 1) with hR | hR
  · -- the ray zone
    have hrad := char_radial_Gt p.C (r₀ := p.r₀) p.hL hc hβ (p.Dtw_eventually hu) hR
    have hd : fderiv ℝ p.Ft u = (fderiv ℝ (fun b => nz (p.C.Ξt p.L b)) (p.bt u)).comp
        (fderiv ℝ p.bt u) := fderiv_comp (g := fun b => nz (p.C.Ξt p.L b)) (f := p.bt) u hG hβ
    rw [hd, ContinuousLinearMap.comp_apply]
    refine fderiv_kills (Exit.nz_ne_zero_iff.2 hb) hG ?_ hrad
    filter_upwards [eventually_smul_lt hR] with s hs
    rw [p.C.Ξt_inner hs.2.le, p.C.Ξt_inner hR.le, arg_smul hs.1, rot_smul, nz_smul hs.1]
  · -- the untwisting zone
    have hRL : p.L < rad (p.bt u) := by linarith
    set Φ : Plane → Plane := fun v => p.r₀ • p.C.Ξ p.L (p.bt v)
    have hΦ : DifferentiableAt ℝ Φ u := by
      have h1 : DifferentiableAt ℝ (fun v => p.C.Ξ p.L (p.bt v)) u :=
        DifferentiableAt.comp (g := p.C.Ξ p.L) (f := p.bt) u
          ((p.C.Ξ_contDiffAt p.L (p.bt u)).differentiableAt (by simp)) hβ
      exact h1.const_smul p.r₀
    have hev : ∀ᶠ v in 𝓝 u, v ∈ S.R ∧ p.L < rad (p.bt v) :=
      Filter.Eventually.and (show ∀ᶠ v in 𝓝 u, v ∈ S.R from S.R_open.mem_nhds hu)
        (p.eventually_rad_gt hu hRL)
    have hf : p.Dtw =ᶠ[𝓝 u] fun v => Lu (D.disk 0) (Pg (fun _ => (0 : ℝ)) (Φ v)) := by
      filter_upwards [hev] with v hv
      rw [p.Dtw_of_R hv.1]
      show Lu (D.disk 0) (p.C.Gt p.r₀ p.L (p.bt v)) = _
      rw [CircleLift.Gt_eq, p.C.Hh_eq_zero p.hL (Or.inr hv.2.le), mul_zero]
      rfl
    have hrad := char_radial_Pg0 hc hΦ hf
    have hFΦ : p.Ft =ᶠ[𝓝 u] fun v => nz (Φ v) := by
      filter_upwards [hev] with v hv
      simp only [Ft, Φ, p.C.Ξt_eq_Ξ p.hL hv.2.le, nz_smul p.hr₀]
    have hΦ0 : planeNormSq (Φ u) ≠ 0 := by
      simp only [Φ, Rounding.planeNormSq_smul, p.C.planeNormSq_Ξ]
      exact mul_ne_zero (pow_ne_zero _ p.hr₀.ne') (Exit.nz_ne_zero_iff.2 hb)
    have hnzΦ := (nz_contDiffAt hΦ0).differentiableAt (by simp)
    rw [hFΦ.fderiv_eq, show (fun v => nz (Φ v)) = nz ∘ Φ from rfl,
      fderiv_comp (g := nz) (f := Φ) u hnzΦ hΦ, ContinuousLinearMap.comp_apply]
    exact fderiv_kills hΦ0 hnzΦ (nz_inv.mono fun s hs => hs _) hrad
end TwistSetup.Params
end
end Twist
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric
open scoped ContDiff Real
namespace Twist
noncomputable section
open DiskDyn Rounding
open BirkhoffGlobalSection.Rounding.CollarData (cz cz_injective)
def dir (α : ℝ) : Plane := eC (Complex.exp (α * Complex.I))
lemma cz_dir (α : ℝ) : cz (dir α) = Complex.exp (α * Complex.I) := by
  simp [dir, cz]
lemma planeNormSq_dir (α : ℝ) : planeNormSq (dir α) = 1 := by
  rw [dir, planeNormSq_eC, Complex.norm_exp_ofReal_mul_I]; norm_num
lemma nz_dir (α : ℝ) : nz (dir α) = dir α := nz_of_unit (planeNormSq_dir α)
lemma rot_dir (a α : ℝ) : rot a (dir α) = dir (a + α) := by
  apply cz_injective
  rw [cz_rot, cz_dir, cz_dir, ← Complex.exp_add]
  congr 1; push_cast; ring
lemma rad_dir (α : ℝ) : rad (dir α) = 1 := by simp [rad, planeNormSq_dir]
lemma eq_rad_smul_nz {b : Plane} (hb : b ≠ 0) : b = rad b • nz b := by
  have hr := rad_pos hb
  simp only [nz, smul_smul, rad] at hr ⊢
  rw [mul_inv_cancel₀ hr.ne', one_smul]
namespace CircleLift
variable (C : CircleLift)
lemma δ_arg_exp (ϑ : ℝ) : C.δ (Complex.arg (Complex.exp (ϑ * Complex.I))) = C.δ ϑ := by
  have h : Complex.exp (Complex.arg (Complex.exp (ϑ * Complex.I)) * Complex.I) =
      Complex.exp (ϑ * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (Complex.exp (ϑ * Complex.I))
    rw [Complex.norm_exp_ofReal_mul_I] at this
    simpa using this
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have : Complex.arg (Complex.exp (ϑ * Complex.I)) = ϑ + k * (2 * π) := by
    have := congrArg Complex.im hk
    simp at this; linarith
  rw [this, C.δ_int]
lemma Ξt_start {L : ℝ} {b : Plane} (hb : rad b ≤ L + 1) {k ϑ : ℝ} (hk : 0 < k)
    (hbk : b = k • dir ϑ) : nz (C.Ξt L b) = dir (C.T ϑ) := by
  rw [C.Ξt_inner hb, hbk, arg_smul hk, cz_dir, C.δ_arg_exp, rot_smul, nz_smul hk, rot_dir, nz_dir]
  congr 1; simp [δ]
end CircleLift
namespace TwistSetup
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K}
theorem Params.exists_small (S : TwistSetup D) (C : CircleLift) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Params S, p.C = C ∧ (p.L + 3) * p.r₀ ≤ ε := by
  obtain ⟨L, hL, hc⟩ := exists_L C.hm
  obtain ⟨MH, hMH⟩ := exists_MH C hL
  set μ := min (min S.m₁ S.m₂) 1
  have hμ : 0 < μ := lt_min (lt_min S.hm₁pos S.hm₂pos) one_pos
  set Q := (L + 2) ^ 2 + MH ^ 2 + 1
  have hQ : 0 < Q := by positivity
  set δ := Real.sqrt (μ / (2 * Q))
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδ2 : δ ^ 2 = μ / (2 * Q) := Real.sq_sqrt (by positivity)
  have hL2 : 0 < L + 2 := by linarith
  have hL3 : 0 < L + 3 := by linarith
  set r₀ := min (min (min 1 (S.ρ / 2 / (L + 2))) δ) (ε / (L + 3))
  have hr₀ : 0 < r₀ := lt_min (lt_min (lt_min one_pos (by have := S.hρ; positivity)) hδ)
    (by positivity)
  have hr₁ : r₀ ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr₂ : r₀ ≤ S.ρ / 2 / (L + 2) :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hr₃ : r₀ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₄ : r₀ ≤ ε / (L + 3) := min_le_right _ _
  have hsmall : (L + 2) * r₀ ≤ S.ρ / 2 := by
    rw [le_div_iff₀ hL2] at hr₂; linarith
  have hnear : r₀ ^ 2 * (L + 2) ^ 2 + r₀ ^ 4 * MH ^ 2 < μ := by
    have h4 : r₀ ^ 4 ≤ r₀ ^ 2 := by
      have : r₀ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg r₀]
    have h5 : r₀ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hr₀.le hr₃ 2
    have h6 : r₀ ^ 2 * (L + 2) ^ 2 + r₀ ^ 4 * MH ^ 2 ≤ r₀ ^ 2 * Q := by
      have := mul_le_mul_of_nonneg_right h4 (sq_nonneg MH)
      simp only [Q]; nlinarith [sq_nonneg r₀]
    have h7 : r₀ ^ 2 * Q ≤ δ ^ 2 * Q := mul_le_mul_of_nonneg_right h5 hQ.le
    rw [hδ2] at h7
    have h8 : μ / (2 * Q) * Q = μ / 2 := by field_simp
    linarith
  refine ⟨⟨C, L, r₀, hL, hc, hr₀, hsmall, MH, hMH, hnear⟩, rfl, ?_⟩
  show (L + 3) * r₀ ≤ ε
  rw [le_div_iff₀ hL3] at hr₄; linarith
namespace Params
variable {S : TwistSetup D} (p : Params S)
def Bz (c : ℝ) : Set Plane := {β | rad β ≤ c}
def Az (c : ℝ) : Set Plane := (fun β => bmi (p.r₀ • β)) '' Bz c
def Kz (c : ℝ) : Set Plane := S.gc.σ '' p.Az c
lemma Bz_compact (c : ℝ) : IsCompact (Bz c) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le rad_continuous continuous_const) ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨|c|, fun β hβ => ?_⟩
  rw [mem_closedBall, dist_zero_right]
  have h1 := Rounding.sq_norm_le_planeNormSq β
  have h2 : rad β ^ 2 = planeNormSq β := Real.sq_sqrt (Rounding.planeNormSq_nonneg β)
  have h3 : rad β ≤ c := hβ
  have h4 : 0 ≤ rad β := Real.sqrt_nonneg _
  have h5 : c ≤ |c| := le_abs_self c
  nlinarith [norm_nonneg β]
lemma rL3 : (p.L + 3) * p.r₀ ≤ 9 / 16 * S.ρ := by
  have := p.hsmall; have := p.hL; have := p.hr₀; have := S.hρ
  have h1 : p.r₀ ≤ S.ρ / 16 := by nlinarith
  nlinarith
lemma Az_small {c : ℝ} (hc : c ≤ p.L + 3) {a : Plane} (ha : a ∈ p.Az c) :
    a ∈ closedBall (0 : Plane) (9 / 16 * S.ρ) := by
  obtain ⟨β, hβ, rfl⟩ := ha
  rw [mem_closedBall, dist_zero_right]
  have h1 := Rounding.sq_norm_le_planeNormSq (bmi (p.r₀ • β))
  have h2 : planeNormSq (bmi (p.r₀ • β)) ≤ planeNormSq (p.r₀ • β) := by
    rw [planeNormSq_bmi]
    have h0 := Rounding.planeNormSq_nonneg (p.r₀ • β)
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h3 : planeNormSq (p.r₀ • β) = p.r₀ ^ 2 * rad β ^ 2 := by
    rw [Rounding.planeNormSq_smul, planeNormSq_eq_rad_sq]
  have h4 : p.r₀ * rad β ≤ 9 / 16 * S.ρ := by
    have := p.rL3; have hb : rad β ≤ c := hβ; have := p.hr₀
    nlinarith
  have h5 : 0 ≤ p.r₀ * rad β := mul_nonneg p.hr₀.le (Real.sqrt_nonneg _)
  have hρ := S.hρ
  nlinarith [norm_nonneg (bmi (p.r₀ • β))]
lemma Az_V {c : ℝ} (hc : c ≤ p.L + 3) {a : Plane} (ha : a ∈ p.Az c) : a ∈ S.gc.V :=
  S.hball (closedBall_subset_closedBall (by linarith [S.hρ]) (p.Az_small hc ha))
lemma Kz_compact {c : ℝ} (hc : c ≤ p.L + 3) : IsCompact (p.Kz c) :=
  ((Bz_compact c).image (bmi_contDiff.continuous.comp (continuous_const_smul p.r₀))).image_of_continuousOn
    fun a ha => (S.gc.smooth a (p.Az_V hc ha)).continuousAt.continuousWithinAt
lemma Kz_R {c : ℝ} (hc : c ≤ p.L + 3) {u : Plane} (hu : u ∈ p.Kz c) : u ∈ S.R := by
  obtain ⟨a, ha, rfl⟩ := hu
  refine ⟨S.gc.σ_mem (p.Az_V hc ha), ?_⟩
  rw [mem_preimage, S.gc.F_σ (p.Az_V hc ha), mem_ball]
  have := p.Az_small hc ha
  rw [mem_closedBall] at this
  linarith [S.hρ]
lemma mem_Az_iff {c : ℝ} {a : Plane} (ha : planeNormSq a < 1) :
    a ∈ p.Az c ↔ rad (p.ψ a) ≤ c := by
  constructor
  · rintro ⟨β, hβ, rfl⟩
    have : p.ψ (bmi (p.r₀ • β)) = β := by
      simp [ψ, bm_bmi, smul_smul, inv_mul_cancel₀ p.hr₀.ne']
    rw [this]; exact hβ
  · intro h
    refine ⟨p.ψ a, h, ?_⟩
    simp only [ψ, smul_smul, mul_inv_cancel₀ p.hr₀.ne', one_smul, bmi_bm ha]
lemma rad_bt_Kz {c : ℝ} (hc : c ≤ p.L + 3) {u : Plane} (hu : u ∈ p.Kz c) : rad (p.bt u) ≤ c := by
  have hR := p.Kz_R hc hu
  obtain ⟨a, ha, rfl⟩ := hu
  rw [bt, S.gc.F_σ (p.Az_V hc ha)]
  have hlt : planeNormSq a < 1 := by
    have h := S.Fp_lt hR
    rwa [S.gc.F_σ (p.Az_V hc ha)] at h
  exact (p.mem_Az_iff hlt).1 ha
lemma mem_Kz_of {c : ℝ} {u : Plane} (hu : u ∈ S.R) (h : rad (p.bt u) ≤ c) : u ∈ p.Kz c :=
  ⟨_, (p.mem_Az_iff (S.Fp_lt hu)).2 h, S.gc.left u hu.1⟩
lemma bt_zero : p.bt 0 = 0 := by simp [bt, Fp_zero S.hE, ψ, bm, planeNormSq]
lemma not_mem_M {u : Plane} (hu : u ∈ S.R) (h : rad (p.bt u) < 2) : u ∉ p.M := by
  intro hM
  have ha := p.Fp_mem_A hM
  rw [p.mem_A_iff (S.Fp_lt hu)] at ha
  exact absurd ha.1 (not_le.2 h)
def Win : Set Plane := {u | u ∈ S.R ∧ rad (p.bt u) < 2}
lemma Win_open : IsOpen p.Win := by
  have hc : ContinuousOn (fun u => rad (p.bt u)) S.R := fun u hu =>
    (rad_continuous.continuousAt.comp (p.bt_contDiffAt hu).continuousAt).continuousWithinAt
  exact hc.isOpen_inter_preimage S.R_open isOpen_Iio
lemma Dtw_zero : p.Dtw 0 = D.disk 0 := p.eq_off 0 p.zero_not_mem
def ccT : CenterChart p.twisted where
  W := p.Win
  Wopen := p.Win_open
  zero_mem := ⟨S.zero_mem_R, by rw [p.bt_zero]; simp [rad, planeNormSq]⟩
  φ := S.cc.φ
  φ0 := S.cc.φ0
  smooth u hu := S.cc.smooth u (S.R_W hu.1)
  inj := S.cc.inj.mono fun u hu => S.R_W hu.1
  eq u hu := by
    rw [twisted_disk, p.eq_off u (p.not_mem_M hu.1 hu.2), p.Dtw_zero]
    exact S.cc.eq u (S.R_W hu.1)
  lt1 u hu := S.cc.lt1 u (S.R_W hu.1)
  det0 := S.cc.det0
lemma bt_eq {u : Plane} (hu : u ∈ S.R) : p.bt u = p.r₀⁻¹ • bm (S.cc.φ u) := by
  rw [bt, ψ, S.Fp_eq_φ (S.R_W hu)]
lemma Ft_start {u : Plane} (hu : u ∈ p.Win) {s ϑ : ℝ} (hs : 0 < s)
    (hφ : S.cc.φ u = s • dir ϑ) : p.Ft u = dir (p.C.T ϑ) := by
  have hlt : planeNormSq (S.cc.φ u) < 1 := S.cc.lt1 u (S.R_W hu.1)
  have hb : p.bt u = (p.r₀⁻¹ * ((Real.sqrt (1 - planeNormSq (S.cc.φ u)))⁻¹ * s)) • dir ϑ := by
    rw [p.bt_eq hu.1, bm, hφ, smul_smul, smul_smul]
    congr 1; ring
  have hk : 0 < p.r₀⁻¹ * ((Real.sqrt (1 - planeNormSq (S.cc.φ u)))⁻¹ * s) := by
    have := p.hr₀
    have : 0 < Real.sqrt (1 - planeNormSq (S.cc.φ u)) := Real.sqrt_pos.2 (by linarith)
    positivity
  exact p.C.Ξt_start (by linarith [hu.2, p.hL]) hk hb
lemma Ft_outer {u : Plane} (h : p.L + 2 ≤ rad (p.bt u)) : p.Ft u = nz (p.bt u) := by
  rw [Ft, p.C.Ξt_outer h]
end Params
end TwistSetup
end
end Twist
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Planar.LField
lemma Fl_ne_zero {V : LField} (h0 : V.X 0 = 0) {z : ℂ} (hz : z ≠ 0) (t : ℝ) : V.Fl t z ≠ 0 := by
  intro h
  apply hz
  have h1 : V.Fl (-t) (V.Fl t z) = z := by rw [← V.Fl_add, add_neg_cancel, V.Fl_zero]
  rw [← h1, h, V.Fl_fixed h0]
end Planar.LField
namespace Twist
noncomputable section
open DiskDyn Rounding
namespace TwistSetup.Params
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {S : TwistSetup D} (p : Params S)
lemma bt_ne_zero {u : Plane} (hu : u ∈ S.R) (hu0 : u ≠ 0) : p.bt u ≠ 0 := by
  rw [p.bt_eq hu]
  have hφ : S.cc.φ u ≠ 0 := fun h' =>
    hu0 (S.cc.inj (S.R_W hu) S.cc.zero_mem (h'.trans S.cc.φ0.symm))
  have hlt := S.cc.lt1 u (S.R_W hu)
  have hs : (Real.sqrt (1 - planeNormSq (S.cc.φ u)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (by linarith)).ne'
  simp only [bm, smul_smul]
  exact smul_ne_zero (mul_ne_zero (inv_ne_zero p.hr₀.ne') hs) hφ
lemma char_twisted_zero : Yc p.twisted.disk 0 = 0 := by
  have h0 : (0 : Plane) ∈ openUnitDisk := by simp [openUnitDisk, planeNormSq]
  simp [Yc, (p.twisted.characteristic_zero 0 h0).2 rfl]
theorem twisted_orbit (L : LeafData p.twisted) (hcc : L.cc = p.ccT)
    (hK : ∀ u ∈ p.Kz (p.L + 3), ‖eC.symm u‖ < L.sdf.ρ₁) (ϑ : ℝ) :
    ∃ t : ℝ, eC (L.V.Fl t (L.st ϑ)) ∈ S.R ∧
      p.bt (eC (L.V.Fl t (L.st ϑ))) = (p.L + 3) • dir (p.C.T ϑ) := by
  set γ : ℝ → ℂ := fun t => L.V.Fl t (L.st ϑ)
  have hγc : Continuous γ := L.V.Fl_continuous_t _
  set Z : Set ℂ := {w | eC w ∈ S.R ∧ rad (p.bt (eC w)) < p.L + 3}
  have hZo : IsOpen Z := by
    have hc : ContinuousOn (fun w => rad (p.bt (eC w))) (eC ⁻¹' S.R) := fun w hw =>
      (rad_continuous.continuousAt.comp ((p.bt_contDiffAt hw).continuousAt.comp
        eC.continuous.continuousAt)).continuousWithinAt
    exact hc.isOpen_inter_preimage (S.R_open.preimage eC.continuous) isOpen_Iio
  have hKc : IsClosed (eC ⁻¹' p.Kz (p.L + 3)) :=
    (p.Kz_compact le_rfl).isClosed.preimage eC.continuous
  have hZK : ∀ w ∈ Z, eC w ∈ p.Kz (p.L + 3) := fun w hw => p.mem_Kz_of hw.1 hw.2.le
  have hKρ : ∀ w : ℂ, eC w ∈ p.Kz (p.L + 3) → ‖w‖ < L.sdf.ρ₁ := fun w hw => by
    have := hK _ hw; rwa [ContinuousLinearEquiv.symm_apply_apply] at this
  have hst_in : ‖L.st ϑ‖ ≤ L.r₁ := by linarith [L.norm_st ϑ, L.hrl₁, L.hr₁]
  have hstW : eC (L.st ϑ) ∈ p.Win := by
    have := (L.hr₁W _ hst_in).1
    rw [hcc] at this; exact this
  have h0Z : γ 0 ∈ Z := by
    show L.V.Fl 0 (L.st ϑ) ∈ Z
    rw [L.V.Fl_zero]; exact ⟨hstW.1, by linarith [hstW.2, p.hL]⟩
  obtain ⟨T, hT0, hTe⟩ := L.SB.cross_exists (L.st_ne ϑ) (by rw [L.SB_R]; exact L.st_norm_le ϑ)
  have hTZ : γ T ∉ Z := fun h => by
    have := hKρ _ (hZK _ h)
    rw [show ‖γ T‖ = L.SB.R from hTe, L.SB_R] at this
    exact lt_irrefl _ this
  set s : Set ℝ := Icc 0 T ∩ γ ⁻¹' Zᶜ
  have hs : IsCompact s := isCompact_Icc.inter_right (hZo.isClosed_compl.preimage hγc)
  obtain ⟨t₂, ⟨ht₂I, ht₂Z⟩, hleast⟩ := hs.exists_isLeast ⟨T, ⟨hT0, le_rfl⟩, hTZ⟩
  have hbefore : ∀ t ∈ Ico 0 t₂, γ t ∈ Z := fun t ht => by
    by_contra hc
    have := hleast ⟨⟨ht.1, ht.2.le.trans ht₂I.2⟩, hc⟩
    linarith [ht.2]
  have ht₂pos : 0 < t₂ := by
    rcases eq_or_lt_of_le ht₂I.1 with h | h
    · exact absurd (h ▸ h0Z) ht₂Z
    · exact h
  have hγt₂ : eC (γ t₂) ∈ p.Kz (p.L + 3) := by
    have hmem : γ t₂ ∈ eC ⁻¹' p.Kz (p.L + 3) := by
      have htend : Tendsto γ (𝓝[<] t₂) (𝓝 (γ t₂)) := (hγc.tendsto t₂).mono_left nhdsWithin_le_nhds
      refine hKc.mem_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT ht₂pos] with t ht
      exact hZK _ (hbefore t ⟨ht.1.le, ht.2⟩)
    exact hmem
  have hseg : ∀ t ∈ Icc 0 t₂, eC (γ t) ∈ p.Kz (p.L + 3) := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h]; exact hγt₂
    · exact hZK _ (hbefore t ⟨ht.1, h⟩)
  have hX0 : L.V.X 0 = 0 := by
    show L.sdf.Y 0 = 0
    rw [L.sdf.agree 0 (by simp; linarith [L.sdf.hρ₁, L.sdf.hρ₁₂])]
    exact p.char_twisted_zero
  have hne : ∀ t, γ t ≠ 0 := fun t => LField.Fl_ne_zero hX0 (L.st_ne ϑ) t
  have hFI : ∀ t ∈ Icc 0 t₂, DifferentiableAt ℝ (fun w => p.Ft (eC w)) (γ t) ∧
      fderiv ℝ (fun w => p.Ft (eC w)) (γ t) (L.V.X (γ t)) = 0 := fun t ht => by
    have hK' := hseg t ht
    have hR := p.Kz_R le_rfl hK'
    have hu0 : eC (γ t) ≠ 0 := fun h => hne t (eC.injective (h.trans (map_zero eC).symm))
    obtain ⟨hd, hz⟩ := p.Ft_char hR (p.bt_ne_zero hR hu0)
    have hcomp : DifferentiableAt ℝ (fun w => p.Ft (eC w)) (γ t) :=
      DifferentiableAt.comp (g := p.Ft) (f := fun w => eC w) (γ t) hd eC.differentiableAt
    refine ⟨hcomp, ?_⟩
    have hX : L.V.X (γ t) = eC.symm (diskCharacteristic p.Dtw (eC (γ t))) := by
      show L.sdf.Y (γ t) = _
      rw [L.sdf.agree _ (by linarith [hKρ _ hK', L.sdf.hρ₁₂])]
      rfl
    have hfd : fderiv ℝ (fun w => p.Ft (eC w)) (γ t) =
        (fderiv ℝ p.Ft (eC (γ t))).comp (eC : ℂ →L[ℝ] Plane) :=
      (hd.hasFDerivAt.comp (γ t) eC.hasFDerivAt).fderiv
    rw [hfd, hX, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    exact hz
  have hconst := LField.const_of_firstIntegral ht₂I.1 hFI
  have hφ : S.cc.φ (eC (L.st ϑ)) = L.s₀ • dir ϑ := by
    have h1 := L.ψ_st ϑ
    rw [hcc] at h1
    have h2 : eC.symm (S.cc.φ (eC (L.st ϑ))) = (L.s₀ : ℂ) * Complex.exp (ϑ * Complex.I) := h1
    have h3 := congrArg eC h2
    rw [ContinuousLinearEquiv.apply_symm_apply] at h3
    rw [h3, dir, ← map_smul, Complex.real_smul]
  have hstart : p.Ft (eC (L.st ϑ)) = dir (p.C.T ϑ) := p.Ft_start hstW L.hs₀ hφ
  set u := eC (γ t₂)
  have hR := p.Kz_R le_rfl hγt₂
  have hrad : rad (p.bt u) = p.L + 3 := by
    have h1 := p.rad_bt_Kz le_rfl hγt₂
    have h2 : ¬ rad (p.bt u) < p.L + 3 := fun h => ht₂Z ⟨hR, h⟩
    push Not at h2; linarith
  have hu0 : u ≠ 0 := fun h => hne t₂ (eC.injective (h.trans (map_zero eC).symm))
  have hb0 := p.bt_ne_zero hR hu0
  have hFu : p.Ft u = nz (p.bt u) := p.Ft_outer (by rw [hrad]; linarith)
  refine ⟨t₂, hR, ?_⟩
  show p.bt u = _
  rw [eq_rad_smul_nz hb0, hrad, ← hFu]
  congr 1
  have : (fun w => p.Ft (eC w)) (γ t₂) = (fun w => p.Ft (eC w)) (L.st ϑ) := hconst
  simp only at this
  rw [this, hstart]
end TwistSetup.Params
end
end Twist
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real NNReal
namespace Planar.LField
lemma Fl_agree {V W : LField} {z : ℂ} {T : ℝ}
    (hX : ∀ t ∈ Icc 0 T, W.X (V.Fl t z) = V.X (V.Fl t z)) :
    ∀ t ∈ Icc 0 T, W.Fl t z = V.Fl t z := by
  set v : ℝ → ℂ → ℂ := fun _ => W.X
  have hv : ∀ t ∈ Ico (0 : ℝ) T, LipschitzOnWith W.L (v t) univ := fun _ _ =>
    W.lip.lipschitzOnWith
  set f : ℝ → ℂ := fun t => V.Fl t z
  set g : ℝ → ℂ := fun t => W.Fl t z
  have hf : ContinuousOn f (Icc 0 T) := (V.Fl_continuous_t z).continuousOn
  have hf' : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt f (v t (f t)) (Ici t) t := fun t ht => by
    have := V.Fl_deriv z t
    rw [← hX t (Ico_subset_Icc_self ht)] at this
    exact this.hasDerivWithinAt
  have hg : ContinuousOn g (Icc 0 T) := (W.Fl_continuous_t z).continuousOn
  have hg' : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt g (v t (g t)) (Ici t) t := fun t _ =>
    (W.Fl_deriv z t).hasDerivWithinAt
  have h0 : f 0 = g 0 := by simp only [f, g, V.Fl_zero, W.Fl_zero]
  intro t ht
  exact (ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) hv hf hf'
    (fun _ _ => trivial) hg hg' (fun _ _ => trivial) h0 ht).symm
lemma exitPt_agree {V W : LField} (S : V.SourceDisk) (S' : W.SourceDisk) (hR : S'.R = S.R)
    {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ S.R)
    (hX : ∀ t ∈ Icc 0 (S.exitTime w), W.X (V.Fl t w) = V.X (V.Fl t w)) :
    S'.exitPt w = S.exitPt w := by
  have hτ := S.exitTime_nonneg hw0 hw
  obtain ⟨t₁, -, ht₁⟩ := S.cross_exists hw0 hw
  have hspec := S.exitTime_spec ⟨t₁, ht₁⟩
  have hag := Fl_agree hX (S.exitTime w) ⟨hτ, le_rfl⟩
  have hW : ‖W.Fl (S.exitTime w) w‖ = S'.R := by rw [hag, hspec, hR]
  rw [SourceDisk.exitPt, SourceDisk.exitPt, S'.exitTime_eq hW, hag]
end Planar.LField
namespace Twist
noncomputable section
open DiskDyn Rounding
lemma rad_bm_mono {a : Plane} {l : ℝ} (hl : 1 ≤ l) (ha : planeNormSq (l • a) < 1) :
    rad (bm a) ≤ rad (bm (l • a)) := by
  have hla : planeNormSq (l • a) = l ^ 2 * planeNormSq a := Rounding.planeNormSq_smul _ _
  have h0 := Rounding.planeNormSq_nonneg a
  have hl2 : 1 ≤ l ^ 2 := by nlinarith
  have hle : planeNormSq a ≤ planeNormSq (l • a) := by
    rw [hla]; nlinarith [mul_le_mul_of_nonneg_right hl2 h0]
  have ha' : planeNormSq a < 1 := lt_of_le_of_lt hle ha
  apply Real.sqrt_le_sqrt
  rw [planeNormSq_bm ha', planeNormSq_bm ha]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
namespace TwistSetup.Params
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {S : TwistSetup D} (p : Params S)
lemma M_Kz {u : Plane} (hu : u ∈ p.M) : u ∈ p.Kz (p.L + 3) := by
  have hR := p.M_R hu
  have ha := p.Fp_mem_A hu
  rw [p.mem_A_iff (S.Fp_lt hR)] at ha
  exact p.mem_Kz_of hR (by have := ha.2; show rad (p.ψ (Fp D.disk u)) ≤ _; linarith)
lemma rad_bt_eq {u : Plane} (hu : u ∈ S.R) : rad (p.bt u) = p.r₀⁻¹ * rad (bm (S.cc.φ u)) := by
  rw [p.bt_eq hu, rad_smul (inv_nonneg.2 p.hr₀.le)]
variable (L : LeafData D) (hcc : L.cc = S.cc)
include hcc
lemma ψ_eq (w : ℂ) : L.cc.ψ w = eC.symm (S.cc.φ (eC w)) := by
  rw [hcc]; rfl
theorem untwisted_avoid (hKr : ∀ u ∈ p.Kz (p.L + 3), ‖eC.symm u‖ < L.r₁)
    {u : Plane} (hu : u ∈ S.R) (hrad : rad (p.bt u) = p.L + 3) {t : ℝ} (ht : 0 ≤ t) :
    eC (L.V.Fl t (eC.symm u)) ∉ p.M := by
  intro hM
  set w := eC.symm u
  set v := eC (L.V.Fl t w)
  have hvR := p.M_R hM
  have hvK := p.M_Kz hM
  have huK : u ∈ p.Kz (p.L + 3) := p.mem_Kz_of hu hrad.le
  have hw : ‖w‖ < L.r₁ := hKr u huK
  have hwt : ‖L.V.Fl t w‖ < L.r₁ := by
    have := hKr v hvK; rwa [ContinuousLinearEquiv.symm_apply_apply] at this
  obtain ⟨l, hl, he⟩ := L.ray_inner ht (L.stays_inner ht hw hwt)
  rw [L.V.Fl_zero, ψ_eq L hcc, ψ_eq L hcc] at he
  have hφ : S.cc.φ v = l • S.cc.φ u := by
    have h1 := congrArg eC he
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    rw [h1, show eC w = u from ContinuousLinearEquiv.apply_symm_apply eC u, ← Complex.real_smul,
      map_smul, ContinuousLinearEquiv.apply_symm_apply]
  have hlt : planeNormSq (l • S.cc.φ u) < 1 := by
    rw [← hφ]; exact S.cc.lt1 v (S.R_W hvR)
  have hmono := rad_bm_mono hl hlt
  rw [← hφ] at hmono
  have hA := p.Fp_mem_A hM
  rw [p.mem_A_iff (S.Fp_lt hvR)] at hA
  have h2 : rad (p.bt v) ≤ p.L + 2 := hA.2
  rw [p.rad_bt_eq hvR] at h2
  rw [p.rad_bt_eq hu] at hrad
  have hr := inv_pos.2 p.hr₀
  nlinarith
theorem untwisted_orbit (hKr : ∀ u ∈ p.Kz (p.L + 3), ‖eC.symm u‖ < L.r₁)
    (hKs : ∀ u ∈ p.Kz (p.L + 3), ‖eC.symm (S.cc.φ u)‖ < L.s₀)
    {u : Plane} (hu : u ∈ S.R) {α : ℝ} (hb : p.bt u = (p.L + 3) • dir α) :
    ∃ τ : ℝ, L.V.Fl τ (L.st α) = eC.symm u := by
  have hrad : rad (p.bt u) = p.L + 3 := by
    rw [hb, rad_smul (by linarith [p.hL]), rad_dir, mul_one]
  have huK : u ∈ p.Kz (p.L + 3) := p.mem_Kz_of hu hrad.le
  set ac : ℂ := eC.symm (S.cc.φ u)
  have hlt := S.cc.lt1 u (S.R_W hu)
  have hq : 0 < Real.sqrt (1 - planeNormSq (S.cc.φ u)) := Real.sqrt_pos.2 (by linarith)
  set k := p.r₀ * (p.L + 3) * Real.sqrt (1 - planeNormSq (S.cc.φ u)) with hkdef
  have hk : 0 < k := by have := p.hr₀; have := p.hL; positivity
  have hbm : bm (S.cc.φ u) = (p.r₀ * (p.L + 3)) • dir α := by
    have h1 := p.bt_eq hu
    rw [hb] at h1
    have h3 := congrArg (fun x => p.r₀ • x) h1
    simp only [smul_smul, mul_inv_cancel₀ p.hr₀.ne', one_smul] at h3
    exact h3.symm
  have hφu : S.cc.φ u = k • dir α := by
    have h2 : S.cc.φ u = Real.sqrt (1 - planeNormSq (S.cc.φ u)) • bm (S.cc.φ u) := by
      rw [bm, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
    rw [h2, hbm, smul_smul, hkdef]
    congr 1; ring
  have hac : ac = (k : ℂ) * Complex.exp (α * Complex.I) := by
    simp only [ac, hφu, dir, map_smul, ContinuousLinearEquiv.symm_apply_apply, Complex.real_smul]
  have hacn : ‖ac‖ = k := by
    rw [hac, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hk, mul_one]
  have hks : k < L.s₀ := by rw [← hacn]; exact hKs u huK
  set x : ℝ → ℂ := fun τ => L.V.Fl (-τ) (L.st α)
  have hst_r : ‖L.st α‖ ≤ L.r₁ := by linarith [L.norm_st α, L.hrl₁, L.hr₁]
  have hout : ∀ y : ℂ, ‖y‖ = L.r₁ → 0 < ip (L.V.X y) y := fun y hy =>
    L.Si.out y (by rw [L.Si_R]; exact hy)
  have hback : ∀ t ≤ 0, ‖L.V.Fl t (L.st α)‖ ≤ L.r₁ := fun t ht => by
    rcases eq_or_lt_of_le ht with e | hlt'
    · rw [e, L.V.Fl_zero]; exact hst_r
    · exact (L.V.stay_in_back (ρ := L.r₁) L.hr₁ hout (s := 0) (by rw [L.V.Fl_zero]; exact hst_r)
        hlt').le
  have hdir : ∀ τ ≥ 0, ∃ l : ℝ, 1 ≤ l ∧ (L.s₀ : ℂ) * Complex.exp (α * Complex.I) =
      (l : ℂ) * L.cc.ψ (x τ) := fun τ hτ => by
    obtain ⟨l, hl, he⟩ := L.ray_inner (show -τ ≤ 0 by linarith)
      (fun s hs => hback s hs.2)
    rw [L.V.Fl_zero, L.ψ_st] at he
    exact ⟨l, hl, he⟩
  have hWx : ∀ τ ≥ 0, eC (x τ) ∈ L.cc.W := fun τ hτ =>
    (L.hr₁W _ (hback _ (by linarith))).1
  have hcont : ContinuousOn (fun τ => ‖L.cc.ψ (x τ)‖) (Ici 0) := fun τ hτ => by
    have h1 : ContinuousAt x τ := ((L.V.Fl_continuous_t _).comp continuous_neg).continuousAt
    have h2 : ContinuousAt L.cc.ψ (x τ) := (L.cc.ψ_contDiffAt (hWx τ hτ)).continuousAt
    exact (continuous_norm.continuousAt.comp
      (ContinuousAt.comp (g := L.cc.ψ) (f := x) (x := τ) h2 h1)).continuousWithinAt
  have hψc : ContinuousAt L.cc.ψ 0 :=
    (L.cc.ψ_contDiffAt (by simp; exact L.cc.zero_mem)).continuousAt
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 hψc k hk
  have hsrc : ∀ y : ℂ, ‖y‖ ≤ L.r₁ → L.sdf.S.c * ‖y‖ ^ 2 ≤ ip (L.V.X y) y :=
    fun y hy => L.sdf.S.src y (hy.trans L.hr₁S)
  obtain ⟨T, hT0, hT⟩ := LField.tendsto_back L.sdf.S.hc hsrc hback hδ
  have hfT : ‖L.cc.ψ (x T)‖ ≤ k := by
    have := hδb (x := x T) (by rw [dist_zero_right]; exact hT T le_rfl)
    rw [L.cc.ψ_zero, dist_zero_right] at this
    exact this.le
  have hf0 : k ≤ ‖L.cc.ψ (x 0)‖ := by
    simp only [x, neg_zero, L.V.Fl_zero, L.ψ_st, L.norm_s₀e]; exact hks.le
  obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Icc' hT0 (hcont.mono Icc_subset_Ici_self) ⟨hfT, hf0⟩
  simp only at hτe
  obtain ⟨l, hl, hle⟩ := hdir τ hτ.1
  have hl0 : (0 : ℝ) < l := by linarith
  have hψx : L.cc.ψ (x τ) = ac := by
    have h1 : L.cc.ψ (x τ) = ((l⁻¹ * L.s₀ : ℝ) : ℂ) * Complex.exp (α * Complex.I) := by
      have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
      rw [show L.cc.ψ (x τ) = (l : ℂ)⁻¹ * ((l : ℂ) * L.cc.ψ (x τ)) by field_simp, ← hle]
      push_cast; ring
    have h2 : l⁻¹ * L.s₀ = k := by
      have := congrArg norm h1
      rw [hτe, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by have := L.hs₀; positivity), mul_one] at this
      exact this.symm
    rw [h1, h2, hac]
  rw [ψ_eq L hcc] at hψx
  have hφeq : S.cc.φ (eC (x τ)) = S.cc.φ u := eC.symm.injective hψx
  have hWx' : eC (x τ) ∈ S.cc.W := by have := hWx τ hτ.1; rwa [hcc] at this
  have hxu : eC (x τ) = u := S.cc.inj hWx' (S.R_W hu) hφeq
  refine ⟨-τ, ?_⟩
  rw [← hxu, ContinuousLinearEquiv.symm_apply_apply]
end TwistSetup.Params
end
end Twist
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Exit
noncomputable section
open Rounding Rounding.CollarData DiskDyn
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params}
namespace ExitSetup
variable (X : ExitSetup q)
def replace (D₂ : PositiveEllipticRationalDisk K) (hD₂ : ∀ u ∈ X.O.Rg, D₂.disk u = (RS.rounded q).disk u)
    (L : LeafData D₂) (hρ₁ : L.sdf.ρ₁ = X.L.sdf.ρ₁) (hρ₂ : L.sdf.ρ₂ = X.L.sdf.ρ₂)
    (hout : ∀ y : ℂ, L.sdf.ρ₁ ≤ ‖y‖ → ‖y‖ ≤ L.sdf.ρ₂ → X.c₁ ≤ ip (Yc D₂.disk y) y) :
    ExitSetup q where
  B := X.B
  O := X.O
  D₂ := D₂
  hD₂ := hD₂
  L := L
  hρ₁ := by rw [hρ₁]; exact X.hρ₁
  hsep := by rw [hρ₁, hρ₂]; exact X.hsep
  hρ₂ := by rw [hρ₂]; exact X.hρ₂
  c₁ := X.c₁
  hc₁ := X.hc₁
  hout := hout
lemma replace_e (D₂ : PositiveEllipticRationalDisk K)
    (hD₂ : ∀ u ∈ X.O.Rg, D₂.disk u = (RS.rounded q).disk u) (L : LeafData D₂)
    (hρ₁ : L.sdf.ρ₁ = X.L.sdf.ρ₁) (hρ₂ : L.sdf.ρ₂ = X.L.sdf.ρ₂)
    (hout : ∀ y : ℂ, L.sdf.ρ₁ ≤ ‖y‖ → ‖y‖ ≤ L.sdf.ρ₂ → X.c₁ ≤ ip (Yc D₂.disk y) y) (θ : ℝ) :
    (X.replace D₂ hD₂ L hρ₁ hρ₂ hout).e θ = X.B.OC.pt (X.Ωc (L.E θ)) := rfl
theorem e_twist (T : Twist.TwistSetup X.D₂) (tp : T.Params) (hcc : X.L.cc = T.cc)
    (hKr : ∀ u ∈ tp.Kz (tp.L + 3), ‖eC.symm u‖ < X.L.r₁)
    (hKs : ∀ u ∈ tp.Kz (tp.L + 3), ‖eC.symm (T.cc.φ u)‖ < X.L.s₀)
    (hD₂ : ∀ u ∈ X.O.Rg, tp.twisted.disk u = (RS.rounded q).disk u)
    (L : LeafData tp.twisted) (hcc' : L.cc = tp.ccT)
    (hρ₁ : L.sdf.ρ₁ = X.L.sdf.ρ₁) (hρ₂ : L.sdf.ρ₂ = X.L.sdf.ρ₂)
    (hout : ∀ y : ℂ, L.sdf.ρ₁ ≤ ‖y‖ → ‖y‖ ≤ L.sdf.ρ₂ → X.c₁ ≤ ip (Yc tp.twisted.disk y) y)
    (ϑ : ℝ) :
    (X.replace tp.twisted hD₂ L hρ₁ hρ₂ hout).e ϑ = X.e (tp.C.T ϑ) := by
  rw [replace_e]
  have hr₁ρ : X.L.r₁ < X.L.sdf.ρ₁ := lt_of_le_of_lt X.L.hr₁S X.L.r₀_lt_ρ₁
  have hK : ∀ u ∈ tp.Kz (tp.L + 3), ‖eC.symm u‖ < L.sdf.ρ₁ := fun u hu => by
    rw [hρ₁]; exact (hKr u hu).trans hr₁ρ
  obtain ⟨t, hR, hbt⟩ := tp.twisted_orbit L hcc' hK ϑ
  set ustar := eC (L.V.Fl t (L.st ϑ))
  obtain ⟨τ, hτ⟩ := Twist.TwistSetup.Params.untwisted_orbit tp X.L hcc hKr hKs hR hbt
  have hrad : Twist.rad (tp.bt ustar) = tp.L + 3 := by
    rw [hbt, Twist.rad_smul (by linarith [tp.hL]), Twist.rad_dir, mul_one]
  set w := eC.symm ustar
  have hw : w = L.V.Fl t (L.st ϑ) := ContinuousLinearEquiv.symm_apply_apply _ _
  have hwK : ustar ∈ tp.Kz (tp.L + 3) := tp.mem_Kz_of hR hrad.le
  have hwr : ‖w‖ < X.L.r₁ := hKr _ hwK
  have hX0 : X.L.V.X 0 = 0 := by
    show X.L.sdf.Y 0 = 0
    have h0 : (0 : Plane) ∈ openUnitDisk := by simp [openUnitDisk, planeNormSq]
    rw [X.L.sdf.agree 0 (by simp; linarith [X.L.sdf.hρ₁, X.L.sdf.hρ₁₂])]
    simp [Yc, (X.D₂.characteristic_zero 0 h0).2 rfl]
  have hw0 : w ≠ 0 := by
    rw [← hτ]; exact LField.Fl_ne_zero hX0 (X.L.st_ne _) τ
  have hexit : L.SB.exitPt w = X.L.SB.exitPt w := by
    refine LField.exitPt_agree X.L.SB L.SB (by rw [X.L.SB_R, L.SB_R, hρ₁]) hw0
      (by rw [X.L.SB_R]; linarith) fun s hs => ?_
    have hcr : ∃ t', ‖X.L.V.Fl t' w‖ = X.L.SB.R := by
      obtain ⟨t', -, ht'⟩ := X.L.SB.cross_exists hw0 (by rw [X.L.SB_R]; linarith)
      exact ⟨t', ht'⟩
    have hle := X.L.SB.le_before (by rw [X.L.SB_R]; linarith) hcr
      (X.L.SB.exitTime_nonneg hw0 (by rw [X.L.SB_R]; linarith)) hs
    rw [X.L.SB_R] at hle
    set y := X.L.V.Fl s w
    have hM : eC y ∉ tp.M := tp.untwisted_avoid X.L hcc hKr hR hrad hs.1
    have hev : tp.twisted.disk =ᶠ[𝓝 (eC y)] X.D₂.disk := by
      filter_upwards [(tp.M_compact.isClosed.isOpen_compl).mem_nhds hM] with v hv
      exact tp.eq_off v hv
    show L.sdf.Y y = X.L.sdf.Y y
    rw [L.sdf.agree y (by rw [hρ₂]; linarith [X.L.sdf.hρ₁₂]),
      X.L.sdf.agree y (by linarith [X.L.sdf.hρ₁₂])]
    simp only [Yc, Rounding.diskChar_congr' hev]
  have h1 : L.E ϑ = L.SB.exitPt w := by
    rw [hw, LeafData.E, L.SB.exitPt_flow (L.outer_cross (L.st_ne ϑ) (L.st_norm_le ϑ)) t]
  have h2 : X.L.E (tp.C.T ϑ) = X.L.SB.exitPt w := by
    rw [← hτ, LeafData.E,
      X.L.SB.exitPt_flow (X.L.outer_cross (X.L.st_ne _) (X.L.st_norm_le _)) τ]
  rw [h1, hexit, ← h2]
  rfl
end ExitSetup
end
end Exit
end
section
open BirkhoffGlobalSection Set Filter Topology Planar SphereFlow
open scoped ContDiff NNReal
namespace DiskDyn
noncomputable section
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K}
theorem SmoothDiskFlow.exists_exact' (hnp : NoPeriodic D.disk) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hcol₀ : ∀ y : ℂ, ρ₀ ≤ ‖y‖ → ‖y‖ ≤ 1 → 0 < ip (Yc D.disk y) y) {ρ₁ ρ₂ : ℝ} (hρ₀₁ : ρ₀ ≤ ρ₁)
    (h12 : ρ₁ < ρ₂) (h2 : ρ₂ < 1) : ∃ sdf : SmoothDiskFlow D, sdf.ρ₁ = ρ₁ ∧ sdf.ρ₂ = ρ₂ := by
  have hρ₁ : 0 < ρ₁ := lt_of_lt_of_le hρ₀ hρ₀₁
  have hρ₁1 : ρ₁ < 1 := by linarith
  have hcol : ∀ y : ℂ, ρ₁ ≤ ‖y‖ → ‖y‖ ≤ 1 → 0 < ip (Yc D.disk y) y := fun y hy1 hy2 =>
    hcol₀ y (hρ₀₁.trans hy1) hy2
  set ρ₃ := (ρ₂ + 1) / 2 with hρ₃def
  have hρ₂1 : ρ₂ < 1 := h2
  have h23 : ρ₂ < ρ₃ := by simp only [ρ₃]; linarith
  have h31 : ρ₃ < 1 := by simp only [ρ₃]; linarith
  set χ : ContDiffBump (0 : ℂ) := ⟨ρ₂, ρ₃, by linarith, h23⟩
  set Y : ℂ → ℂ := fun w => χ w • Yc D.disk w
  have hY : ContDiff ℝ ∞ Y := by
    refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : ‖w‖ < 1
    · exact (χ.contDiff.contDiffAt).smul (Yc_contDiffAt_open D hw)
    · push Not at hw
      have hnb : {y : ℂ | ρ₃ < ‖y‖} ∈ 𝓝 w :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (by show ρ₃ < ‖w‖; linarith)
      refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hnb] with y hy
      have : χ y = 0 := by
        rw [← Function.notMem_support, χ.support_eq, Metric.mem_ball, dist_zero_right]
        exact not_lt.2 (le_of_lt hy)
      simp only [Y, this, zero_smul]
  have hs : HasCompactSupport Y := χ.hasCompactSupport.smul_right
  have agree : ∀ w : ℂ, ‖w‖ ≤ ρ₂ → Y w = Yc D.disk w := fun w hw => by
    show χ w • Yc D.disk w = _
    rw [χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hw), one_smul]
  set V := LField.ofSmooth Y hY hs
  obtain ⟨r₀', c, hr₀', -, hc, hsrc⟩ := Yc_src D
  set r₀ := min r₀' (ρ₁ / 2)
  have hr₀ : 0 < r₀ := lt_min hr₀' (by linarith)
  have hr₀ρ : r₀ < ρ₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have out : ∀ y : ℂ, ‖y‖ = ρ₁ → 0 < ip (V.X y) y := fun y hy => by
    show 0 < ip (Y y) y
    rw [agree y (by linarith)]; exact hcol y hy.ge (by linarith)
  refine ⟨⟨ρ₁, ρ₂, hρ₁, h12, by linarith, Y, hY, hs, agree,
    ⟨ρ₁, r₀, c, hr₀, hr₀ρ, hc, fun y hy => ?_, out, fun y hy0 hy1 => ?_,
      noper_of D hρ₁ hρ₁1 hnp (fun w hw => agree w (by linarith)) out⟩, rfl⟩,
    rfl, rfl⟩
  · show c * ‖y‖ ^ 2 ≤ ip (Y y) y
    rw [agree y (by linarith [min_le_right r₀' (ρ₁ / 2)])]
    exact hsrc y (hy.trans (min_le_left _ _))
  · show Y y ≠ 0
    rw [agree y (by linarith)]
    exact Yc_ne D (fun h => by rw [h, norm_zero] at hy0; linarith) (by linarith)
end
end DiskDyn
end
section
open BirkhoffGlobalSection Set Filter Topology MeasureTheory SphereFlow Metric
open scoped ContDiff Real
namespace Twist
noncomputable section
open DiskDyn
variable {K : Set Phase}
namespace TwistSetup
theorem exists_cc (D : PositiveEllipticRationalDisk K) (cc : CenterChart D) :
    ∃ T : TwistSetup D, T.cc = cc := by
  have hE : ECentre D.disk (1 / 2) := SphereFlow.PositiveEllipticRationalDisk.ecentre D
  obtain ⟨gc⟩ := GChart.exists' hE
  have hV : IsOpen gc.V := gc.openImg
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := Metric.isOpen_iff.1 hV 0 (gc.V_zero hE)
  have hσ0 := gc.σ_zero hE
  have hσc : ContinuousAt gc.σ 0 := (gc.smooth 0 (gc.V_zero hE)).continuousAt
  have hWn : cc.W ∈ 𝓝 (gc.σ 0) := by rw [hσ0]; exact cc.Wopen.mem_nhds cc.zero_mem
  obtain ⟨ρ₂, hρ₂, hb₂⟩ := Metric.mem_nhds_iff.1 (hσc.preimage_mem_nhds hWn)
  set ρ := min (min (ρ₁ / 2) (ρ₂ / 2)) (1 / 2)
  have hρ : 0 < ρ := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hρ1 : ρ ≤ 1 / 2 := min_le_right _ _
  have hball : closedBall (0 : Plane) ρ ⊆ gc.V := fun a ha =>
    hb₁ (by rw [mem_ball]; rw [mem_closedBall] at ha
            linarith [min_le_left (min (ρ₁ / 2) (ρ₂ / 2)) (1 / 2), min_le_left (ρ₁ / 2) (ρ₂ / 2)])
  have hW : ∀ a ∈ closedBall (0 : Plane) ρ, gc.σ a ∈ cc.W := fun a ha =>
    hb₂ (by rw [mem_ball]; rw [mem_closedBall] at ha
            linarith [min_le_left (min (ρ₁ / 2) (ρ₂ / 2)) (1 / 2), min_le_right (ρ₁ / 2) (ρ₂ / 2)])
  have hRo : IsOpen (gc.U ∩ Fp D.disk ⁻¹' ball 0 ρ) := by
    have hc : ContinuousOn (Fp D.disk) gc.U := fun u hu =>
      (Fp_contDiffAt hE (gc.subr hu)).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage gc.isOpen isOpen_ball
  have hR0 : (0 : Plane) ∈ gc.U ∩ Fp D.disk ⁻¹' ball 0 ρ :=
    ⟨gc.zero, by rw [mem_preimage, Fp_zero hE]; exact mem_ball_self hρ⟩
  obtain ⟨m₁, hm₁, hm₁'⟩ := sep_center D (U := ∅) hRo hR0
  obtain ⟨m₂, hm₂, hm₂'⟩ := sep_antipode D
  exact ⟨⟨cc, gc, ρ, hρ, hρ1, hball, hW, m₁, m₂, hm₁, hm₂, hm₁', hm₂'⟩, rfl⟩
end TwistSetup
end
end Twist
namespace DiskDyn
variable {K : Set Phase}
end DiskDyn
namespace Exit
noncomputable section
open Rounding Rounding.CollarData DiskDyn Planar
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
lemma ρu_contDiffAt (p : S.Params) {u : Plane} (hu : planeNormSq u ∈ Ioo (1 - S.δ) 1) :
    ContDiffAt ℝ ∞ (ρu p) u := by
  obtain ⟨hx, -, -, -, hd, hW, -⟩ := S.polar ⟨hu.1.le, hu.2.le⟩
  have hP := P_contDiffAt_int hd hW
  have hQ := Q_contDiffAt_int hd hW
  have hN : ContDiffAt ℝ ∞ (N D) u := nP_contDiff.contDiffAt.comp u hQ
  have h1 := ρcf_contDiffAt p (n₀ := N D u) hx
  have h2 : ContDiffAt ℝ ∞ (fun v => ((P D v, N D v) : Plane × Plane)) u := hP.prodMk hN
  exact ContDiffAt.comp (g := fun q : Plane × Plane => S.ρc p.σr q.1 q.2)
    (f := fun v => ((P D v, N D v) : Plane × Plane)) u h1 h2
lemma exists_N_bound (S : RoundSetup C) : ∃ M : ℝ, 0 < M ∧ ∀ u : Plane,
    planeNormSq u ∈ Icc (1 - S.δ) 1 → ‖N D u‖ ≤ (1 - planeNormSq u) * M := by
  obtain ⟨Mw, hMw⟩ := unitCircle_isCompact.exists_bound_of_continuousOn (wdir_continuousOn C)
  set M := max Mw 0 / 2 + S.η + 1
  have hM : 0 < M := by have := S.hη; positivity
  refine ⟨M, hM, fun u hu' => ?_⟩
  obtain ⟨hx, -, -, hN, -⟩ := S.polar hu'
  set r := planeNormSq u
  have hF := S.tay1 _ hx r hu'
  have hw := hMw _ hx
  have h1r : 0 ≤ 1 - r := by linarith [hu'.2]
  rw [hN]
  have e : C.F (r • P D u) = (C.F (r • P D u) - (1 - r) • ((1 / 2 : ℝ) • wdir D (P D u))) +
      (1 - r) • ((1 / 2 : ℝ) • wdir D (P D u)) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1r]
  have : ‖wdir D (P D u)‖ ≤ max Mw 0 := hw.trans (le_max_left _ _)
  have hη := S.hη
  simp only [M]
  norm_num
  nlinarith [norm_nonneg (wdir D (P D u))]
lemma ρu_le (p : S.Params) {u : Plane} (hu : planeNormSq u ∈ Icc (1 - S.δ) 1) :
    ρu p u ≤ 2 * ‖N D u‖ := by
  obtain ⟨hx, -⟩ := S.polar hu
  have h1 := ρc_le_norm p (n := N D u) hx
  have h2 := norm_cz_le (N D u)
  have h3 := le_abs_self (S.ρc p.σr (P D u) (N D u))
  show S.ρc p.σr (P D u) (N D u) ≤ _
  linarith
end
end Exit
end
section
open BirkhoffGlobalSection Set Filter Topology Planar Metric SphereFlow
open scoped ContDiff NNReal Real
namespace Exit
noncomputable section
open Rounding Rounding.CollarData DiskDyn
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
theorem ExitSetup.exists' (q : S.Params) (cc : CenterChart (S.rounded q))
    (hnp : NoPeriodic (S.rounded q).disk) :
    ∃ X : ExitSetup q, X.D₂ = S.rounded q ∧
      ∀ y : ℂ, X.L.sdf.ρ₁ ≤ ‖y‖ → ‖y‖ ≤ 1 → 0 < ip (Yc X.D₂.disk y) y := by
  obtain ⟨B, -⟩ := BdData.exists' q one_pos
  obtain ⟨O⟩ := ΩData.exists' q B
  obtain ⟨ρ₀, hρ₀, hρ₀1, hcol⟩ := out_collar (S.rounded q)
  have hδΩ1 : O.δΩ < 1 := lt_of_le_of_lt O.hδΩS S.hδ1
  set ρ₁ := max ρ₀ (Real.sqrt (1 - O.δΩ / 2))
  have hs0 : 0 ≤ 1 - O.δΩ / 2 := by linarith
  have hsq : Real.sqrt (1 - O.δΩ / 2) ^ 2 = 1 - O.δΩ / 2 := Real.sq_sqrt hs0
  have hsl1 : Real.sqrt (1 - O.δΩ / 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith [O.hδΩ]
  have hρ₀₁ : ρ₀ ≤ ρ₁ := le_max_left _ _
  have hρ₁1 : ρ₁ < 1 := max_lt hρ₀1 hsl1
  have hρ₁0 : 0 < ρ₁ := lt_of_lt_of_le hρ₀ hρ₀₁
  have hρ₁sq : 1 - O.δΩ < ρ₁ ^ 2 := by
    have h1 : Real.sqrt (1 - O.δΩ / 2) ≤ ρ₁ := le_max_right _ _
    have h2 := Real.sqrt_nonneg (1 - O.δΩ / 2)
    nlinarith [O.hδΩ]
  set Ci : Set Plane := {u | planeNormSq u = ρ₁ ^ 2}
  have hCi_rg : ∀ u ∈ Ci, u ∈ O.Rg := fun u hu => ⟨by rw [hu]; exact hρ₁sq, by
    rw [hu]; nlinarith⟩
  have hCi_c : IsCompact Ci := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq planeNormSq_contDiff.continuous continuous_const) ?_
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun u hu => ?_⟩
    rw [mem_closedBall, dist_zero_right]
    have h1 := Rounding.sq_norm_le_planeNormSq u
    have h2 : planeNormSq u = ρ₁ ^ 2 := hu
    nlinarith [norm_nonneg u]
  have hCi_ne : Ci.Nonempty := ⟨eC (ρ₁ : ℂ), by
    show planeNormSq (eC (ρ₁ : ℂ)) = ρ₁ ^ 2
    rw [planeNormSq_eC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ₁0]⟩
  have hρc : ContinuousOn (ρu q) Ci := fun u hu =>
    (ρu_contDiffAt q ⟨lt_of_le_of_lt (by linarith [O.hδΩS]) (hCi_rg u hu).1,
      (hCi_rg u hu).2⟩).continuousAt.continuousWithinAt
  obtain ⟨u₀, hu₀, hmin⟩ := hCi_c.exists_isMinOn hCi_ne hρc
  set m₁ := ρu q u₀
  have hm₁ : 0 < m₁ := O.ρu_pos (hCi_rg u₀ hu₀)
  obtain ⟨M, hM, hNb⟩ := exists_N_bound S
  set ρ₂ := max ((ρ₁ + 1) / 2) (1 - m₁ / (8 * M))
  have h12 : ρ₁ < ρ₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hm8 : 0 < m₁ / (8 * M) := by positivity
  have hρ₂1 : ρ₂ < 1 := max_lt (by linarith) (by linarith)
  have hρ₂0 : 0 < ρ₂ := by linarith
  have hsep : ∀ u v : Plane, planeNormSq u = ρ₁ ^ 2 → planeNormSq v = ρ₂ ^ 2 →
      ρu q v ≤ ρu q u := by
    intro u v hu hv
    have hvc : planeNormSq v ∈ Icc (1 - S.δ) 1 := by
      rw [hv]; constructor <;> nlinarith [O.hδΩS]
    have h1 := ρu_le q hvc
    have h2 := hNb v hvc
    have h3 : m₁ ≤ ρu q u := isMinOn_iff.1 hmin u hu
    have h4 : 1 - ρ₂ ≤ m₁ / (8 * M) := by
      have := le_max_right ((ρ₁ + 1) / 2) (1 - m₁ / (8 * M)); linarith
    have h5 : (1 - ρ₂ ^ 2) * M ≤ m₁ / 4 := by
      have h6 : 1 - ρ₂ ^ 2 ≤ 2 * (m₁ / (8 * M)) := by nlinarith
      have h7 : 2 * (m₁ / (8 * M)) * M = m₁ / 4 := by field_simp; ring
      nlinarith
    rw [hv] at h2
    linarith
  obtain ⟨sdf, hs1, hs2⟩ := SmoothDiskFlow.exists_exact' hnp hρ₀ hcol hρ₀₁ h12 hρ₂1
  obtain ⟨L, -, hLs⟩ := LeafData.ofSdf cc sdf
  set An : Set ℂ := {y | ρ₁ ≤ ‖y‖ ∧ ‖y‖ ≤ ρ₂}
  have hAn_c : IsCompact An := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) ?_
    exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := ρ₂)).subset fun y hy => by
      rw [mem_closedBall, dist_zero_right]; exact hy.2
  have hAn_ne : An.Nonempty := ⟨(ρ₁ : ℂ), by
    simp only [An, mem_setOf_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ₁0]
    exact ⟨le_rfl, h12.le⟩⟩
  have hgc : ContinuousOn (fun y => ip (Yc (S.rounded q).disk y) y) An :=
    (ipYc_continuousOn (S.rounded q)).mono fun y hy => by
      rw [mem_closedBall, dist_zero_right]; linarith [hy.2]
  obtain ⟨y₀, hy₀, hymin⟩ := hAn_c.exists_isMinOn hAn_ne hgc
  set c₁ := ip (Yc (S.rounded q).disk y₀) y₀
  have hc₁ : 0 < c₁ := hcol y₀ (hρ₀₁.trans hy₀.1) (by linarith [hy₀.2])
  refine ⟨⟨B, O, S.rounded q, fun _ _ => rfl, L, ?_, ?_, ?_, c₁, hc₁, ?_⟩, rfl, ?_⟩
  · rw [hLs, hs1]; exact hρ₁sq
  · rw [hLs, hs1, hs2]; exact hsep
  · rw [hLs, hs2]; nlinarith
  · intro y hy1 hy2
    rw [hLs, hs1] at hy1; rw [hLs, hs2] at hy2
    exact isMinOn_iff.1 hymin y ⟨hy1, hy2⟩
  · intro y hy1 hy2
    change L.sdf.ρ₁ ≤ ‖y‖ at hy1
    rw [hLs, hs1] at hy1
    exact hcol y (hρ₀₁.trans hy1) hy2
end
end Exit
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Twist.TwistSetup.Params
open DiskDyn Rounding
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {S : TwistSetup D} (p : Params S)
lemma Kz_rep {c : ℝ} (hc : c ≤ p.L + 3) (hc0 : 0 ≤ c) {u : Plane} (hu : u ∈ p.Kz c) :
    S.gc.σ (S.cc.φ u) = u ∧ planeNormSq (S.cc.φ u) ≤ (p.r₀ * c) ^ 2 := by
  have hR := p.Kz_R hc hu
  obtain ⟨a, ha, rfl⟩ := hu
  have hφ : S.cc.φ (S.gc.σ a) = a := by
    rw [← S.Fp_eq_φ (S.R_W hR), S.gc.F_σ (p.Az_V hc ha)]
  rw [hφ]
  refine ⟨rfl, ?_⟩
  obtain ⟨β, hβ, rfl⟩ := ha
  have h2 : planeNormSq (bmi (p.r₀ • β)) ≤ planeNormSq (p.r₀ • β) := by
    rw [planeNormSq_bmi]
    have h0 := Rounding.planeNormSq_nonneg (p.r₀ • β)
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h3 : planeNormSq (p.r₀ • β) = (p.r₀ * rad β) ^ 2 := by
    rw [Rounding.planeNormSq_smul, planeNormSq_eq_rad_sq]; ring
  have h4 : p.r₀ * rad β ≤ p.r₀ * c := mul_le_mul_of_nonneg_left hβ p.hr₀.le
  have h5 : 0 ≤ p.r₀ * rad β := mul_nonneg p.hr₀.le (Real.sqrt_nonneg _)
  nlinarith
end Twist.TwistSetup.Params
namespace Exit
noncomputable section
open Rounding Rounding.CollarData DiskDyn
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
lemma norm_eC_symm_sq (u : Plane) : ‖eC.symm u‖ ^ 2 = planeNormSq u := by
  rw [← planeNormSq_eC, ContinuousLinearEquiv.apply_symm_apply]
theorem E2 (hnp : ∀ D' : PositiveEllipticRationalDisk K, NoPeriodic D'.disk) (q : S.Params)
    (cc : CenterChart (S.rounded q)) :
    ∃ (X : ExitSetup q) (s : ℝ), (s = 1 ∨ s = -1) ∧
      (∀ ϑ : ℝ, X.e ϑ = Complex.exp (s * ϑ * Complex.I)) ∧
      ∀ y : ℂ, X.L.sdf.ρ₁ ≤ ‖y‖ → ‖y‖ ≤ 1 → 0 < ip (Yc X.D₂.disk y) y := by
  obtain ⟨X, -, hcol⟩ := ExitSetup.exists' q cc (hnp _)
  obtain ⟨T, s, hs, hTe⟩ := X.exists_untwist
  obtain ⟨TS, hTS⟩ := Twist.TwistSetup.exists_cc X.D₂ X.L.cc
  have hδΩ1 : X.O.δΩ < 1 := lt_of_le_of_lt X.O.hδΩS S.hδ1
  set rs := min X.L.r₁ (Real.sqrt (1 - X.O.δΩ))
  have hrs : 0 < rs := lt_min X.L.hr₁ (Real.sqrt_pos.2 (by linarith))
  have hσc : ContinuousAt TS.gc.σ 0 := (TS.gc.smooth 0 (TS.gc.V_zero TS.hE)).continuousAt
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 hσc (rs / 2) (by positivity)
  set ε := min (X.L.s₀ / 2) (δ / 2)
  have hε : 0 < ε := lt_min (by have := X.L.hs₀; positivity) (by positivity)
  obtain ⟨tp, htpC, htps⟩ := Twist.TwistSetup.Params.exists_small TS T hε
  have hL3 : 0 ≤ tp.L + 3 := by linarith [tp.hL]
  have hKφ : ∀ u ∈ tp.Kz (tp.L + 3), ‖eC.symm (TS.cc.φ u)‖ ≤ ε := fun u hu => by
    have h1 := (tp.Kz_rep le_rfl hL3 hu).2
    have h2 := norm_eC_symm_sq (TS.cc.φ u)
    have h3 : tp.r₀ * (tp.L + 3) ≤ ε := by linarith
    have h4 : 0 ≤ tp.r₀ * (tp.L + 3) := mul_nonneg tp.hr₀.le hL3
    nlinarith [norm_nonneg (eC.symm (TS.cc.φ u))]
  have hKs : ∀ u ∈ tp.Kz (tp.L + 3), ‖eC.symm (TS.cc.φ u)‖ < X.L.s₀ := fun u hu =>
    lt_of_le_of_lt (hKφ u hu) (lt_of_le_of_lt (min_le_left _ _) (by linarith [X.L.hs₀]))
  have hKrs : ∀ u ∈ tp.Kz (tp.L + 3), ‖eC.symm u‖ < rs := fun u hu => by
    obtain ⟨hσu, -⟩ := tp.Kz_rep le_rfl hL3 hu
    have ha : ‖TS.cc.φ u‖ < δ := by
      have h1 := Rounding.sq_norm_le_planeNormSq (TS.cc.φ u)
      have h2 := norm_eC_symm_sq (TS.cc.φ u)
      have h3 := hKφ u hu
      have h4 : ε ≤ δ / 2 := min_le_right _ _
      nlinarith [norm_nonneg (TS.cc.φ u), norm_nonneg (eC.symm (TS.cc.φ u))]
    have hb := hδb (x := TS.cc.φ u) (by rw [dist_zero_right]; exact ha)
    rw [TS.gc.σ_zero TS.hE, dist_zero_right, hσu] at hb
    have := Rounding.norm_cz_le u
    have e : cz u = eC.symm u := rfl
    rw [e] at this
    linarith
  have hKr : ∀ u ∈ tp.Kz (tp.L + 3), ‖eC.symm u‖ < X.L.r₁ := fun u hu =>
    lt_of_lt_of_le (hKrs u hu) (min_le_left _ _)
  have hr₁ρ : X.L.r₁ < X.L.sdf.ρ₁ := lt_of_le_of_lt X.L.hr₁S X.L.r₀_lt_ρ₁
  have hM_K : ∀ u ∈ tp.M, ‖eC.symm u‖ < rs := fun u hu => hKrs u (tp.M_Kz hu)
  have hRgM : ∀ u ∈ X.O.Rg, u ∉ tp.M := fun u hu hM => by
    have h1 := hM_K u hM
    have h2 := norm_eC_symm_sq u
    have h3 : rs ≤ Real.sqrt (1 - X.O.δΩ) := min_le_right _ _
    have h4 : Real.sqrt (1 - X.O.δΩ) ^ 2 = 1 - X.O.δΩ := Real.sq_sqrt (by linarith)
    have h5 := hu.1
    nlinarith [norm_nonneg (eC.symm u), Real.sqrt_nonneg (1 - X.O.δΩ)]
  have hfarM : ∀ y : ℂ, X.L.sdf.ρ₁ ≤ ‖y‖ → eC y ∉ tp.M := fun y hy hM => by
    have h1 := hM_K _ hM
    rw [ContinuousLinearEquiv.symm_apply_apply] at h1
    have h2 : rs ≤ X.L.r₁ := min_le_left _ _
    linarith
  have hYc : ∀ y : ℂ, X.L.sdf.ρ₁ ≤ ‖y‖ → Yc tp.twisted.disk y = Yc X.D₂.disk y := fun y hy => by
    have hev : tp.twisted.disk =ᶠ[𝓝 (eC y)] X.D₂.disk := by
      filter_upwards [(tp.M_compact.isClosed.isOpen_compl).mem_nhds (hfarM y hy)] with v hv
      exact tp.eq_off v hv
    simp only [Yc, Rounding.diskChar_congr' hev]
  have hD₂ : ∀ u ∈ X.O.Rg, tp.twisted.disk u = (S.rounded q).disk u := fun u hu => by
    rw [Twist.TwistSetup.Params.twisted_disk, tp.eq_off u (hRgM u hu)]; exact X.hD₂ u hu
  have hcol' : ∀ y : ℂ, X.L.sdf.ρ₁ ≤ ‖y‖ → ‖y‖ ≤ 1 → 0 < ip (Yc tp.twisted.disk y) y :=
    fun y hy1 hy2 => by rw [hYc y hy1]; exact hcol y hy1 hy2
  obtain ⟨sdf, hs1, hs2⟩ := SmoothDiskFlow.exists_exact' (hnp tp.twisted) X.L.sdf.hρ₁ hcol' le_rfl
    X.L.sdf.hρ₁₂ X.L.sdf.hρ₂
  obtain ⟨L', hL'cc, hL's⟩ := LeafData.ofSdf tp.ccT sdf
  have hρ₁ : L'.sdf.ρ₁ = X.L.sdf.ρ₁ := by rw [hL's, hs1]
  have hρ₂ : L'.sdf.ρ₂ = X.L.sdf.ρ₂ := by rw [hL's, hs2]
  have hout : ∀ y : ℂ, L'.sdf.ρ₁ ≤ ‖y‖ → ‖y‖ ≤ L'.sdf.ρ₂ →
      X.c₁ ≤ ip (Yc tp.twisted.disk y) y := fun y hy1 hy2 => by
    rw [hρ₁] at hy1; rw [hρ₂] at hy2
    rw [hYc y hy1]; exact X.hout y hy1 hy2
  refine ⟨X.replace tp.twisted hD₂ L' hρ₁ hρ₂ hout, s, hs, fun ϑ => ?_, fun y hy1 hy2 => ?_⟩
  · rw [X.e_twist TS tp hTS.symm hKr hKs hD₂ L' hL'cc hρ₁ hρ₂ hout ϑ, htpC, hTe]
  · change L'.sdf.ρ₁ ≤ ‖y‖ at hy1
    rw [hρ₁] at hy1
    exact hcol' y hy1 hy2
end
end Exit
end
end BirkhoffGlobalSection
open BirkhoffGlobalSection BirkhoffGlobalSection.DiskDyn BirkhoffGlobalSection.Rounding BirkhoffGlobalSection.Exit BirkhoffGlobalSection.Planar in
theorem solution {K : Set Phase} {D : PositiveEllipticRationalDisk K}
    {C : Collar D} {S : RoundSetup C}
    (hnp : ∀ D' : PositiveEllipticRationalDisk K, NoPeriodic D'.disk) (q : S.Params)
    (cc : CenterChart (S.rounded q)) :
    ∃ (X : ExitSetup q) (s : ℝ), (s = 1 ∨ s = -1) ∧
      (∀ ϑ : ℝ, X.e ϑ = Complex.exp (s * ϑ * Complex.I)) ∧
      ∀ y : ℂ, X.L.sdf.ρ₁ ≤ ‖y‖ → ‖y‖ ≤ 1 → 0 < ip (Yc X.D₂.disk y) y :=
  Exit.E2 hnp q cc
