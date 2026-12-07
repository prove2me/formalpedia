-- Prove2me | solution 1 for BirkhoffGlobalSection.conjugateSphere_of_conjData
-- status  : ACCEPTED   (prove)
-- author  : @arleee
-- created : 2026-12-07T09:42:39.631249+00:00
-- url     : https://prove2.me/submissions/f7a16800-1d93-47da-b550-92de3a6135c1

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
theorem SourceDisk.enter_back (S : SourceDisk V) {w : ℂ} (hw : ‖w‖ ≤ S.R) :
    ∃ t ≤ 0, ‖V.Fl t w‖ < S.r₀ := by
  by_contra hno
  push Not at hno
  have hK : ∀ t ≥ 0, V.neg.Fl t w ∈ {y : ℂ | S.r₀ ≤ ‖y‖ ∧ ‖y‖ ≤ S.R} := by
    intro t ht
    rw [V.neg_Fl]
    refine ⟨hno _ (by linarith), ?_⟩
    rcases eq_or_lt_of_le ht with e | hpos
    · rw [← e, neg_zero, V.Fl_zero]; exact hw
    · exact (V.stay_in_back S.hR S.out (s := 0) (by rw [V.Fl_zero]; exact hw)
        (by linarith : -t < 0)).le
  obtain ⟨y, hy, P, hP, hper⟩ := pb (isCompact_annulus _ _)
    (fun y hy => by simp only [LField.neg, ne_eq, neg_eq_zero]; exact S.nz y hy.1 hy.2) hK
  rw [V.neg_Fl] at hper
  have : V.Fl P y = y := by
    have := congrArg (V.Fl P) hper
    rwa [← V.Fl_add, neg_add_cancel, V.Fl_zero, eq_comm] at this
  exact S.no_per_annulus hy.1 hy.2 hP this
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
lemma basis_expand (v : Phase) :
    v = v 0 • (Pi.single 0 1 : Phase) + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 +
      v 3 • Pi.single 3 1 := by
  ext i; fin_cases i <;> simp
lemma det4_map (M : Phase →L[ℝ] Phase) (a b c d : Phase) :
    det4 (M a) (M b) (M c) (M d) = detL M * det4 a b c d := by
  have ha := congrArg M (basis_expand a)
  have hb := congrArg M (basis_expand b)
  have hc := congrArg M (basis_expand c)
  have hd := congrArg M (basis_expand d)
  simp only [map_add, map_smul] at ha hb hc hd
  rw [ha, hb, hc, hd]
  simp only [detL, det4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
open SmoothFlow
def σs (q : Phase) : Phase := -q
lemma eP_contDiff : ContDiff ℝ ∞ eP := by
  unfold eP; refine contDiff_pi.2 fun i => ?_; fin_cases i <;> simp <;> fun_prop
lemma eP_σs (q : Phase) : eP (σs q) = -eP q := by
  ext i; fin_cases i <;> simp [eP, σs]
lemma ν_eP_mem {q : Phase} (hq : nrm (eP q) ≠ 0) : ν (eP q) ∈ S0 := by
  refine ⟨(mem_sphere_iff _).1 (ν_mem hq), ?_⟩
  simp [ν, eP]
lemma S0_sphere {x : Phase} (hx : x ∈ S0) : x ∈ unitThreeSphere := (mem_sphere_iff x).2 hx.1
lemma S0_neg {x : Phase} (hx : x ∈ S0) : -x ∈ S0 := ⟨by rw [nrm_neg]; exact hx.1, by simp [hx.2]⟩
lemma eP_of_S0 {x : Phase} (hx : x ∈ S0) : eP x = x := by
  ext i; fin_cases i <;> simp [eP, hx.2]
variable {f N : Phase → Phase}
lemma TS_arg_nrm (hS : SSurf f N) {q : Phase} (hq : nrm (eP q) ≠ 0) :
    nrm (f (ν (eP q)) + q 3 • N (ν (eP q))) ≠ 0 := by
  have hx := ν_eP_mem hq
  have h1 : nrm (f (ν (eP q))) = 1 := (mem_sphere_iff _).1 (hS.sphere _ hx)
  have hp := hS.perp _ hx
  rw [nrm_add_smul _ _ _ hp, h1]; nlinarith [nrm_nonneg (N (ν (eP q))), sq_nonneg (q 3)]
lemma TS_contDiffAt (hS : SSurf f N) {q : Phase} (hq : nrm (eP q) ≠ 0) :
    ContDiffAt ℝ ∞ (TS f N) q := by
  have hx := ν_eP_mem hq
  have he : ContDiffAt ℝ ∞ (fun q => nrm (eP q)) q := (nrm_contDiff.comp eP_contDiff).contDiffAt
  have hνe : ContDiffAt ℝ ∞ (fun q => ν (eP q)) q :=
    ContDiffAt.comp (g := ν) q (ν_contDiffAt hq) eP_contDiff.contDiffAt
  have hf : ContDiffAt ℝ ∞ (fun q => f (ν (eP q))) q :=
    ContDiffAt.comp (g := f) q (hS.smooth _ hx) hνe
  have hN : ContDiffAt ℝ ∞ (fun q => N (ν (eP q))) q :=
    ContDiffAt.comp (g := N) q (hS.nsmooth _ hx) hνe
  have h3 : ContDiffAt ℝ ∞ (fun q : Phase => q 3) q := (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt
  have harg : ContDiffAt ℝ ∞ (fun q => f (ν (eP q)) + q 3 • N (ν (eP q))) q := hf.add (h3.smul hN)
  exact (he.sqrt hq).smul (ContDiffAt.comp (g := ν) q (ν_contDiffAt (TS_arg_nrm hS hq)) harg)
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
open SmoothFlow
variable {f N : Phase → Phase}
lemma TS_differentiableAt (hS : SSurf f N) {x : Phase} (hx : x ∈ S0) :
    DifferentiableAt ℝ (TS f N) x := by
  have hq : nrm (eP x) ≠ 0 := by rw [eP_of_S0 hx, hx.1]; norm_num
  exact (TS_contDiffAt hS hq).differentiableAt (by simp)
lemma TS_d_radial (hS : SSurf f N) {x : Phase} (hx : x ∈ S0) :
    fderiv ℝ (TS f N) x x = f x := by
  refine fderiv_line (TS_differentiableAt hS hx) ?_
  have hev : (fun s : ℝ => TS f N (x + s • x)) =ᶠ[𝓝 0] fun s => (1 + s) • f x := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
    have hs' : 0 < 1 + s := by simp at hs; linarith
    have hq : x + s • x = (1 + s) • x := by rw [add_smul, one_smul]
    have he : eP ((1 + s) • x) = (1 + s) • x := by
      rw [show (1 + s) • x = (1 + s) • eP x by rw [eP_of_S0 hx]]
      ext i; fin_cases i <;> simp [eP]
    have hn : nrm ((1 + s) • x) = (1 + s) ^ 2 := by rw [nrm_smul, hx.1, mul_one]
    have hν : ν ((1 + s) • x) = x := by
      simp only [ν, hn, Real.sqrt_sq hs'.le, smul_smul, inv_mul_cancel₀ hs'.ne', one_smul]
    rw [hq, TS, he, hn, Real.sqrt_sq hs'.le, hν]
    have h3 : ((1 + s) • x) 3 = 0 := by simp [hx.2]
    rw [h3, zero_smul, add_zero, ν_of_sphere (hS.sphere x hx)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  simpa using ((hasDerivAt_id (0:ℝ)).const_add 1).smul_const (f x)
lemma TS_d_N (hS : SSurf f N) {x : Phase} (hx : x ∈ S0) :
    fderiv ℝ (TS f N) x dB = N x := by
  refine fderiv_line (TS_differentiableAt hS hx) ?_
  have hfun : (fun s : ℝ => TS f N (x + s • dB)) = fun s => ν (f x + s • N x) := by
    funext s
    have he : eP (x + s • dB) = x := by
      rw [← eP_of_S0 hx]; ext i; fin_cases i <;> simp [eP, dB]
    have h3 : (x + s • dB) 3 = s := by simp [dB, hx.2]
    rw [TS, he, hx.1, Real.sqrt_one, one_smul, ν_of_sphere (S0_sphere hx), h3]
  rw [hfun]
  exact ν_line ((mem_sphere_iff _).1 (hS.sphere x hx)) (hS.perp x hx)
lemma TS_d_tangent (hS : SSurf f N) {x w : Phase} (hx : x ∈ S0) (hw : phaseDot x w = 0)
    (hw3 : w 3 = 0) : fderiv ℝ (TS f N) x w = fderiv ℝ f x w := by
  refine fderiv_line (TS_differentiableAt hS hx) ?_
  set c : ℝ → Phase := fun s => ν (x + s • w)
  have hc : HasDerivAt c w 0 := ν_line hx.1 hw
  have hn : ∀ s, nrm (x + s • w) = 1 + s ^ 2 * nrm w := fun s => by
    rw [nrm_add_smul x w s hw, hx.1]
  have hpos : ∀ s, 0 < nrm (x + s • w) := fun s => by
    rw [hn]; nlinarith [nrm_nonneg w, sq_nonneg s]
  have hcS0 : ∀ s, c s ∈ S0 := fun s => by
    refine ⟨(mem_sphere_iff _).1 (ν_mem (hpos s).ne'), ?_⟩
    simp [c, ν, hx.2, hw3]
  have hfun : (fun s : ℝ => TS f N (x + s • w)) =
      fun s => Real.sqrt (nrm (x + s • w)) • f (c s) := by
    funext s
    have he : eP (x + s • w) = x + s • w := by
      ext i; fin_cases i <;> simp [eP, hx.2, hw3]
    have h3 : (x + s • w) 3 = 0 := by simp [hx.2, hw3]
    rw [TS, he, h3, zero_smul, add_zero, ν_of_sphere (hS.sphere _ (hcS0 s))]
  rw [hfun]
  have hc0 : c 0 = x := by simp [c, ν_of_sphere (S0_sphere hx)]
  have hfd : HasFDerivAt f (fderiv ℝ f x) x :=
    ((hS.smooth x hx).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun s => f (c s)) (fderiv ℝ f x w) 0 :=
    hfd.comp_hasDerivAt_of_eq (0:ℝ) hc hc0.symm
  have hr : HasDerivAt (fun s : ℝ => Real.sqrt (nrm (x + s • w))) 0 0 := by
    have hl : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add x
    have := (nrm_hasDerivAt_comp hl).sqrt (hpos 0).ne'
    simpa [hw] using this
  have key := hr.smul h1
  have e : Real.sqrt (nrm (x + (0:ℝ) • w)) • fderiv ℝ f x w + (0:ℝ) • f (c 0) =
      fderiv ℝ f x w := by simp [hx.1]
  rw [e] at key
  exact key
end
end SphereFlow
end
section
open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal
namespace SphereFlow
noncomputable section
lemma LuFun_lam (p y v : Phase) :
    phaseRadialContact (LuFun p y) (LuFun p v) = nrm p * phaseRadialContact y v := by
  simp only [phaseRadialContact, phaseSymplecticForm, nrm, phaseDot, LuFun]; simp; ring
lemma Lu_apply (p y : Phase) : Lu p y = LuFun p y := rfl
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
local notation "sT" => Real.smoothTransition
variable {D : Plane → Phase} {r : ℝ}
lemma norm_sq_le_planeNormSq (u : Plane) : ‖u‖ ^ 2 ≤ planeNormSq u := by
  have h : ‖u‖ ≤ Real.sqrt (planeNormSq u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    fin_cases i <;> simp [planeNormSq] <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  calc ‖u‖ ^ 2 ≤ Real.sqrt (planeNormSq u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = planeNormSq u := Real.sq_sqrt (planeNormSq_nonneg u)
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
namespace Planar.LField
variable (V : LField)
lemma Fl_fixed {p : ℂ} (h : V.X p = 0) (t : ℝ) : V.Fl t p = p := by
  have hf : ∀ t, HasDerivAt (fun _ : ℝ => p) ((fun _ => V.X) t ((fun _ : ℝ => p) t)) t :=
    fun t => by simpa [h] using hasDerivAt_const t p
  exact (GlobalFlow.eq_flow V.cont V.lipt hf t).symm
end Planar.LField
namespace DiskDyn
noncomputable section
variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)
end
end DiskDyn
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
end LField
end
end Planar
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
local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1
lemma mat_comp (A B : Plane →L[ℝ] Plane) (i j : Fin 2) :
    mat (A.comp B) i j = mat A i 0 * mat B 0 j + mat A i 1 * mat B 1 j := by
  simp only [mat, ContinuousLinearMap.comp_apply]
  rw [map_plane A (B (planeCoordinateVector j))]
  simp; ring
lemma detP_comp (A B : Plane →L[ℝ] Plane) : detP (A.comp B) = detP A * detP B := by
  simp only [detP, mat_comp]; ring
lemma detP_id : detP (ContinuousLinearMap.id ℝ Plane) = 1 := by
  simp [detP, mat, planeCoordinateVector]
lemma map_adjv (M : Plane →L[ℝ] Plane) (x : Plane) : M (adjv M x) = detP M • x := by
  rw [map_plane M (adjv M x)]
  ext i; fin_cases i <;> simp [adjv, detP, mat] <;> ring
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
lemma SourceDisk.cross_inner (S Si : V.SourceDisk) (hRi : S.r₀ < Si.R) {w : ℂ} (hw0 : w ≠ 0)
    (hw : ‖w‖ ≤ S.R) : ∃ t, ‖V.Fl t w‖ = Si.R := by
  by_cases hin : ‖w‖ ≤ Si.R
  · obtain ⟨t, -, ht⟩ := Si.cross_exists hw0 hin
    exact ⟨t, ht⟩
  · push Not at hin
    obtain ⟨t, ht0, htr⟩ := S.enter_back hw
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht0
      ((continuous_norm.comp (V.Fl_continuous_t w)).continuousOn)
      (show Si.R ∈ Icc ‖V.Fl t w‖ ‖V.Fl 0 w‖ from ⟨by linarith, by rw [V.Fl_zero]; exact hin.le⟩)
    exact ⟨s, hs⟩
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
lemma SB_r₀ : L.SB.r₀ = L.r₁ / 2 := rfl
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
lemma inner_cross {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ L.sdf.ρ₁) :
    ∃ t, ‖L.V.Fl t w‖ = L.Si.R :=
  L.SB.cross_inner L.Si (by rw [L.SB_r₀, L.Si_R]; linarith [L.hr₁]) hw0 (by rw [L.SB_R]; exact hw)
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
lemma exists_st {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ L.sdf.ρ₁) :
    ∃ θ t, L.V.Fl t (L.st θ) = w := by
  obtain ⟨t₁, ht₁⟩ := L.inner_cross hw0 hw
  set x := L.V.Fl t₁ w
  have hx : ‖x‖ = L.r₁ := ht₁
  have hback : ∀ t ≤ 0, ‖L.V.Fl t x‖ ≤ L.r₁ := fun t ht => by
    rcases eq_or_lt_of_le ht with e | hlt
    · rw [e, L.V.Fl_zero, hx]
    · exact (L.V.stay_in_back (ρ := L.r₁) L.hr₁ L.Si.out (s := 0) (by rw [L.V.Fl_zero, hx])
        hlt).le
  have hsrc : ∀ y : ℂ, ‖y‖ ≤ L.r₁ → L.sdf.S.c * ‖y‖ ^ 2 ≤ ip (L.V.X y) y :=
    fun y hy => L.sdf.S.src y (hy.trans L.hr₁S)
  have hψc : ContinuousAt L.cc.ψ 0 :=
    (L.cc.ψ_contDiffAt (by simp; exact L.cc.zero_mem)).continuousAt
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 hψc L.s₀ L.hs₀
  obtain ⟨T, hT0, hT⟩ := LField.tendsto_back L.sdf.S.hc hsrc hback hδ
  have hcont : ContinuousOn (fun t => ‖L.cc.ψ (L.V.Fl (-t) x)‖) (Icc 0 T) := fun t ht => by
    have h1 : ContinuousAt (fun t : ℝ => L.V.Fl (-t) x) t :=
      ((L.V.Fl_continuous_t x).comp continuous_neg).continuousAt
    have h2 : ContinuousAt L.cc.ψ (L.V.Fl (-t) x) :=
      (L.cc.ψ_contDiffAt (L.hr₁W _ (hback _ (by linarith [ht.1]))).1).continuousAt
    exact (continuous_norm.continuousAt.comp (ContinuousAt.comp (g := L.cc.ψ) (f := fun t : ℝ => L.V.Fl (-t) x) (x := t) h2 h1)).continuousWithinAt
  have hf0 : L.s₀ ≤ ‖L.cc.ψ (L.V.Fl (-0) x)‖ := by
    rw [neg_zero, L.V.Fl_zero]
    have := L.hlow x (by rw [hx]; linarith [L.hrl₁, L.hr₁]) hx.le
    linarith [L.hs₀m]
  have hfT : ‖L.cc.ψ (L.V.Fl (-T) x)‖ ≤ L.s₀ := by
    have := hδb (x := L.V.Fl (-T) x) (by rw [dist_zero_right]; exact hT T le_rfl)
    rw [L.cc.ψ_zero, dist_zero_right] at this
    exact this.le
  obtain ⟨t', ht', hft'⟩ := intermediate_value_Icc' hT0 hcont ⟨hfT, hf0⟩
  set p := L.V.Fl (-t') x
  have hp1 : ‖p‖ ≤ L.r₁ := hback _ (by linarith [ht'.1])
  have hpl : ‖p‖ < L.rl := by
    by_contra hc; push Not at hc
    have := L.hlow p hc hp1
    have : ‖L.cc.ψ p‖ = L.s₀ := hft'
    linarith [L.hs₀m]
  have hψn : ‖L.cc.ψ p‖ < L.li.s := by
    have : ‖L.cc.ψ p‖ = L.s₀ := hft'
    rw [this]; exact L.hs₀s
  have hgp : L.li.g (L.cc.ψ p) = p := L.hleft p hpl hψn
  set θ := Complex.arg (L.cc.ψ p)
  have hψp : L.cc.ψ p = (L.s₀ : ℂ) * Complex.exp (θ * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (L.cc.ψ p)
    rw [show ‖L.cc.ψ p‖ = L.s₀ from hft'] at this
    exact this.symm
  refine ⟨θ, t' + -t₁, ?_⟩
  have hst : L.st θ = p := by rw [LeafData.st, ← hψp, hgp]
  rw [hst, show p = L.V.Fl (-t') x from rfl, ← L.V.Fl_add,
    show -t' + (t' + -t₁) = -t₁ by ring, show x = L.V.Fl t₁ w from rfl, ← L.V.Fl_add,
    add_neg_cancel, L.V.Fl_zero]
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
lemma norm_mkq_sub (x n : Plane) : ‖mkq x n - qOf x‖ = ‖n‖ := by
  have e : mkq x n - qOf x = ![0, 0, n 0, n 1] := by ext i; fin_cases i <;> simp [mkq, qOf]
  rw [e]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    fin_cases i <;> simp
    · exact norm_le_pi_norm n 0
    · exact norm_le_pi_norm n 1
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    fin_cases i
    · have := norm_le_pi_norm (![0, 0, n 0, n 1] : Phase) 2; simpa using this
    · have := norm_le_pi_norm (![0, 0, n 0, n 1] : Phase) 3; simpa using this
lemma norm_lt_of_planeNormSq_lt {n : Plane} {ε : ℝ} (hε : 0 < ε) (h : planeNormSq n < ε ^ 2) :
    ‖n‖ < ε := by
  have := sq_norm_le_planeNormSq n
  nlinarith [norm_nonneg n]
lemma tube_product (D : PositiveEllipticRationalDisk K) : ∃ ε > 0, ∀ x ∈ unitCircle, ∀ n : Plane,
    planeNormSq n < ε → mkq x n ∈ (tube D).U := by
  have hc : IsCompact (qOf '' unitCircle) :=
    unitCircle_isCompact.image (by unfold qOf; fun_prop)
  obtain ⟨ε₀, hε₀, hsub⟩ := hc.exists_thickening_subset_open (tube D).isOpen (tube D).core
  refine ⟨ε₀ ^ 2, by positivity, fun x hx n hn => hsub ?_⟩
  rw [mem_thickening_iff]
  refine ⟨qOf x, ⟨x, hx, rfl⟩, ?_⟩
  rw [dist_eq_norm, norm_mkq_sub]
  exact norm_lt_of_planeNormSq_lt hε₀ hn
namespace RoundSetup
variable (S : RoundSetup C) {Z : Zones}
variable {S}
end RoundSetup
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
lemma mkqL_apply (p : Plane × Plane) : mkqL p = mkq p.1 p.2 := rfl
namespace RoundSetup
variable (S : RoundSetup C)
variable {S} {σr s : ℝ}
end RoundSetup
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
lemma τP_neg {x : Plane} (hx : x ∈ unitCircle) {σr : ℝ} (hσr : σr ∈ Ioc 0 T.σmax) :
    T.τP σr (-x) = -T.τP σr x := by
  have h1 : T.τS σr (-x) = -T.τS σr x := by
    rw [τS_circle hx, τS_circle (neg_unitCircle hx)]; exact T.τc_neg hx hσr
  rw [τP, h1, map_neg]; rfl
lemma rib_neg {x : Plane} (hx : x ∈ unitCircle) {σr : ℝ} (hσr : σr ∈ Ioc 0 T.σmax) (ρ : ℝ) :
    T.rib σr (-x) (-ρ) = -T.rib σr x ρ := by
  rw [rib, rib, T.τP_neg hx hσr, smul_neg, neg_smul, neg_neg, RoundSetup.neg_Tm_mkq hx]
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
lemma nrm_pos_of_ne {y : Phase} (hy : nrm y ≠ 0) : 0 < nrm y :=
  lt_of_le_of_ne (nrm_nonneg y) (Ne.symm hy)
def Jp (b : Plane) : Plane := ![-b 1, b 0]
end
end Twist
end
section
open BirkhoffGlobalSection Set Filter Topology MeasureTheory
open scoped ContDiff Real
namespace Twist
noncomputable section
def stp (a x : ℝ) : ℝ := Real.smoothTransition (x - a)
def σ₁ (x : ℝ) : ℝ := stp 2 x
def σ₂ (L x : ℝ) : ℝ := stp 3 x * stp 0 (L - x)
def cL (L : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..L, 2 * t * (1 - σ₁ t)) / ∫ t in (0 : ℝ)..L, 2 * t * σ₂ L t
def Sp (L x : ℝ) : ℝ := σ₁ x + cL L * σ₂ L x
def Qp (L x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, 2 * t * Sp L t
def Ip (L x : ℝ) : ℝ := x ^ 2 * Sp L x - Qp L x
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
end CircleLift
def rot (α : ℝ) (v : Plane) : Plane := DiskDyn.eC (Complex.exp ((α : ℂ) * Complex.I) * cz v)
lemma cz_rot (α : ℝ) (v : Plane) : cz (rot α v) = Complex.exp ((α : ℂ) * Complex.I) * cz v := by
  simp [rot, cz]
lemma planeNormSq_rot (α : ℝ) (v : Plane) : planeNormSq (rot α v) = planeNormSq v := by
  rw [rot, DiskDyn.planeNormSq_eC, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← norm_cz_sq]
lemma rot_zero (v : Plane) : rot 0 v = v := by simp [rot, cz]
namespace CircleLift
variable (C : CircleLift)
def Hh (L : ℝ) (b : Plane) : ℝ := -C.δ (Complex.arg (cz b)) * Ip L (rad b)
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
lemma rad_pos {v : Plane} (hv : v ≠ 0) : 0 < rad v := by
  apply Real.sqrt_pos.2
  have : planeNormSq v ≠ 0 := by
    intro h; apply hv
    have h0 : v 0 ^ 2 + v 1 ^ 2 = 0 := h
    ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact lt_of_le_of_ne (Rounding.planeNormSq_nonneg v) (Ne.symm this)
namespace CircleLift
variable (C : CircleLift)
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
lemma rad_smul {s : ℝ} (hs : 0 ≤ s) (v : Plane) : rad (s • v) = s * rad v := by
  rw [rad, Rounding.planeNormSq_smul, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]; rfl
namespace CircleLift
variable (C : CircleLift)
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
lemma decomp_basis {b : Plane} (hb : planeNormSq b ≠ 0) (w : Plane) :
    w = (pdot w b / planeNormSq b) • b + (pdot w (Jp b) / planeNormSq b) • Jp b := by
  ext i; fin_cases i <;> simp [pdot, Jp, planeNormSq] at hb ⊢ <;> field_simp <;> ring
namespace CircleLift
variable (C : CircleLift)
end CircleLift
namespace CircleLift
variable (C : CircleLift)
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
end Params
end TwistSetup
end
end Twist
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
lemma pt_flow {w : ℂ} (h : ∃ t, ‖V.Fl t w‖ = O.R) (s : ℝ) : O.pt (V.Fl s w) = O.pt w := by
  have h1 : ‖V.Fl (O.time w - s) (V.Fl s w)‖ = O.R := by
    rw [← V.Fl_add, add_sub_cancel]; exact O.time_spec h
  rw [pt, O.time_eq h1, ← V.Fl_add, add_sub_cancel]; rfl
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
lemma Bd_sphere {v : Plane} (hv : v ≠ 0) : Bd p a v ∈ unitThreeSphere := by
  have hn : planeNormSq v ≠ 0 := nz_ne_zero_iff.2 hv
  have hx := nz_mem hn
  have hne : planeNormSq (pP (mkq (nz v) ((a * (1 - Twist.rad v)) • S.τP p.σr (nz v)))) ≠ 0 := by
    rw [pP_mkq, show planeNormSq (nz v) = 1 from hx]; norm_num
  rw [Bd, CollarData.rib, mem_sphere_iff, Tm_nrm (tknot D) hne, pP_mkq]; exact hx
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
end ΩData
end
end Exit
end
section
open BirkhoffGlobalSection Set Filter Topology Planar Metric SphereFlow
open scoped ContDiff NNReal Real ComplexConjugate
namespace DiskDyn
noncomputable section
variable {K : Set Phase}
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
lemma Ωc_contDiffAt {w : ℂ} (hw : eC w ∈ X.O.Rg) : ContDiffAt ℝ ∞ X.Ωc w :=
  eC.symm.contDiff.contDiffAt.comp w ((X.O.Ω_contDiffAt hw).comp w eC.contDiff.contDiffAt)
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
end ExitSetup
end
end Exit
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric
open scoped ContDiff Real
namespace Twist
noncomputable section
open DiskDyn Rounding
lemma nz_smul {s : ℝ} (hs : 0 < s) (b : Plane) : nz (s • b) = nz b := by
  by_cases hb : planeNormSq b = 0
  · have : b = 0 := Exit.nz_ne_zero_iff.not_left.1 (by simpa using hb)
    subst this; simp
  · simp only [nz, Rounding.planeNormSq_smul, smul_smul]
    congr 1
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le, mul_inv]
    field_simp
end
end Twist
namespace Planar.LField
end Planar.LField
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
end TwistSetup.Params
end
end Twist
end
section
open BirkhoffGlobalSection Set Filter Topology MeasureTheory SphereFlow Metric
open scoped ContDiff Real
namespace Twist
noncomputable section
open DiskDyn
variable {K : Set Phase}
namespace TwistSetup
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
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Twist Exit
lemma rad_neg (v : Plane) : rad (-v) = rad v := by simp [rad, planeNormSq]
lemma rad_ιP {v : Plane} (hv : v ≠ 0) (h2 : rad v ≤ 2) : rad (ιP v) = 2 - rad v := by
  have hr := rad_pos hv
  rw [ιP, rad_smul (div_nonneg (by linarith) hr.le), rad_neg]
  field_simp
lemma nz_ιP {v : Plane} (hv : v ≠ 0) (h2 : rad v < 2) : nz (ιP v) = -nz v := by
  have hr := rad_pos hv
  rw [ιP, nz_smul (div_pos (by linarith) hr), Rounding.nz_neg]
lemma ιP_ne {v : Plane} (hv : v ≠ 0) (h2 : rad v < 2) : ιP v ≠ 0 := by
  intro h
  have := rad_ιP hv h2.le
  have h0 : rad (0 : Plane) = 0 := by simp [rad, planeNormSq]
  rw [h, h0] at this; linarith
lemma ιP_ιP {v : Plane} (hv : v ≠ 0) (h2 : rad v < 2) : ιP (ιP v) = v := by
  have hr := rad_pos hv
  rw [show ιP (ιP v) = ((2 - rad (ιP v)) / rad (ιP v)) • (-ιP v) from rfl, rad_ιP hv h2.le]
  simp only [ιP, smul_neg, neg_neg, smul_smul]
  have h2r : 2 - rad v ≠ 0 := by linarith
  rw [show (2 - (2 - rad v)) / (2 - rad v) * ((2 - rad v) / rad v) = 1 by
    rw [sub_sub_cancel]; field_simp, one_smul]
lemma ιP_contDiffAt {v : Plane} (hv : v ≠ 0) : ContDiffAt ℝ ∞ ιP v := by
  have hr := rad_contDiffAt hv
  have hr0 := (rad_pos hv).ne'
  exact ((contDiffAt_const.sub hr).div hr hr0).smul contDiffAt_id.neg
lemma Bd_ιP {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
    (p : S.Params) (a : ℝ) {v : Plane} (hv : v ≠ 0) (h2 : rad v < 2) :
    Bd p a (ιP v) = -Bd p a v := by
  have hn : planeNormSq v ≠ 0 := Exit.nz_ne_zero_iff.2 hv
  rw [Bd, Bd, nz_ιP hv h2, rad_ιP hv h2.le,
    show a * (1 - (2 - rad v)) = -(a * (1 - rad v)) by ring]
  exact CollarData.rib_neg (T := S.toCollarData) (nz_mem hn) ⟨p.hσr.1, p.hσr.2.le⟩ _
lemma diskChar_neg (f : Plane → Phase) (u : Plane) :
    diskCharacteristic (fun v => -f v) u = diskCharacteristic f u := by
  have hd : fderiv ℝ (fun v => -f v) u = -fderiv ℝ f u := fderiv_neg
  have hneg : ∀ y w : Phase, phaseRadialContact (-y) (-w) = phaseRadialContact y w := by
    intro y w; simp [phaseRadialContact, phaseSymplecticForm]
  ext i; fin_cases i <;>
    simp only [diskCharacteristic, hd, neg_apply, hneg]
lemma ιP_char {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
    (p : S.Params) (a : ℝ) {v : Plane} (hv : v ≠ 0) (h2 : rad v < 2) :
    fderiv ℝ ιP v (diskCharacteristic (Bd p a) v) =
      detP (fderiv ℝ ιP v) • diskCharacteristic (Bd p a) (ιP v) := by
  have hι := (ιP_contDiffAt hv).differentiableAt (by simp)
  have hB := (Bd_contDiffAt p a (ιP_ne hv h2)).differentiableAt (by simp)
  have hev : (fun w => Bd p a (ιP w)) =ᶠ[𝓝 v] fun w => -Bd p a w := by
    have hr : ∀ᶠ w in 𝓝 v, w ≠ 0 ∧ rad w < 2 := by
      have h1 : ∀ᶠ w in 𝓝 v, w ≠ 0 := isOpen_ne.mem_nhds hv
      have h2' : ∀ᶠ w in 𝓝 v, rad w < 2 :=
        (rad_contDiffAt hv).continuousAt.eventually (gt_mem_nhds h2)
      exact h1.and h2'
    filter_upwards [hr] with w hw
    exact Bd_ιP p a hw.1 hw.2
  have h1 : diskCharacteristic (fun w => Bd p a (ιP w)) v = diskCharacteristic (Bd p a) v := by
    rw [Rounding.diskChar_congr' hev, diskChar_neg]
  have h2' := diskChar_comp (f := Bd p a) (ψ := ιP) hB hι
  rw [show (fun w => Bd p a (ιP w)) = Bd p a ∘ ιP from rfl] at h1
  rw [← h1, h2', map_adjv]
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Twist Exit
lemma rad_eC (w : ℂ) : rad (eC w) = ‖w‖ := by
  rw [rad, planeNormSq_eC, Real.sqrt_sq (norm_nonneg w)]
lemma eC_ne {w : ℂ} (hw : w ≠ 0) : eC w ≠ 0 := fun h => hw (eC.injective (h.trans (map_zero eC).symm))
lemma ιc_eq (w : ℂ) : ιc w = ((2 - ‖w‖) / ‖w‖ : ℝ) • (-w) := by
  rw [ιc, ιP, rad_eC, map_smul, map_neg, ContinuousLinearEquiv.symm_apply_apply]
lemma norm_ιc {w : ℂ} (hw : w ≠ 0) (h2 : ‖w‖ ≤ 2) : ‖ιc w‖ = 2 - ‖w‖ := by
  have := rad_ιP (eC_ne hw) (by rw [rad_eC]; exact h2)
  rw [← rad_eC (ιc w), ιc, ContinuousLinearEquiv.apply_symm_apply, this, rad_eC]
lemma ιc_ιc {w : ℂ} (hw : w ≠ 0) (h2 : ‖w‖ < 2) : ιc (ιc w) = w := by
  rw [ιc, ιc, ContinuousLinearEquiv.apply_symm_apply, ιP_ιP (eC_ne hw) (by rw [rad_eC]; exact h2),
    ContinuousLinearEquiv.symm_apply_apply]
lemma ιc_circle {w : ℂ} (hw : ‖w‖ = 1) : ιc w = -w := by
  rw [ιc_eq, hw]; norm_num
lemma ιc_contDiffAt {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ ιc w :=
  eC.symm.contDiff.contDiffAt.comp w ((ιP_contDiffAt (eC_ne hw)).comp w eC.contDiff.contDiffAt)
lemma ιc_fderiv {w : ℂ} (hw : w ≠ 0) : fderiv ℝ ιc w =
    (eC.symm : Plane →L[ℝ] ℂ).comp ((fderiv ℝ ιP (eC w)).comp (eC : ℂ →L[ℝ] Plane)) := by
  have hι := (ιP_contDiffAt (eC_ne hw)).differentiableAt (by simp)
  exact (eC.symm.hasFDerivAt.comp w (hι.hasFDerivAt.comp w eC.hasFDerivAt)).fderiv
def dι (w : ℂ) : ℝ := detP (fderiv ℝ ιP (eC w))
lemma ιc_Yc {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
    (p : S.Params) (a : ℝ) {w : ℂ} (hw : w ≠ 0) (h2 : ‖w‖ < 2) :
    fderiv ℝ ιc w (Yc (Bd p a) w) = dι w • Yc (Bd p a) (ιc w) := by
  rw [ιc_fderiv hw]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    Yc, ContinuousLinearEquiv.apply_symm_apply]
  rw [ιP_char p a (eC_ne hw) (by rw [rad_eC]; exact h2), map_smul, dι, ιc,
    ContinuousLinearEquiv.apply_symm_apply]
lemma dι_continuousAt {w : ℂ} (hw : w ≠ 0) : ContinuousAt dι w := by
  have h1 : ContinuousAt (fderiv ℝ ιP) (eC w) :=
    ((ιP_contDiffAt (eC_ne hw)).fderiv_right (m := 0) (by simp)).continuousAt
  exact CenterChart.detP_continuous.continuousAt.comp (h1.comp eC.continuous.continuousAt)
namespace BdLab
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
  {p : S.Params} (B : BdData p)
lemma X_eq {w : ℂ} (h1 : 1 - B.η ≤ ‖w‖) (h2 : ‖w‖ ≤ 1 + B.η) : B.V.X w = Yc (Bd p B.a) w := by
  rw [BdData.V_X, B.Y_eq h1 h2]
lemma inner {w : ℂ} (h1 : 1 - B.η ≤ ‖w‖) (h2 : ‖w‖ ≤ 1) :
    (∃ t, ‖B.V.Fl t w‖ = 1) ∧ (∃ σ, ‖B.V.Fl σ (ιc w)‖ = 1) ∧
      B.OC.pt (ιc w) = -B.OC.pt w := by
  have hη := B.hη; have hη2 := B.hη2
  obtain ⟨T, hT0, hT1, hseg⟩ := LField.reach (V := B.V) (r₁ := 1 - B.η) (r₂ := 1) (c := B.c)
    (by linarith) (by linarith) B.hc (fun y hy1 hy2 => B.ip_ge hy1 (by linarith)) h1 h2
  have hne : ∀ t ∈ Icc 0 T, B.V.Fl t w ≠ 0 := fun t ht h => by
    have := (hseg t ht).1; rw [h, norm_zero] at this; linarith
  have hcorr := LField.orbit_corr (V := B.V) (W := B.V) (Ω := ιc) (h := dι) (z₀ := w) hT0
    (fun t ht => ((ιc_contDiffAt (hne t ht)).differentiableAt (by simp)).hasFDerivAt)
    (fun t ht => by
      have hs := hseg t ht
      rw [X_eq B hs.1 (by linarith), ιc_Yc p B.a (hne t ht) (by linarith),
        X_eq B (by rw [norm_ιc (hne t ht) (by linarith)]; linarith)
          (by rw [norm_ιc (hne t ht) (by linarith)]; linarith)])
    (fun t ht => (ContinuousAt.comp (g := dι) (f := fun t => B.V.Fl t w) (x := t)
      (dι_continuousAt (hne t ht)) (B.V.Fl_continuous_t w).continuousAt).continuousWithinAt)
  have hT := hcorr T ⟨hT0, le_rfl⟩
  set σ := ∫ s in (0 : ℝ)..T, dι (B.V.Fl s w)
  have hpt : B.OC.pt w = B.V.Fl T w := by
    rw [LField.OutCircle.pt, B.OC.time_eq (show ‖B.V.Fl T w‖ = B.OC.R from hT1)]
  have hσ1 : ‖B.V.Fl σ (ιc w)‖ = 1 := by
    rw [← hT, ιc_circle hT1, norm_neg, hT1]
  refine ⟨⟨T, hT1⟩, ⟨σ, hσ1⟩, ?_⟩
  rw [LField.OutCircle.pt, B.OC.time_eq (show ‖B.V.Fl σ (ιc w)‖ = B.OC.R from hσ1), ← hT,
    ιc_circle hT1, hpt]
lemma cross {w : ℂ} (h1 : 1 - B.η ≤ ‖w‖) (h2 : ‖w‖ ≤ 1 + B.η) : ∃ t, ‖B.V.Fl t w‖ = 1 := by
  have hη := B.hη; have hη2 := B.hη2
  rcases le_total ‖w‖ 1 with h | h
  · exact (inner B h1 h).1
  · have hw : w ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; linarith
    have hn := norm_ιc hw (by linarith)
    have := (inner B (w := ιc w) (by rw [hn]; linarith) (by rw [hn]; linarith)).2.1
    rwa [ιc_ιc hw (by linarith)] at this
end BdLab
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real ComplexConjugate
namespace Conj
noncomputable section
open DiskDyn Rounding Twist Exit
lemma gi_gi (s : ℝ) (z : ℂ) : gi s (gi s z) = z := by
  by_cases h : s = 1 <;> simp [gi, h]
lemma norm_gi (s : ℝ) (z : ℂ) : ‖gi s z‖ = ‖z‖ := by
  by_cases h : s = 1 <;> simp [gi, h]
lemma gi_injective (s : ℝ) : Function.Injective (gi s) := fun a b h => by
  rw [← gi_gi s a, h, gi_gi]
def giL (s : ℝ) : ℂ →L[ℝ] ℂ :=
  if s = 1 then ContinuousLinearMap.id ℝ ℂ else (Complex.conjCLE : ℂ →L[ℝ] ℂ)
lemma giL_apply (s : ℝ) (z : ℂ) : giL s z = gi s z := by
  by_cases h : s = 1 <;> simp [giL, gi, h]
lemma gi_eq (s : ℝ) : gi s = giL s := funext fun z => (giL_apply s z).symm
lemma gi_contDiff (s : ℝ) : ContDiff ℝ ∞ (gi s) := by rw [gi_eq]; exact (giL s).contDiff
lemma gi_exp {s : ℝ} (hs : s = 1 ∨ s = -1) (ϑ : ℝ) :
    gi s (Complex.exp (s * ϑ * Complex.I)) = Complex.exp (ϑ * Complex.I) := by
  rcases hs with rfl | rfl
  · simp [gi]
  · simp only [gi, show ((-1 : ℝ) = 1) = False by norm_num, if_false]
    rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
namespace BdLab
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
  {p : S.Params} (B : BdData p)
lemma Ao_open : IsOpen (Ao B) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
lemma Ao_ne {w : ℂ} (hw : w ∈ Ao B) : w ≠ 0 := fun h => by
  have := hw.1; rw [h, norm_zero] at this; linarith [B.hη2]
lemma H_contDiffAt (s : ℝ) {w : ℂ} (hw : w ∈ Ao B) : ContDiffAt ℝ ∞ (H B s) w := by
  have hcr := cross B hw.1.le hw.2.le
  have hpt := B.OC.pt_contDiffAt B.Fl_contDiff hcr
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ((‖w‖ : ℝ) : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w (contDiffAt_norm ℝ (Ao_ne B hw))
  exact hn.mul ((gi_contDiff s).contDiffAt.comp w hpt)
lemma H_circle (s : ℝ) {z : ℂ} (hz : ‖z‖ = 1) : H B s (gi s z) = z := by
  have hz' : ‖gi s z‖ = 1 := by rw [norm_gi, hz]
  have hpt : B.OC.pt (gi s z) = gi s z := by
    rw [LField.OutCircle.pt, B.OC.time_eq (t := 0) (by rw [B.V.Fl_zero]; exact hz'), B.V.Fl_zero]
  rw [H, hpt, gi_gi, hz', Complex.ofReal_one, one_mul]
end BdLab
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding
namespace GF
variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)
lemma Fl_contDiff : ContDiff ℝ ∞ fun q : ℝ × ℂ => (W D).Fl q.1 q.2 :=
  LField.ofSmooth_Fl_contDiff _ (Wf_contDiff D) (Wf_supp D)
lemma W_X_zero : (W D).X 0 = 0 := by
  have h0 : (0 : Plane) ∈ openUnitDisk := by simp [openUnitDisk, planeNormSq]
  rw [W_X]
  simp [Yc, (D.characteristic_zero 0 h0).2 rfl]
lemma Fl_ne_zero {z : ℂ} (hz : z ≠ 0) (t : ℝ) : (W D).Fl t z ≠ 0 :=
  LField.Fl_ne_zero (W_X_zero D) hz t
lemma Fl_lt_one {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) : ‖(W D).Fl t z‖ < 1 := by
  by_contra h
  push Not at h
  have hfix : (W D).X ((W D).Fl t z) = 0 := Wf_zero D h
  have h1 : (W D).Fl (-t) ((W D).Fl t z) = z := by
    rw [← (W D).Fl_add, add_neg_cancel, (W D).Fl_zero]
  rw [(W D).Fl_fixed hfix] at h1
  rw [h1] at h; linarith
end GF
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Planar.LField
theorem reach_back {V : LField} {r₁ r₂ c : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hc : 0 < c)
    (hout : ∀ y : ℂ, r₁ ≤ ‖y‖ → ‖y‖ ≤ r₂ → c ≤ ip (V.X y) y) {w : ℂ} (h1 : r₁ ≤ ‖w‖)
    (h2 : ‖w‖ ≤ r₂) : ∃ T ≥ 0, ‖V.Fl (-T) w‖ = r₁ := by
  have hr₂ : 0 < r₂ := by linarith
  have hout2 : ∀ y : ℂ, ‖y‖ = r₂ → 0 < ip (V.X y) y := fun y hy =>
    lt_of_lt_of_le hc (hout y (by rw [hy]; exact hr.le) hy.le)
  have hup : ∀ t ≥ 0, ‖V.Fl (-t) w‖ ≤ r₂ := fun t ht => by
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h, neg_zero, V.Fl_zero]; exact h2
    · exact (V.stay_in_back hr₂ hout2 (s := 0) (by rw [V.Fl_zero]; exact h2)
        (by linarith)).le
  have hex : ∃ t₁ ≥ 0, ‖V.Fl (-t₁) w‖ ≤ r₁ := by
    by_contra hno
    push Not at hno
    set T := r₂ ^ 2 / c
    have hT : 0 < T := by positivity
    set g : ℝ → ℝ := fun t => ‖V.Fl (-t) w‖ ^ 2 + 2 * c * t
    have hg : ∀ t, HasDerivAt g (-(2 * ip (V.X (V.Fl (-t) w)) (V.Fl (-t) w)) + 2 * c) t :=
      fun t => by
        have h1 := (V.nsq_deriv w (-t)).comp t (hasDerivAt_neg t)
        have := h1.add ((hasDerivAt_id t).const_mul (2 * c))
        exact this.congr_deriv (by ring)
    have hanti : AntitoneOn g (Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t _ => (hg t).continuousAt.continuousWithinAt)
        (fun t _ => (hg t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hg t).deriv]
      have := hout _ (hno t ht.1.le).le (hup t ht.1.le)
      linarith
    have hgT := hanti ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
    simp only [g, neg_zero, V.Fl_zero, mul_zero, add_zero] at hgT
    have hcT : 2 * c * T = 2 * r₂ ^ 2 := by simp only [T]; field_simp
    nlinarith [norm_nonneg (V.Fl (-T) w), norm_nonneg w]
  obtain ⟨t₁, ht₁, ht₁r⟩ := hex
  have hcont : ContinuousOn (fun t => ‖V.Fl (-t) w‖) (Icc 0 t₁) :=
    (continuous_norm.comp ((V.Fl_continuous_t w).comp continuous_neg)).continuousOn
  obtain ⟨T, hT, hTe⟩ := intermediate_value_Icc' ht₁ hcont
    ⟨ht₁r, by simp only [neg_zero, V.Fl_zero]; exact h1⟩
  exact ⟨T, hT.1, hTe⟩
end Planar.LField
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (X : ExitSetup q)
variable {X}
lemma W_cross_in {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ X.L.sdf.ρ₁) :
    ∃ t, ‖(GF.W X.D₂).Fl t w‖ = X.L.sdf.ρ₁ := by
  set V := X.L.V
  have hcr : ∃ t, ‖V.Fl t w‖ = X.L.SB.R := X.L.outer_cross hw0 hw
  have hT0 := X.L.SB.exitTime_nonneg hw0 (by rw [X.L.SB_R]; exact hw)
  set T := X.L.SB.exitTime w
  have hle : ∀ t ∈ Icc 0 T, ‖V.Fl t w‖ ≤ X.L.sdf.ρ₁ := fun t ht => by
    have := X.L.SB.le_before (by rw [X.L.SB_R]; exact hw) hcr hT0 ht
    rwa [X.L.SB_R] at this
  have hlt1 : ∀ t ∈ Icc 0 T, ‖V.Fl t w‖ < 1 := fun t ht =>
    lt_of_le_of_lt (hle t ht) ρ₁_lt_one
  have hcorr := LField.orbit_corr (V := V) (W := GF.W X.D₂) (Ω := id)
    (h := fun y => (GF.χ y)⁻¹) (z₀ := w) hT0
    (fun t _ => by rw [fderiv_id]; exact hasFDerivAt_id _)
    (fun t ht => by
      rw [fderiv_id, ContinuousLinearMap.id_apply, GF.W_X, id, smul_smul,
        inv_mul_cancel₀ (GF.χ_pos (hlt1 t ht)).ne', one_smul]
      show X.L.sdf.Y (V.Fl t w) = _
      rw [X.L.sdf.agree _ (by linarith [hle t ht, X.L.sdf.hρ₁₂])])
    (fun t ht => by
      have hc : ContinuousAt (fun t => GF.χ (V.Fl t w)) t :=
        GF.χ_contDiff.continuous.continuousAt.comp (V.Fl_continuous_t w).continuousAt
      exact (hc.inv₀ (GF.χ_pos (hlt1 t ht)).ne').continuousWithinAt)
  have h := hcorr T ⟨hT0, le_rfl⟩
  simp only [id] at h
  refine ⟨∫ s in (0 : ℝ)..T, (GF.χ (V.Fl s w))⁻¹, ?_⟩
  rw [← h]
  have := X.L.SB.exitTime_spec hcr
  rwa [X.L.SB_R] at this
lemma W_cross (hcol : Collar' X) {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) :
    ∃ t, ‖(GF.W X.D₂).Fl t w‖ = X.L.sdf.ρ₁ := by
  rcases le_or_gt ‖w‖ X.L.sdf.ρ₁ with h | h
  · exact W_cross_in hw0 h
  · -- the minimum of the outward speed on the annulus
    set An : Set ℂ := {y | X.L.sdf.ρ₁ ≤ ‖y‖ ∧ ‖y‖ ≤ ‖w‖}
    have hAn : IsCompact An := by
      refine Metric.isCompact_of_isClosed_isBounded
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) ?_
      exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := ‖w‖)).subset fun y hy => by
        rw [mem_closedBall, dist_zero_right]; exact hy.2
    have hne : An.Nonempty := ⟨w, h.le, le_rfl⟩
    have hgc' : Continuous (fun y => ip ((GF.W X.D₂).X y) y) :=
      ip_continuous.comp ((GF.W X.D₂).lip.continuous.prodMk continuous_id)
    have hgc : ContinuousOn (fun y => ip ((GF.W X.D₂).X y) y) An := hgc'.continuousOn
    obtain ⟨y₀, hy₀, hmin⟩ := hAn.exists_isMinOn hne hgc
    have hc : 0 < ip ((GF.W X.D₂).X y₀) y₀ :=
      ip_W_pos hcol hy₀.1 (lt_of_le_of_lt hy₀.2 hw1)
    obtain ⟨T, -, hT⟩ := LField.reach_back (V := GF.W X.D₂) X.L.sdf.hρ₁ h hc
      (fun y hy1 hy2 => isMinOn_iff.1 hmin y ⟨hy1, hy2⟩) h.le le_rfl
    exact ⟨-T, hT⟩
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} {X : ExitSetup q}
lemma OCW_pt_in (hcol : Collar' X) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ X.L.sdf.ρ₁) :
    (OCW hcol).pt w = X.L.SB.exitPt w := by
  set V := X.L.V
  have hcr : ∃ t, ‖V.Fl t w‖ = X.L.SB.R := X.L.outer_cross hw0 hw
  have hT0 := X.L.SB.exitTime_nonneg hw0 (by rw [X.L.SB_R]; exact hw)
  set T := X.L.SB.exitTime w
  have hle : ∀ t ∈ Icc 0 T, ‖V.Fl t w‖ ≤ X.L.sdf.ρ₁ := fun t ht => by
    have := X.L.SB.le_before (by rw [X.L.SB_R]; exact hw) hcr hT0 ht
    rwa [X.L.SB_R] at this
  have hlt1 : ∀ t ∈ Icc 0 T, ‖V.Fl t w‖ < 1 := fun t ht =>
    lt_of_le_of_lt (hle t ht) ρ₁_lt_one
  have hcorr := LField.orbit_corr (V := V) (W := GF.W X.D₂) (Ω := id)
    (h := fun y => (GF.χ y)⁻¹) (z₀ := w) hT0
    (fun t _ => by rw [fderiv_id]; exact hasFDerivAt_id _)
    (fun t ht => by
      rw [fderiv_id, ContinuousLinearMap.id_apply, GF.W_X, id, smul_smul,
        inv_mul_cancel₀ (GF.χ_pos (hlt1 t ht)).ne', one_smul]
      show X.L.sdf.Y (V.Fl t w) = _
      rw [X.L.sdf.agree _ (by linarith [hle t ht, X.L.sdf.hρ₁₂])])
    (fun t ht => by
      have hc : ContinuousAt (fun t => GF.χ (V.Fl t w)) t :=
        GF.χ_contDiff.continuous.continuousAt.comp (V.Fl_continuous_t w).continuousAt
      exact (hc.inv₀ (GF.χ_pos (hlt1 t ht)).ne').continuousWithinAt)
  have h := hcorr T ⟨hT0, le_rfl⟩
  simp only [id] at h
  have hspec := X.L.SB.exitTime_spec hcr
  rw [X.L.SB_R] at hspec
  rw [LField.OutCircle.pt, (OCW hcol).time_eq (show ‖(GF.W X.D₂).Fl _ w‖ = (OCW hcol).R by
    rw [← h]; exact hspec), ← h]
  rfl
lemma norm_OCW_pt (hcol : Collar' X) {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) :
    ‖(OCW hcol).pt w‖ = X.L.sdf.ρ₁ := (OCW hcol).norm_pt (W_cross hcol hw0 hw1)
lemma circ_Rg {y : ℂ} (hy : ‖y‖ = X.L.sdf.ρ₁) : eC y ∈ X.O.Rg := by
  have h2 : planeNormSq (eC y) = X.L.sdf.ρ₁ ^ 2 := by rw [planeNormSq_eC, hy]
  refine ⟨by rw [h2]; exact X.hρ₁, ?_⟩
  rw [h2]; nlinarith [X.L.sdf.hρ₁, X.L.sdf.hρ₁₂, X.L.sdf.hρ₂]
lemma circ_cross {y : ℂ} (hy : ‖y‖ = X.L.sdf.ρ₁) : ∃ t, ‖X.B.V.Fl t (X.Ωc y)‖ = 1 := by
  have h := X.O.norm_Ω (circ_Rg hy)
  obtain ⟨t, -, ht⟩ := X.B.cross h.1.le h.2.le
  exact ⟨t, ht⟩
lemma lab_flow (hcol : Collar' X) {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) (s : ℝ) :
    lab hcol ((GF.W X.D₂).Fl s w) = lab hcol w := by
  rw [lab, lab, (OCW hcol).pt_flow (W_cross hcol hw0 hw1)]
lemma lab_contDiffAt (hcol : Collar' X) {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) :
    ContDiffAt ℝ ∞ (lab hcol) w := by
  have hn := norm_OCW_pt hcol hw0 hw1
  have h1 := (OCW hcol).pt_contDiffAt (GF.Fl_contDiff X.D₂) (W_cross hcol hw0 hw1)
  have h2 := X.Ωc_contDiffAt (circ_Rg hn)
  have h3 := X.B.OC.pt_contDiffAt X.B.Fl_contDiff (circ_cross hn)
  exact h3.comp w (h2.comp w h1)
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} {X : ExitSetup q}
variable (X) in
def dΩ (w : ℂ) : ℝ := detP (fderiv ℝ (Ω q X.B.a) (eC w))
lemma dΩ_ne {w : ℂ} (hw : eC w ∈ X.O.Rg) : dΩ X w ≠ 0 :=
  Twist.detP_ne_of_injective (X.O.Ω_fderiv_injective hw)
lemma dΩ_continuousAt {w : ℂ} (hw : eC w ∈ X.O.Rg) : ContinuousAt (dΩ X) w := by
  have h1 : ContinuousAt (fderiv ℝ (Ω q X.B.a)) (eC w) :=
    ((X.O.Ω_contDiffAt hw).fderiv_right (m := 0) (by simp)).continuousAt
  exact CenterChart.detP_continuous.continuousAt.comp (h1.comp eC.continuous.continuousAt)
lemma norm_Ωc {w : ℂ} (hw : eC w ∈ X.O.Rg) : ‖X.Ωc w‖ = 1 - ρu q (eC w) / X.B.a := by
  rw [← X.O.rad_Ω hw, ExitSetup.Ωc, ← rad_eC, ContinuousLinearEquiv.apply_symm_apply]
lemma Rg_of {w : ℂ} (h1 : X.L.sdf.ρ₁ ≤ ‖w‖) (h2 : ‖w‖ < 1) : eC w ∈ X.O.Rg := by
  have h := planeNormSq_eC w
  refine ⟨?_, by rw [h]; nlinarith [norm_nonneg w]⟩
  rw [h]; nlinarith [X.hρ₁, X.L.sdf.hρ₁]
lemma Ωc_W {w : ℂ} (hw : eC w ∈ X.O.Rg) (hw1 : ‖w‖ < 1) :
    fderiv ℝ X.Ωc w ((GF.W X.D₂).X w) = (GF.χ w * dΩ X w) • X.B.V.X (X.Ωc w) := by
  have hn : 1 - X.B.η < ‖X.Ωc w‖ ∧ ‖X.Ωc w‖ < 1 := X.O.norm_Ω hw
  have hX : X.B.V.X (X.Ωc w) = Yc (Bd q X.B.a) (X.Ωc w) :=
    BdLab.X_eq X.B hn.1.le (by linarith [hn.2, X.B.hη])
  rw [GF.W_X, map_smul, X.Ωc_char hw, hX, smul_smul]
  rfl
lemma Ωc_hasFDerivAt {w : ℂ} (hw : eC w ∈ X.O.Rg) :
    HasFDerivAt X.Ωc (fderiv ℝ X.Ωc w) w :=
  ((X.Ωc_contDiffAt hw).differentiableAt (by simp)).hasFDerivAt
lemma dΩ_pos_out (hcol : Collar' X) {w : ℂ} (h1 : X.L.sdf.ρ₁ ≤ ‖w‖) (h2 : ‖w‖ < 1) :
    0 < dΩ X w := by
  by_contra hneg
  push Not at hneg
  have hlt : dΩ X w < 0 := lt_of_le_of_ne hneg (dΩ_ne (Rg_of h1 h2))
  set W := GF.W X.D₂
  set γ : ℝ → ℂ := fun t => W.Fl t w
  have hγc : Continuous γ := W.Fl_continuous_t w
  have hρ₁ := X.L.sdf.hρ₁
  have hlow : ∀ t ≥ 0, X.L.sdf.ρ₁ ≤ ‖γ t‖ := fun t ht => by
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h]; show X.L.sdf.ρ₁ ≤ ‖W.Fl 0 w‖; rw [W.Fl_zero]; exact h1
    · exact (W.stay_out hρ₁ (OCW hcol).out (s := 0) (by rw [W.Fl_zero]; exact h1) h).le
  have hup : ∀ t, ‖γ t‖ < 1 := fun t => GF.Fl_lt_one X.D₂ h2 t
  have hRg : ∀ t ≥ 0, eC (γ t) ∈ X.O.Rg := fun t ht => Rg_of (hlow t ht) (hup t)
  have hsign : ∀ t ≥ 0, dΩ X (γ t) < 0 := by
    intro t ht
    by_contra hc
    push Not at hc
    have hcont : ContinuousOn (fun s => dΩ X (γ s)) (Icc 0 t) := fun s hs =>
      (ContinuousAt.comp (g := dΩ X) (f := γ) (x := s) (dΩ_continuousAt (hRg s hs.1))
        hγc.continuousAt).continuousWithinAt
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht hcont
      (show (0 : ℝ) ∈ Icc (dΩ X (γ 0)) (dΩ X (γ t)) from ⟨by
        show dΩ X (W.Fl 0 w) ≤ 0; rw [W.Fl_zero]; exact hlt.le, hc⟩)
    exact dΩ_ne (hRg s hs.1) hs0
  set g : ℝ → ℝ := fun t => ‖X.Ωc (γ t)‖ ^ 2
  have hg : ∀ t ≥ 0, HasDerivAt g
      (2 * ip ((GF.χ (γ t) * dΩ X (γ t)) • X.B.V.X (X.Ωc (γ t))) (X.Ωc (γ t))) t := by
    intro t ht
    have h1 := (Ωc_hasFDerivAt (hRg t ht)).comp_hasDerivAt t (W.Fl_deriv w t)
    have h2 := DiskDyn.hasDerivAt_normSq_complex h1
    rw [Ωc_W (hRg t ht) (hup t)] at h2
    exact h2
  have hgneg : ∀ t ≥ 0,
      2 * ip ((GF.χ (γ t) * dΩ X (γ t)) • X.B.V.X (X.Ωc (γ t))) (X.Ωc (γ t)) < 0 := by
    intro t ht
    have hn : 1 - X.B.η < ‖X.Ωc (γ t)‖ ∧ ‖X.Ωc (γ t)‖ < 1 := X.O.norm_Ω (hRg t ht)
    have hip : X.B.c ≤ ip (X.B.V.X (X.Ωc (γ t))) (X.Ωc (γ t)) :=
      X.B.ip_ge hn.1.le (by linarith [hn.2, X.B.hη])
    have hχ := GF.χ_pos (hup t)
    have h3 : ip ((GF.χ (γ t) * dΩ X (γ t)) • X.B.V.X (X.Ωc (γ t))) (X.Ωc (γ t)) =
        (GF.χ (γ t) * dΩ X (γ t)) * ip (X.B.V.X (X.Ωc (γ t))) (X.Ωc (γ t)) := by
      simp only [ip, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    rw [h3]
    have := hsign t ht
    have : GF.χ (γ t) * dΩ X (γ t) < 0 := mul_neg_of_pos_of_neg hχ this
    nlinarith [X.B.hc]
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        exact (hg t (le_of_lt ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hg t (le_of_lt ht)).deriv]
    exact (hgneg t (le_of_lt ht)).le
  have hw0 : 1 - X.B.η < ‖X.Ωc w‖ ∧ ‖X.Ωc w‖ < 1 := X.O.norm_Ω (Rg_of h1 h2)
  set δ' := 1 - ‖X.Ωc w‖
  have hδ' : 0 < δ' := by linarith [hw0.2]
  obtain ⟨M, hM, hNb⟩ := exists_N_bound RS
  set r := max ((‖w‖ + 1) / 2) (1 - X.B.a * δ' / (8 * M))
  have hpos8 : 0 < X.B.a * δ' / (8 * M) := by have := X.B.ha; positivity
  have hr1 : r < 1 := max_lt (by linarith) (by linarith)
  have hwr : ‖w‖ < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set An : Set ℂ := {y | ‖w‖ ≤ ‖y‖ ∧ ‖y‖ ≤ r}
  have hAn : IsCompact An := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) ?_
    exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r)).subset fun y hy => by
      rw [mem_closedBall, dist_zero_right]; exact hy.2
  have hgc' : Continuous (fun y => ip (W.X y) y) :=
    ip_continuous.comp (W.lip.continuous.prodMk continuous_id)
  obtain ⟨y₀, hy₀, hmin⟩ := hAn.exists_isMinOn ⟨w, le_rfl, hwr.le⟩ hgc'.continuousOn
  have hc : 0 < ip (W.X y₀) y₀ := ip_W_pos hcol (h1.trans hy₀.1) (lt_of_le_of_lt hy₀.2 hr1)
  obtain ⟨T, hT0, hTr, -⟩ := LField.reach (V := W) (lt_of_lt_of_le hρ₁ h1) hwr hc
    (fun y hy1 hy2 => isMinOn_iff.1 hmin y ⟨hy1, hy2⟩) le_rfl hwr.le
  have hgT := hanti (Set.mem_Ici.2 (le_refl (0:ℝ))) (Set.mem_Ici.2 hT0) hT0
  simp only [g, γ, W.Fl_zero] at hgT
  have hRT := hRg T hT0
  have hvc : planeNormSq (eC (W.Fl T w)) ∈ Icc (1 - RS.δ) 1 := by
    rw [planeNormSq_eC]; constructor
    · have := hRT.1; rw [planeNormSq_eC] at this; linarith [X.O.hδΩS]
    · nlinarith [hup T, norm_nonneg (W.Fl T w)]
  have hρu := ρu_le q hvc
  have hN := hNb _ hvc
  rw [planeNormSq_eC, show ‖W.Fl T w‖ = r from hTr] at hN
  have hsmall : ρu q (eC (W.Fl T w)) < X.B.a * δ' := by
    have h4 : 1 - r ≤ X.B.a * δ' / (8 * M) := by
      have := le_max_right ((‖w‖ + 1) / 2) (1 - X.B.a * δ' / (8 * M)); linarith
    have h5 : (1 - r ^ 2) * M ≤ X.B.a * δ' / 4 := by
      have h6 : 1 - r ^ 2 ≤ 2 * (X.B.a * δ' / (8 * M)) := by
        have : 0 < r := lt_trans (lt_of_lt_of_le hρ₁ h1) hwr
        nlinarith
      have h7 : 2 * (X.B.a * δ' / (8 * M)) * M = X.B.a * δ' / 4 := by field_simp; ring
      nlinarith
    have := X.B.ha
    nlinarith
  have hnT := norm_Ωc hRT
  have hbig : ‖X.Ωc w‖ < ‖X.Ωc (W.Fl T w)‖ := by
    rw [hnT]
    have := X.B.ha
    have : ρu q (eC (W.Fl T w)) / X.B.a < δ' := by rw [div_lt_iff₀ X.B.ha]; linarith
    linarith
  have h0 := norm_nonneg (X.Ωc w)
  nlinarith
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} {X : ExitSetup q}
lemma dΩ_pos (hcol : Collar' X) {w : ℂ} (hw : eC w ∈ X.O.Rg) : 0 < dΩ X w := by
  have hnw : planeNormSq (eC w) = ‖w‖ ^ 2 := planeNormSq_eC w
  have hw1 : ‖w‖ < 1 := by have := hw.2; rw [hnw] at this; nlinarith [norm_nonneg w]
  rcases le_or_gt X.L.sdf.ρ₁ ‖w‖ with h | h
  · exact dΩ_pos_out hcol h hw1
  · have hδ := X.O.hδΩ
    have hδ1 : X.O.δΩ < 1 := lt_of_le_of_lt X.O.hδΩS RS.hδ1
    have hwpos : 0 < ‖w‖ := by
      have h0 := hw.1; rw [hnw] at h0
      have hsq : 0 < ‖w‖ ^ 2 := by linarith
      by_contra hc; push Not at hc
      have h00 : ‖w‖ = 0 := le_antisymm hc (norm_nonneg w)
      rw [h00] at hsq; norm_num at hsq
    set k : ℝ → ℝ := fun s => (1 - s) + s * (X.L.sdf.ρ₁ / ‖w‖)
    set p : ℝ → ℂ := fun s => (k s : ℂ) * w
    have hk : ∀ s ∈ Icc (0 : ℝ) 1, ‖p s‖ = (1 - s) * ‖w‖ + s * X.L.sdf.ρ₁ := fun s hs => by
      have hk0 : 0 ≤ k s := by
        have : 0 ≤ s * (X.L.sdf.ρ₁ / ‖w‖) := mul_nonneg hs.1 (by positivity [X.L.sdf.hρ₁])
        linarith [hs.2]
      simp only [p, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0, k]
      field_simp
    have hRgp : ∀ s ∈ Icc (0 : ℝ) 1, eC (p s) ∈ X.O.Rg := fun s hs => by
      have h1 : ‖w‖ ≤ ‖p s‖ := by rw [hk s hs]; nlinarith [hs.1, hs.2]
      have h2 : ‖p s‖ ≤ X.L.sdf.ρ₁ := by rw [hk s hs]; nlinarith [hs.1, hs.2]
      have hρ1 := ρ₁_lt_one (X := X)
      refine ⟨?_, ?_⟩
      · rw [planeNormSq_eC]; have := hw.1; rw [hnw] at this; nlinarith [norm_nonneg w]
      · rw [planeNormSq_eC]; nlinarith [norm_nonneg (p s)]
    have hpc : Continuous p := by
      have : Continuous k := by fun_prop
      exact (Complex.continuous_ofReal.comp this).mul continuous_const
    have hp0 : p 0 = w := by simp [p, k]
    have hp1 : ‖p 1‖ = X.L.sdf.ρ₁ := by rw [hk 1 ⟨zero_le_one, le_rfl⟩]; ring
    have hpos1 : 0 < dΩ X (p 1) := dΩ_pos_out hcol hp1.ge (by rw [hp1]; exact ρ₁_lt_one)
    by_contra hneg
    push Not at hneg
    have hlt : dΩ X w < 0 := lt_of_le_of_ne hneg (dΩ_ne hw)
    have hcont : ContinuousOn (fun s => dΩ X (p s)) (Icc 0 1) := fun s hs =>
      (ContinuousAt.comp (g := dΩ X) (f := p) (x := s) (dΩ_continuousAt (hRgp s hs))
        hpc.continuousAt).continuousWithinAt
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc zero_le_one hcont
      (show (0 : ℝ) ∈ Icc (dΩ X (p 0)) (dΩ X (p 1)) from ⟨by rw [hp0]; exact hlt.le, hpos1.le⟩)
    exact dΩ_ne (hRgp s hs) hs0
lemma lab_collar (hcol : Collar' X) {u : ℂ} (h1 : X.L.sdf.ρ₁ ≤ ‖u‖) (h2 : ‖u‖ < 1) :
    lab hcol u = X.B.OC.pt (X.Ωc u) := by
  set W := GF.W X.D₂
  have hρ₁ := X.L.sdf.hρ₁
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
  have hcr := W_cross hcol hu0 h2
  set τ := (OCW hcol).time u
  set z₀ := (OCW hcol).pt u
  have hz₀ : ‖z₀‖ = X.L.sdf.ρ₁ := (OCW hcol).norm_pt hcr
  have hτ : τ ≤ 0 := by
    by_contra hc; push Not at hc
    have := W.stay_out hρ₁ (OCW hcol).out (s := 0) (by rw [W.Fl_zero]; exact h1) hc
    have h' : ‖W.Fl τ u‖ = X.L.sdf.ρ₁ := (OCW hcol).time_spec hcr
    linarith
  have hT0 : 0 ≤ -τ := by linarith
  have hback : W.Fl (-τ) z₀ = u := by
    show W.Fl (-τ) (W.Fl τ u) = u
    rw [← W.Fl_add, add_neg_cancel, W.Fl_zero]
  have hseg : ∀ t ∈ Icc 0 (-τ), X.L.sdf.ρ₁ ≤ ‖W.Fl t z₀‖ ∧ ‖W.Fl t z₀‖ < 1 := fun t ht => by
    refine ⟨?_, GF.Fl_lt_one X.D₂ (by rw [hz₀]; exact ρ₁_lt_one) t⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, W.Fl_zero, hz₀]
    · exact (W.stay_out hρ₁ (OCW hcol).out (s := 0) (by rw [W.Fl_zero, hz₀]) h).le
  have hRg : ∀ t ∈ Icc 0 (-τ), eC (W.Fl t z₀) ∈ X.O.Rg := fun t ht =>
    Rg_of (hseg t ht).1 (hseg t ht).2
  have hcorr := LField.orbit_corr (V := W) (W := X.B.V) (Ω := X.Ωc)
    (h := fun y => GF.χ y * dΩ X y) (z₀ := z₀) hT0
    (fun t ht => Ωc_hasFDerivAt (hRg t ht))
    (fun t ht => Ωc_W (hRg t ht) (hseg t ht).2)
    (fun t ht => by
      have h1 : ContinuousAt (fun t => GF.χ (W.Fl t z₀)) t :=
        GF.χ_contDiff.continuous.continuousAt.comp (W.Fl_continuous_t z₀).continuousAt
      have h2 : ContinuousAt (fun t => dΩ X (W.Fl t z₀)) t :=
        ContinuousAt.comp (g := dΩ X) (f := fun t => W.Fl t z₀) (x := t)
          (dΩ_continuousAt (hRg t ht)) (W.Fl_continuous_t z₀).continuousAt
      exact (h1.mul h2).continuousWithinAt)
  have h := hcorr (-τ) ⟨hT0, le_rfl⟩
  rw [hback] at h
  rw [lab, h, X.B.OC.pt_flow (circ_cross hz₀)]
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} {X : ExitSetup q}
variable (X) in
def κ (w : ℂ) : ℝ := GF.χ w * (-(1 / 2) * detP (fderiv ℝ X.L.cc.φ (eC w)))
lemma κ_pos {w : ℂ} (hw : eC w ∈ X.L.cc.Wn) (hw1 : ‖w‖ < 1) : 0 < κ X w := by
  have := hw.2
  exact mul_pos (GF.χ_pos hw1) (by linarith)
lemma ψ_hasFDerivAt' {w : ℂ} (hw : eC w ∈ X.L.cc.W) :
    HasFDerivAt X.L.cc.ψ (fderiv ℝ X.L.cc.ψ w) w :=
  ((X.L.cc.ψ_contDiffAt hw).differentiableAt (by simp)).hasFDerivAt
lemma ψ_W {w : ℂ} (hw : eC w ∈ X.L.cc.W) :
    fderiv ℝ X.L.cc.ψ w ((GF.W X.D₂).X w) = (κ X w : ℂ) * X.L.cc.ψ w := by
  rw [(X.L.cc.ψ_hasFDerivAt hw).fderiv, GF.W_X, map_smul]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have h := X.L.cc.ψ_char hw
  simp only [ContinuousLinearEquiv.coe_coe] at h
  rw [h, κ, Complex.real_smul]
  push_cast; ring
lemma r₁_lt_ρ₁ : X.L.r₁ < X.L.sdf.ρ₁ := lt_of_le_of_lt X.L.hr₁S X.L.r₀_lt_ρ₁
lemma ψ_eq_Θ (hcol : Collar' X) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (he : ∀ ϑ : ℝ, X.e ϑ = Complex.exp (s * ϑ * Complex.I))
    {u : ℂ} (hu0 : u ≠ 0) (hu : ‖u‖ < X.L.r₁) :
    X.L.cc.ψ u = (‖X.L.cc.ψ u‖ : ℂ) * Θ hcol s u := by
  have hr := r₁_lt_ρ₁ (X := X)
  set V := X.L.V
  obtain ⟨θ, t, ht⟩ := X.L.exists_st hu0 (by linarith)
  have hcrst : ∃ t', ‖V.Fl t' (X.L.st θ)‖ = X.L.SB.R :=
    X.L.outer_cross (X.L.st_ne θ) (X.L.st_norm_le θ)
  have hΘ : Θ hcol s u = Complex.exp (θ * Complex.I) := by
    rw [Θ, lab, OCW_pt_in hcol hu0 (by linarith), ← ht, X.L.SB.exitPt_flow hcrst t]
    show gi s (X.e θ) = _
    rw [he, gi_exp hs]
  have hstn : ‖X.L.st θ‖ < X.L.r₁ := by linarith [X.L.norm_st θ, X.L.hrl₁, X.L.hr₁]
  obtain ⟨k, hk, hψ⟩ : ∃ k : ℝ, 0 < k ∧ X.L.cc.ψ u = (k : ℂ) * Complex.exp (θ * Complex.I) := by
    rcases le_or_gt 0 t with ht0 | ht0
    · obtain ⟨l, hl, hle⟩ := X.L.ray_inner ht0
        (X.L.stays_inner ht0 hstn (by rw [ht]; exact hu))
      rw [ht, V.Fl_zero, X.L.ψ_st] at hle
      refine ⟨l * X.L.s₀, by have := X.L.hs₀; positivity, ?_⟩
      rw [hle]; push_cast; ring
    · have hback : V.Fl (-t) u = X.L.st θ := by
        rw [← ht, ← V.Fl_add, add_neg_cancel, V.Fl_zero]
      obtain ⟨l, hl, hle⟩ := X.L.ray_inner (show 0 ≤ -t by linarith)
        (X.L.stays_inner (show 0 ≤ -t by linarith) hu (by rw [hback]; exact hstn))
      rw [hback, V.Fl_zero, X.L.ψ_st] at hle
      have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by linarith)
      refine ⟨l⁻¹ * X.L.s₀, by have := X.L.hs₀; have : 0 < l := by linarith
                               positivity, ?_⟩
      have : X.L.cc.ψ u = (l : ℂ)⁻¹ * ((X.L.s₀ : ℂ) * Complex.exp (θ * Complex.I)) := by
        rw [hle]; field_simp
      rw [this]; push_cast; ring
  rw [hΘ, hψ, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hk, mul_one]
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} {X : ExitSetup q}
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
lemma cut_antitone {a b : ℝ} (hab : a < b) : Antitone (cut a b) := by
  intro x y hxy
  unfold cut
  apply Real.smoothTransition.monotone
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)
lemma cut_hasDerivAt (a b σ : ℝ) : HasDerivAt (cut a b) (deriv (cut a b) σ) σ :=
  (((cut_contDiff a b).differentiable (by simp)) σ).hasDerivAt
lemma cut_deriv_nonpos {a b : ℝ} (hab : a < b) (σ : ℝ) : deriv (cut a b) σ ≤ 0 :=
  (cut_antitone hab).deriv_nonpos
lemma cut_deriv_zero {a b : ℝ} (hab : a < b) {σ : ℝ} (h : σ < a ∨ b < σ) :
    deriv (cut a b) σ = 0 := by
  rcases h with h | h
  · have hev : cut a b =ᶠ[𝓝 σ] fun _ => 1 := by
      filter_upwards [gt_mem_nhds h] with x hx using cut_one hab hx.le
    rw [hev.deriv_eq]; simp
  · have hev : cut a b =ᶠ[𝓝 σ] fun _ => 0 := by
      filter_upwards [lt_mem_nhds h] with x hx using cut_zero hab hx.le
    rw [hev.deriv_eq]; simp
lemma glue {β F₁ F₂ : ℝ → ℝ} {β' F₁' F₂' : ℝ} (hβ : HasDerivAt β β' 0)
    (h₁ : HasDerivAt F₁ F₁' 0) (h₂ : HasDerivAt F₂ F₂' 0) (hβ0 : 0 ≤ β 0) (hβ1 : β 0 ≤ 1)
    (hβ' : 0 ≤ β') (hord : β' ≠ 0 → F₁ 0 ≤ F₂ 0) (hF₁ : 0 < F₁') (hF₂ : 0 < F₂') :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => (1 - β t) * F₁ t + β t * F₂ t) d 0 := by
  have h1 : HasDerivAt (fun t => 1 - β t) (0 - β') 0 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hβ
  have h := (h1.mul h₁).add (hβ.mul h₂)
  refine ⟨(1 - β 0) * F₁' + β 0 * F₂' + β' * (F₂ 0 - F₁ 0), ?_, h.congr_deriv (by ring)⟩
  have hterm : 0 ≤ β' * (F₂ 0 - F₁ 0) := by
    by_cases hb : β' = 0
    · rw [hb, zero_mul]
    · exact mul_nonneg hβ' (by linarith [hord hb])
  have hconv : 0 < (1 - β 0) * F₁' + β 0 * F₂' := by
    rcases eq_or_lt_of_le hβ1 with h1 | h1
    · rw [h1]; simp; exact hF₂
    · have : 0 < (1 - β 0) * F₁' := mul_pos (by linarith) hF₁
      have : 0 ≤ β 0 * F₂' := mul_nonneg hβ0 hF₂.le
      linarith
  nlinarith
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} {X : ExitSetup q} {hcol : Collar' X} (LC : LyapConst hcol)
namespace LyapConst
lemma hrA4 : LC.rA ^ 2 / 4 < LC.rA ^ 2 := by have := LC.hrA; nlinarith
lemma hρab2 : LC.ρa ^ 2 < LC.ρb ^ 2 := by
  have := LC.hρa; have := LC.hab; have := X.L.sdf.hρ₁; nlinarith
lemma βC_zero {u : ℂ} (h : ‖u‖ < LC.ρa) : LC.βC u = 0 := by
  rw [βC, cut_one LC.hρab2 (by nlinarith [norm_nonneg u])]; ring
lemma βA_zero {u : ℂ} (h : X.L.rl < ‖u‖) : LC.βA u = 0 := by
  rw [βA]
  split_ifs with h1
  · apply cut_zero LC.hrA4
    have hl := X.L.hlow u h.le h1.le
    have hm := LC.hrAm
    have hr := LC.hrA
    simp only [aψ]
    nlinarith [norm_nonneg (X.L.cc.ψ u)]
  · rfl
lemma rl_lt_r₁ : X.L.rl < X.L.r₁ := by linarith [X.L.hrl₁, X.L.hr₁, X.L.hrl]
lemma Fh_eq_A {u : ℂ} (h : ‖u‖ < X.L.r₁) :
    LC.Fh =ᶠ[𝓝 u] fun v => cut (LC.rA ^ 2 / 4) (LC.rA ^ 2) (aψ X v) * FA X v +
      (1 - cut (LC.rA ^ 2 / 4) (LC.rA ^ 2) (aψ X v)) * LC.FB v := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with v hv
  have hv' : ‖v‖ < LC.ρa := by linarith [r₁_lt_ρ₁ (X := X), LC.hρa]
  simp only [Fh, LC.βC_zero hv', βA, if_pos (show ‖v‖ < X.L.r₁ from hv)]
  ring
lemma Fh_eq_B {u : ℂ} (h1 : X.L.rl < ‖u‖) (h2 : ‖u‖ < LC.ρa) : LC.Fh =ᶠ[𝓝 u] LC.FB := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1,
    (isOpen_lt continuous_norm continuous_const).mem_nhds h2] with v hv1 hv2
  simp only [Fh, LC.βC_zero hv2, LC.βA_zero hv1]
  ring
lemma Fh_eq_C {u : ℂ} (h1 : X.L.sdf.ρ₁ < ‖u‖) :
    LC.Fh =ᶠ[𝓝 u] fun v => (1 - LC.βC v) * LC.FB v + LC.βC v * FC X v := by
  have hrl : X.L.rl < X.L.sdf.ρ₁ := lt_trans rl_lt_r₁ r₁_lt_ρ₁
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_trans hrl h1)]
    with v hv
  simp only [Fh, LC.βA_zero hv]
  ring
end LyapConst
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} {X : ExitSetup q} {hcol : Collar' X} (LC : LyapConst hcol)
namespace LyapConst
local notation "WW" => GF.W X.D₂
lemma time_flow {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) (t : ℝ) :
    (OCW hcol).time ((WW).Fl t u) = (OCW hcol).time u - t := by
  apply (OCW hcol).time_eq
  rw [← (WW).Fl_add, show t + ((OCW hcol).time u - t) = (OCW hcol).time u by ring]
  exact (OCW hcol).time_spec (W_cross hcol hu0 hu1)
lemma FB_flow {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    HasDerivAt (fun t => LC.FB ((WW).Fl t u)) LC.c₀ 0 := by
  have e : (fun t => LC.FB ((WW).Fl t u)) = fun t => LC.FB u + LC.c₀ * t := by
    funext t; simp only [FB, time_flow hu0 hu1]; ring
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul LC.c₀).const_add (LC.FB u)
lemma ψ_ne {u : ℂ} (hu0 : u ≠ 0) (hu : eC u ∈ X.L.cc.W) : X.L.cc.ψ u ≠ 0 := by
  intro h
  have h1 : X.L.cc.φ (eC u) = X.L.cc.φ 0 := by
    rw [X.L.cc.φ0]
    have := congrArg eC h
    rwa [CenterChart.ψ, ContinuousLinearEquiv.apply_symm_apply, map_zero] at this
  have := X.L.cc.inj hu X.L.cc.zero_mem h1
  exact hu0 (eC.injective (this.trans (map_zero eC).symm))
lemma ψ_flow {u : ℂ} (hu : eC u ∈ X.L.cc.W) :
    HasDerivAt (fun t => X.L.cc.ψ ((WW).Fl t u)) ((κ X u : ℂ) * X.L.cc.ψ u) 0 := by
  have hψ0 : HasFDerivAt X.L.cc.ψ (fderiv ℝ X.L.cc.ψ u) ((WW).Fl 0 u) := by
    rw [(WW).Fl_zero]; exact ψ_hasFDerivAt' hu
  have h1 := hψ0.comp_hasDerivAt (0 : ℝ) ((WW).Fl_deriv u 0)
  rw [(WW).Fl_zero, ψ_W hu] at h1
  exact h1
lemma aψ_flow {u : ℂ} (hu : eC u ∈ X.L.cc.W) :
    HasDerivAt (fun t => aψ X ((WW).Fl t u)) (2 * κ X u * aψ X u) 0 := by
  have h2 := DiskDyn.hasDerivAt_normSq_complex (ψ_flow hu)
  beta_reduce at h2
  rw [(WW).Fl_zero] at h2
  refine h2.congr_deriv ?_
  simp only [aψ, ip, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
lemma nsq_flow (u : ℂ) :
    HasDerivAt (fun t => ‖(WW).Fl t u‖ ^ 2) (2 * ip ((WW).X u) u) 0 := by
  have := (WW).nsq_deriv u 0
  rwa [(WW).Fl_zero] at this
lemma ρu_flow (hc : Collar' X) {u : ℂ} (h1 : X.L.sdf.ρ₁ ≤ ‖u‖) (h2 : ‖u‖ < 1) :
    ∃ r', r' < 0 ∧ HasDerivAt (fun t => ρu q (eC ((WW).Fl t u))) r' 0 := by
  have hRg := Rg_of h1 h2
  have hIoo : planeNormSq (eC u) ∈ Ioo (1 - RS.δ) 1 :=
    ⟨lt_of_le_of_lt (by linarith [X.O.hδΩS]) hRg.1, hRg.2⟩
  have hρ := ((ρu_contDiffAt q hIoo).differentiableAt (by simp)).hasFDerivAt
  have hρ0 : HasFDerivAt (fun w : ℂ => ρu q (eC w)) ((fderiv ℝ (ρu q) (eC u)).comp
      (eC : ℂ →L[ℝ] Plane)) ((WW).Fl 0 u) := by
    rw [(WW).Fl_zero]; exact hρ.comp u eC.hasFDerivAt
  set r' := ((fderiv ℝ (ρu q) (eC u)).comp (eC : ℂ →L[ℝ] Plane)) ((WW).X u)
  have hR : HasDerivAt (fun t => ρu q (eC ((WW).Fl t u))) r' 0 := by
    have := hρ0.comp_hasDerivAt (0 : ℝ) ((WW).Fl_deriv u 0)
    rw [(WW).Fl_zero] at this
    exact this
  refine ⟨r', ?_, hR⟩
  have hΩ0 : HasFDerivAt X.Ωc (fderiv ℝ X.Ωc u) ((WW).Fl 0 u) := by
    rw [(WW).Fl_zero]; exact Ωc_hasFDerivAt hRg
  have hΩf : HasDerivAt (fun t => X.Ωc ((WW).Fl t u))
      ((GF.χ u * dΩ X u) • X.B.V.X (X.Ωc u)) 0 := by
    have := hΩ0.comp_hasDerivAt (0 : ℝ) ((WW).Fl_deriv u 0)
    rw [(WW).Fl_zero, Ωc_W hRg h2] at this
    exact this
  have hG := DiskDyn.hasDerivAt_normSq_complex hΩf
  beta_reduce at hG
  rw [(WW).Fl_zero] at hG
  have hev : (fun t => ‖X.Ωc ((WW).Fl t u)‖ ^ 2) =ᶠ[𝓝 0]
      fun t => (1 - ρu q (eC ((WW).Fl t u)) / X.B.a) ^ 2 := by
    have hcont : ContinuousAt (fun t => (WW).Fl t u) 0 := ((WW).Fl_continuous_t u).continuousAt
    have hop : IsOpen {w : ℂ | eC w ∈ X.O.Rg} := X.O.Rg_open.preimage eC.continuous
    have hmem : {w : ℂ | eC w ∈ X.O.Rg} ∈ 𝓝 ((WW).Fl 0 u) := by
      rw [(WW).Fl_zero]; exact hop.mem_nhds hRg
    filter_upwards [hcont.preimage_mem_nhds hmem] with t ht
    rw [norm_Ωc ht]
  have hH : HasDerivAt (fun t => (1 - ρu q (eC ((WW).Fl t u)) / X.B.a) ^ 2)
      (2 * (1 - ρu q (eC u) / X.B.a) * (-(r' / X.B.a))) 0 := by
    have h3 : HasDerivAt (fun t => 1 - ρu q (eC ((WW).Fl t u)) / X.B.a) (0 - r' / X.B.a) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hR.div_const X.B.a)
    have h4 := h3.pow 2
    beta_reduce at h4
    rw [(WW).Fl_zero] at h4
    exact h4.congr_deriv (by norm_num)
  have heq := (hG.congr_of_eventuallyEq hev.symm).unique hH
  have hip : X.B.c ≤ ip (X.B.V.X (X.Ωc u)) (X.Ωc u) := by
    have hn : 1 - X.B.η < ‖X.Ωc u‖ ∧ ‖X.Ωc u‖ < 1 := X.O.norm_Ω hRg
    exact X.B.ip_ge hn.1.le (by linarith [hn.2, X.B.hη])
  have hpos : 0 < 2 * ip ((GF.χ u * dΩ X u) • X.B.V.X (X.Ωc u)) (X.Ωc u) := by
    have h3 : ip ((GF.χ u * dΩ X u) • X.B.V.X (X.Ωc u)) (X.Ωc u) =
        (GF.χ u * dΩ X u) * ip (X.B.V.X (X.Ωc u)) (X.Ωc u) := by
      simp only [ip, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    rw [h3]
    have := mul_pos (GF.χ_pos h2) (dΩ_pos hc hRg)
    have := X.B.hc
    nlinarith
  have hcoef := X.O.coef_pos hRg
  have ha := X.B.ha
  rw [heq] at hpos
  have : 0 < -(r' / X.B.a) := by
    by_contra hc'; push Not at hc'; nlinarith
  have : r' / X.B.a < 0 := by linarith
  exact (div_neg_iff.1 this).elim (fun h => absurd h.2 (not_lt.2 ha.le)) (fun h => h.1)
lemma FC_flow (hc : Collar' X) {u : ℂ} (h1 : X.L.sdf.ρ₁ ≤ ‖u‖) (h2 : ‖u‖ < 1) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => FC X ((WW).Fl t u)) d 0 := by
  obtain ⟨r', hr', hR⟩ := ρu_flow hc h1 h2
  have hRg := Rg_of h1 h2
  set ρ := ρu q (eC u)
  have hρpos := X.O.ρu_pos hRg
  have ha := X.B.ha
  have hz := (X.O.zone (eC u) hRg.1 hRg.2.le).2
  have hlt : ρ / X.B.a < 1 := by
    rw [div_lt_one ha]; nlinarith [X.B.hη2, X.B.hη]
  have harg : 0 < 1 - (ρ / X.B.a) ^ 2 := by
    have : 0 ≤ ρ / X.B.a := div_nonneg hρpos.le ha.le
    nlinarith
  have hg : HasDerivAt (fun t => 1 - (ρu q (eC ((WW).Fl t u)) / X.B.a) ^ 2)
      (-(2 * (ρ / X.B.a) * (r' / X.B.a))) 0 := by
    have h4 := (hR.div_const X.B.a).pow 2
    beta_reduce at h4
    rw [(WW).Fl_zero] at h4
    have h5 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h4
    exact h5.congr_deriv (by simp only [ρ]; norm_num)
  have hg0 : (fun t => 1 - (ρu q (eC ((WW).Fl t u)) / X.B.a) ^ 2) 0 ≠ 0 := by
    beta_reduce; rw [(WW).Fl_zero]; exact harg.ne'
  have h3 := (hg.log hg0).div_const 2
  beta_reduce at h3
  rw [(WW).Fl_zero] at h3
  refine ⟨_, ?_, h3⟩
  have : r' / X.B.a < 0 := div_neg_of_neg_of_pos hr' ha
  have : 0 < ρ / X.B.a := div_pos hρpos ha
  have hnum : 0 < -(2 * (ρ / X.B.a) * (r' / X.B.a)) := by nlinarith
  exact div_pos (div_pos hnum harg) two_pos
end LyapConst
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} {X : ExitSetup q} {hcol : Collar' X} (LC : LyapConst hcol)
namespace LyapConst
local notation "WW" => GF.W X.D₂
lemma ev_flow {F G : ℂ → ℝ} {u : ℂ} (h : F =ᶠ[𝓝 u] G) :
    (fun t => F ((WW).Fl t u)) =ᶠ[𝓝 0] fun t => G ((WW).Fl t u) := by
  have ht : Tendsto (fun t => (WW).Fl t u) (𝓝 0) (𝓝 u) := by
    have := ((WW).Fl_continuous_t u).tendsto 0
    rwa [(WW).Fl_zero] at this
  exact ht.eventually h
lemma cut_flow {a b : ℝ} {g : ℂ → ℝ} {u : ℂ} {g' : ℝ}
    (hg : HasDerivAt (fun t => g ((WW).Fl t u)) g' 0) :
    HasDerivAt (fun t => cut a b (g ((WW).Fl t u))) (deriv (cut a b) (g u) * g') 0 := by
  have h := (cut_hasDerivAt a b (g ((WW).Fl 0 u))).comp (0 : ℝ) hg
  rw [(WW).Fl_zero] at h
  exact h
lemma cut_mem {a b : ℝ} (hab : a < b) {σ : ℝ} (h : deriv (cut a b) σ ≠ 0) : a ≤ σ ∧ σ ≤ b := by
  by_contra hc
  rw [not_and_or, not_le, not_le] at hc
  exact h (cut_deriv_zero hab hc)
theorem Fh_flow {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => LC.Fh ((WW).Fl t u)) d 0 := by
  have hrl := rl_lt_r₁ (X := X)
  have hr₁ρ := r₁_lt_ρ₁ (X := X)
  have hρa := LC.hρa
  rcases lt_or_ge ‖u‖ X.L.r₁ with hA | hA
  · -- the centre zone
    have hW : eC u ∈ X.L.cc.Wn := X.L.hr₁W u hA.le
    have ha0 : aψ X u ≠ 0 := by
      simp only [aψ]; exact pow_ne_zero _ (norm_ne_zero_iff.2 (ψ_ne hu0 hW.1))
    have hκ := κ_pos hW hu1
    have hap := aψ_flow (X := X) hW.1
    have hcut := cut_flow (a := LC.rA ^ 2 / 4) (b := LC.rA ^ 2) hap
    have hβ : HasDerivAt (fun t => 1 - cut (LC.rA ^ 2 / 4) (LC.rA ^ 2) (aψ X ((WW).Fl t u)))
        (0 - deriv (cut (LC.rA ^ 2 / 4) (LC.rA ^ 2)) (aψ X u) * (2 * κ X u * aψ X u)) 0 :=
      (hasDerivAt_const _ _).sub hcut
    have hF₁ : HasDerivAt (fun t => FA X ((WW).Fl t u)) (κ X u) 0 := by
      have h := (hap.log (by rw [(WW).Fl_zero]; exact ha0)).div_const 2
      rw [(WW).Fl_zero] at h
      exact h.congr_deriv (by field_simp)
    obtain ⟨d, hd, hdd⟩ := glue hβ hF₁ (LC.FB_flow hu0 hu1)
      (by simp only [(WW).Fl_zero]; linarith [cut_le_one (LC.rA ^ 2 / 4) (LC.rA ^ 2) (aψ X u)])
      (by simp only [(WW).Fl_zero]; linarith [cut_nonneg (LC.rA ^ 2 / 4) (LC.rA ^ 2) (aψ X u)])
      (by
        have h1 := cut_deriv_nonpos LC.hrA4 (aψ X u)
        have h2 : 0 ≤ 2 * κ X u * aψ X u := by
          have : 0 ≤ aψ X u := by simp only [aψ]; positivity
          positivity
        nlinarith)
      (fun hne => by
        have hne' : deriv (cut (LC.rA ^ 2 / 4) (LC.rA ^ 2)) (aψ X u) ≠ 0 := by
          intro h0; apply hne; rw [h0]; ring
        obtain ⟨h1, h2⟩ := cut_mem LC.hrA4 hne'
        simp only [(WW).Fl_zero]
        exact LC.ineqA u hu0 hA.le h1 h2)
      hκ LC.hc₀
    refine ⟨d, hd, hdd.congr_of_eventuallyEq ?_⟩
    filter_upwards [ev_flow (LC.Fh_eq_A hA)] with t ht
    rw [ht]; ring
  · rcases lt_or_ge ‖u‖ LC.ρa with hB | hB
    · -- the middle zone
      refine ⟨LC.c₀, LC.hc₀, (LC.FB_flow hu0 hu1).congr_of_eventuallyEq ?_⟩
      exact ev_flow (LC.Fh_eq_B (lt_of_lt_of_le hrl hA) hB)
    · -- the collar zone
      have hu1' : X.L.sdf.ρ₁ ≤ ‖u‖ := by linarith
      have hip := ip_W_pos hcol hu1' hu1
      have hcut := cut_flow (a := LC.ρa ^ 2) (b := LC.ρb ^ 2) (g := fun v => ‖v‖ ^ 2)
        (nsq_flow (X := X) u)
      have hβ : HasDerivAt (fun t => LC.βC ((WW).Fl t u))
          (0 - deriv (cut (LC.ρa ^ 2) (LC.ρb ^ 2)) (‖u‖ ^ 2) * (2 * ip ((WW).X u) u)) 0 :=
        (hasDerivAt_const _ _).sub hcut
      obtain ⟨dC, hdC, hFC⟩ := FC_flow hcol hu1' hu1
      obtain ⟨d, hd, hdd⟩ := glue hβ (LC.FB_flow hu0 hu1) hFC
        (by simp only [(WW).Fl_zero, βC]
            linarith [cut_le_one (LC.ρa ^ 2) (LC.ρb ^ 2) (‖u‖ ^ 2)])
        (by simp only [(WW).Fl_zero, βC]
            linarith [cut_nonneg (LC.ρa ^ 2) (LC.ρb ^ 2) (‖u‖ ^ 2)])
        (by
          have h1 := cut_deriv_nonpos LC.hρab2 (‖u‖ ^ 2)
          nlinarith)
        (fun hne => by
          have hne' : deriv (cut (LC.ρa ^ 2) (LC.ρb ^ 2)) (‖u‖ ^ 2) ≠ 0 := by
            intro h0; apply hne; rw [h0]; ring
          obtain ⟨h1, h2⟩ := cut_mem LC.hρab2 hne'
          simp only [(WW).Fl_zero]
          exact LC.ineqC u h1 h2)
        LC.hc₀ hdC
      exact ⟨d, hd, hdd.congr_of_eventuallyEq (ev_flow (LC.Fh_eq_C (by linarith)))⟩
theorem Fh_contDiffAt {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) : ContDiffAt ℝ ∞ LC.Fh u := by
  have hrl := rl_lt_r₁ (X := X)
  have hr₁ρ := r₁_lt_ρ₁ (X := X)
  have hρa := LC.hρa
  have hτ : ContDiffAt ℝ ∞ LC.FB u :=
    contDiffAt_const.sub (contDiffAt_const.mul
      ((OCW hcol).time_contDiffAt (GF.Fl_contDiff X.D₂) (W_cross hcol hu0 hu1)))
  rcases lt_or_ge ‖u‖ X.L.r₁ with hA | hA
  · have hW : eC u ∈ X.L.cc.Wn := X.L.hr₁W u hA.le
    have ha0 : aψ X u ≠ 0 := by
      simp only [aψ]; exact pow_ne_zero _ (norm_ne_zero_iff.2 (ψ_ne hu0 hW.1))
    have hap : ContDiffAt ℝ ∞ (aψ X) u :=
      (contDiff_norm_sq ℝ).contDiffAt.comp u (X.L.cc.ψ_contDiffAt hW.1)
    have hFA : ContDiffAt ℝ ∞ (FA X) u := (hap.log ha0).div_const 2
    have hcut : ContDiffAt ℝ ∞ (fun v => cut (LC.rA ^ 2 / 4) (LC.rA ^ 2) (aψ X v)) u :=
      (cut_contDiff _ _).contDiffAt.comp u hap
    refine ContDiffAt.congr_of_eventuallyEq ?_ (LC.Fh_eq_A hA)
    exact (hcut.mul hFA).add ((contDiffAt_const.sub hcut).mul hτ)
  · rcases lt_or_ge ‖u‖ LC.ρa with hB | hB
    · exact hτ.congr_of_eventuallyEq (LC.Fh_eq_B (lt_of_lt_of_le hrl hA) hB)
    · have hu1' : X.L.sdf.ρ₁ ≤ ‖u‖ := by linarith
      have hRg := Rg_of hu1' hu1
      have hIoo : planeNormSq (eC u) ∈ Ioo (1 - RS.δ) 1 :=
        ⟨lt_of_le_of_lt (by linarith [X.O.hδΩS]) hRg.1, hRg.2⟩
      have hρ : ContDiffAt ℝ ∞ (fun v : ℂ => ρu q (eC v)) u :=
        (ρu_contDiffAt q hIoo).comp u eC.contDiff.contDiffAt
      have hρpos := X.O.ρu_pos hRg
      have ha := X.B.ha
      have hz := (X.O.zone (eC u) hRg.1 hRg.2.le).2
      have harg : 1 - (ρu q (eC u) / X.B.a) ^ 2 ≠ 0 := by
        have h1 : ρu q (eC u) / X.B.a < 1 := by
          rw [div_lt_one ha]; nlinarith [X.B.hη2, X.B.hη]
        have : 0 ≤ ρu q (eC u) / X.B.a := div_nonneg hρpos.le ha.le
        nlinarith
      have hFC : ContDiffAt ℝ ∞ (FC X) u :=
        ((contDiffAt_const.sub ((hρ.div_const X.B.a).pow 2)).log harg).div_const 2
      have hβC : ContDiffAt ℝ ∞ LC.βC u :=
        contDiffAt_const.sub ((cut_contDiff _ _).contDiffAt.comp u
          (contDiff_norm_sq ℝ).contDiffAt)
      refine ContDiffAt.congr_of_eventuallyEq ?_ (LC.Fh_eq_C (by linarith))
      exact ((contDiffAt_const.sub hβC).mul hτ).add (hβC.mul hFC)
end LyapConst
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} {X : ExitSetup q} {hcol : Collar' X} (LC : LyapConst hcol)
namespace LyapConst
local notation "WW" => GF.W X.D₂
lemma P_zero (s : ℝ) : LC.P s 0 = 0 := by simp [P]
lemma P_of_ne (s : ℝ) {u : ℂ} (hu0 : u ≠ 0) : LC.P s u = (Real.exp (LC.Fh u) : ℂ) * Θ hcol s u := by
  simp [P, hu0]
lemma P_eq_ψ {s : ℝ} (hs : s = 1 ∨ s = -1)
    (he : ∀ ϑ : ℝ, X.e ϑ = Complex.exp (s * ϑ * Complex.I)) :
    LC.P s =ᶠ[𝓝 0] X.L.cc.ψ := by
  have h0W : eC (0 : ℂ) ∈ X.L.cc.W := by simp; exact X.L.cc.zero_mem
  have hc : ContinuousAt (aψ X) 0 :=
    ((contDiff_norm_sq ℝ).contDiffAt.comp (0 : ℂ) (X.L.cc.ψ_contDiffAt h0W)).continuousAt
  have ha0 : aψ X 0 = 0 := by simp [aψ, X.L.cc.ψ_zero]
  have hrA : 0 < LC.rA ^ 2 / 4 := by have := LC.hrA; positivity
  filter_upwards [hc.eventually (gt_mem_nhds (show aψ X 0 < LC.rA ^ 2 / 4 by rw [ha0]; exact hrA)),
    (isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0 : ℂ)‖ < X.L.r₁ by simp; exact X.L.hr₁)] with u hu hur
  by_cases hu0 : u = 0
  · rw [hu0, LC.P_zero, X.L.cc.ψ_zero]
  have hur' : ‖u‖ < X.L.r₁ := hur
  have hW : eC u ∈ X.L.cc.Wn := X.L.hr₁W u hur'.le
  have hψ0 : X.L.cc.ψ u ≠ 0 := ψ_ne hu0 hW.1
  have hcut : cut (LC.rA ^ 2 / 4) (LC.rA ^ 2) (aψ X u) = 1 := cut_one LC.hrA4 hu.le
  have hFh : LC.Fh u = FA X u := by
    rw [(LC.Fh_eq_A hur').eq_of_nhds, hcut]; ring
  have hexp : Real.exp (LC.Fh u) = ‖X.L.cc.ψ u‖ := by
    rw [hFh, FA, aψ, Real.log_pow]
    rw [show ((2 : ℕ) : ℝ) * Real.log ‖X.L.cc.ψ u‖ / 2 = Real.log ‖X.L.cc.ψ u‖ by push_cast; ring]
    exact Real.exp_log (norm_pos_iff.2 hψ0)
  rw [LC.P_of_ne s hu0, hexp]
  exact (ψ_eq_Θ hcol hs he hu0 hur').symm
lemma Θ_contDiffAt (s : ℝ) {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    ContDiffAt ℝ ∞ (Θ hcol s) u :=
  (gi_contDiff s).contDiffAt.comp u (lab_contDiffAt hcol hu0 hu1)
lemma P_contDiffAt_ne (s : ℝ) {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    ContDiffAt ℝ ∞ (LC.P s) u := by
  have h1 : ContDiffAt ℝ ∞ (fun v => ((Real.exp (LC.Fh v) : ℝ) : ℂ) * Θ hcol s v) u :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp u
      (Real.contDiff_exp.contDiffAt.comp u (LC.Fh_contDiffAt hu0 hu1))).mul
      (Θ_contDiffAt s hu0 hu1)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hu0] with v hv
  exact LC.P_of_ne s hv
lemma P_contDiffAt {s : ℝ} (hs : s = 1 ∨ s = -1)
    (he : ∀ ϑ : ℝ, X.e ϑ = Complex.exp (s * ϑ * Complex.I)) {u : ℂ} (hu1 : ‖u‖ < 1) :
    ContDiffAt ℝ ∞ (LC.P s) u := by
  by_cases hu0 : u = 0
  · subst hu0
    have h0W : eC (0 : ℂ) ∈ X.L.cc.W := by simp; exact X.L.cc.zero_mem
    exact (X.L.cc.ψ_contDiffAt h0W).congr_of_eventuallyEq (LC.P_eq_ψ hs he)
  · exact LC.P_contDiffAt_ne s hu0 hu1
end LyapConst
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} {X : ExitSetup q} {hcol : Collar' X} (LC : LyapConst hcol)
namespace LyapConst
local notation "WW" => GF.W X.D₂
lemma dFh_W {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) : 0 < fderiv ℝ LC.Fh u ((WW).X u) := by
  obtain ⟨d, hd, hdd⟩ := LC.Fh_flow hu0 hu1
  have hF := ((LC.Fh_contDiffAt hu0 hu1).differentiableAt (by simp)).hasFDerivAt
  have hF0 : HasFDerivAt LC.Fh (fderiv ℝ LC.Fh u) ((WW).Fl 0 u) := by rw [(WW).Fl_zero]; exact hF
  have h := hF0.comp_hasDerivAt (0 : ℝ) ((WW).Fl_deriv u 0)
  rw [(WW).Fl_zero] at h
  rw [h.unique hdd]; exact hd
end LyapConst
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} {X : ExitSetup q} {hcol : Collar' X} (LC : LyapConst hcol)
namespace LyapConst
local notation "WW" => GF.W X.D₂
lemma Fh_eq_FC {u : ℂ} (h : LC.ρb ≤ ‖u‖) : LC.Fh u = FC X u := by
  have hρ : X.L.sdf.ρ₁ < ‖u‖ := by linarith [LC.hρa, LC.hab]
  rw [(LC.Fh_eq_C hρ).eq_of_nhds]
  have hβ : LC.βC u = 1 := by
    rw [βC, cut_zero LC.hρab2 (by nlinarith [LC.hρa, LC.hab, X.L.sdf.hρ₁])]; ring
  rw [hβ]; ring
lemma FC_facts {u : ℂ} (h1 : X.L.sdf.ρ₁ ≤ ‖u‖) (h2 : ‖u‖ < 1) :
    0 < ρu q (eC u) / X.B.a ∧ ρu q (eC u) / X.B.a < 1 := by
  have hRg := Rg_of h1 h2
  have hρpos := X.O.ρu_pos hRg
  have ha := X.B.ha
  have hz := (X.O.zone (eC u) hRg.1 hRg.2.le).2
  refine ⟨div_pos hρpos ha, ?_⟩
  rw [div_lt_one ha]; nlinarith [X.B.hη2, X.B.hη]
lemma exp_FC {u : ℂ} (h1 : X.L.sdf.ρ₁ ≤ ‖u‖) (h2 : ‖u‖ < 1) :
    Real.exp (FC X u) = Real.sqrt (1 - (ρu q (eC u) / X.B.a) ^ 2) := by
  obtain ⟨hx0, hx1⟩ := FC_facts h1 h2
  have hy : 0 < 1 - (ρu q (eC u) / X.B.a) ^ 2 := by nlinarith
  rw [FC, ← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 1
  rw [show ((2 : ℕ) : ℝ) * (Real.log (1 - (ρu q (eC u) / X.B.a) ^ 2) / 2) =
    Real.log (1 - (ρu q (eC u) / X.B.a) ^ 2) by push_cast; ring, Real.exp_log hy]
end LyapConst
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
def ζ (a : ℂ) : ℂ := ((1 - Real.sqrt (1 - ‖a‖ ^ 2)) / ‖a‖ : ℝ) • a
namespace ConjData
variable {q : RS.Params} (Q : ConjData q)
lemma G_circle {z : ℂ} (hz : ‖z‖ = 1) : Q.G z = gi Q.s z := by
  have hη := Q.X.B.hη
  have hgi : gi Q.s z ∈ BdLab.Ao Q.X.B := ⟨by rw [norm_gi, hz]; linarith, by rw [norm_gi, hz]; linarith⟩
  rw [← Q.hGH _ hgi, BdLab.H_circle Q.X.B Q.s hz]
lemma P_collar {u : ℂ} (h1 : Q.LC.ρb ≤ ‖u‖) (h2 : ‖u‖ < 1) :
    Q.LC.P Q.s u = (Real.sqrt (1 - (ρu q (eC u) / Q.X.B.a) ^ 2) : ℂ) *
      gi Q.s (Q.X.B.OC.pt (Q.X.Ωc u)) := by
  have hρ₁ : Q.X.L.sdf.ρ₁ ≤ ‖u‖ := by linarith [Q.LC.hρa, Q.LC.hab]
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hρ₁; linarith [Q.X.L.sdf.hρ₁]
  rw [Q.LC.P_of_ne Q.s hu0, Q.LC.Fh_eq_FC h1, LyapConst.exp_FC hρ₁ h2, Θ,
    lab_collar Q.hcol hρ₁ h2]
theorem disk_collar {u : ℂ} (h1 : Q.LC.ρb ≤ ‖u‖) (h2 : ‖u‖ < 1) :
    Q.X.D₂.disk (eC u) = Bd q Q.X.B.a (eC (Q.G (ζ (Q.LC.P Q.s u)))) := by
  have hρ₁ : Q.X.L.sdf.ρ₁ ≤ ‖u‖ := by linarith [Q.LC.hρa, Q.LC.hab]
  have hRg := Rg_of hρ₁ h2
  obtain ⟨hx0, hx1⟩ := LyapConst.FC_facts (X := Q.X) hρ₁ h2
  set x := ρu q (eC u) / Q.X.B.a
  set ℓ := Q.X.B.OC.pt (Q.X.Ωc u)
  have hnΩ : 1 - Q.X.B.η < ‖Q.X.Ωc u‖ ∧ ‖Q.X.Ωc u‖ < 1 := Q.X.O.norm_Ω hRg
  have hℓ : ‖ℓ‖ = 1 := by
    obtain ⟨t, -, ht⟩ := Q.X.B.cross hnΩ.1.le hnΩ.2.le
    exact Q.X.B.OC.norm_pt ⟨t, ht⟩
  have hsq : 0 < 1 - x ^ 2 := by nlinarith
  have hs1 : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 hsq
  have hP : Q.LC.P Q.s u = (Real.sqrt (1 - x ^ 2) : ℂ) * gi Q.s ℓ := Q.P_collar h1 h2
  have hnP : ‖Q.LC.P Q.s u‖ = Real.sqrt (1 - x ^ 2) := by
    rw [hP, norm_mul, norm_gi, hℓ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs1]
  have hζ : ζ (Q.LC.P Q.s u) = ((1 - x : ℝ) : ℂ) * gi Q.s ℓ := by
    rw [ζ, hnP, Real.sq_sqrt hsq.le, show 1 - (1 - x ^ 2) = x ^ 2 by ring,
      Real.sqrt_sq hx0.le, hP, Complex.real_smul, ← mul_assoc]
    congr 1
    have hs1c : ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs1.ne'
    push_cast
    field_simp
  have hH : BdLab.H Q.X.B Q.s (Q.X.Ωc u) = ((1 - x : ℝ) : ℂ) * gi Q.s ℓ := by
    rw [BdLab.H, norm_Ωc hRg]
  have hAo : Q.X.Ωc u ∈ BdLab.Ao Q.X.B := ⟨hnΩ.1, by linarith [hnΩ.2, Q.X.B.hη]⟩
  rw [hζ, ← hH, Q.hGH _ hAo, ExitSetup.Ωc, ContinuousLinearEquiv.apply_symm_apply,
    Q.X.hD₂ _ hRg, Q.X.O.rounded_eq_Bd hRg]
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
def aC (y : Phase) : ℂ := ⟨y 0, y 2⟩
def vC (y : Phase) : ℂ := ((1 - y 1) / ‖aC y‖ : ℝ) • aC y
lemma aC_neg (y : Phase) : aC (-y) = -aC y := by
  apply Complex.ext <;> simp [aC]
lemma normSq_aC {y : Phase} (hy : y ∈ S0) : ‖aC y‖ ^ 2 = 1 - y 1 ^ 2 := by
  have h := hy.1
  have h3 := hy.2
  simp only [nrm, phaseDot] at h
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [aC]
  simp [Fin.sum_univ_four, h3] at h
  nlinarith
lemma aC_ne {y : Phase} (hy : y ∈ S0) (h1 : |y 1| < 1) : aC y ≠ 0 := by
  intro h
  have := normSq_aC hy
  rw [h, norm_zero] at this
  have : y 1 ^ 2 < 1 := by nlinarith [abs_lt.1 h1, sq_abs (y 1)]
  nlinarith
lemma norm_aC_lt {y : Phase} (hy : y ∈ S0) (h1 : 0 < y 1) : ‖aC y‖ < 1 := by
  have := normSq_aC hy
  nlinarith [norm_nonneg (aC y)]
lemma y1_eq_sqrt {y : Phase} (hy : y ∈ S0) (h1 : 0 ≤ y 1) : y 1 = Real.sqrt (1 - ‖aC y‖ ^ 2) := by
  rw [normSq_aC hy, show 1 - (1 - y 1 ^ 2) = y 1 ^ 2 by ring, Real.sqrt_sq h1]
lemma model_aC {y : Phase} (hy : y ∈ S0) (h1 : 0 ≤ y 1) : model (eC (aC y)) = y := by
  have hsq : planeNormSq (eC (aC y)) = ‖aC y‖ ^ 2 := planeNormSq_eC _
  have hy1 := y1_eq_sqrt hy h1
  ext i; fin_cases i
  · simp [model, eC_apply0, aC]
  · simp [model, hsq]; exact hy1.symm
  · simp [model, eC_apply1, aC]
  · simp [model]; exact hy.2.symm
lemma norm_vC {y : Phase} (hy : y ∈ S0) (h1 : |y 1| < 1) : ‖vC y‖ = 1 - y 1 := by
  have hne := aC_ne hy h1
  have hn : 0 < ‖aC y‖ := norm_pos_iff.2 hne
  have hp : 0 ≤ 1 - y 1 := by linarith [(abs_lt.1 h1).2]
  rw [vC, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg hp, abs_norm,
    div_mul_cancel₀ _ hn.ne']
lemma vC_eq_ζ {y : Phase} (hy : y ∈ S0) (h1 : 0 ≤ y 1) : vC y = ζ (aC y) := by
  rw [vC, ζ, ← y1_eq_sqrt hy h1]
lemma vC_neg {y : Phase} (hy : y ∈ S0) (h1 : |y 1| < 1) : vC (-y) = ιc (vC y) := by
  have hne := aC_ne hy h1
  have hn : 0 < ‖aC y‖ := norm_pos_iff.2 hne
  have hp : 0 < 1 - y 1 := by linarith [(abs_lt.1 h1).2]
  rw [ιc_eq, norm_vC hy h1, vC, vC, aC_neg, norm_neg, smul_neg, smul_neg, smul_smul]
  congr 2
  simp only [Pi.neg_apply]
  field_simp
  ring
lemma Bd_ιc {q : RS.Params} (a : ℝ) {z : ℂ} (hz : z ≠ 0) (h2 : ‖z‖ < 2) :
    Bd q a (eC (ιc z)) = -Bd q a (eC z) := by
  rw [ιc, ContinuousLinearEquiv.apply_symm_apply]
  exact Bd_ιP q a (eC_ne hz) (by rw [rad_eC]; exact h2)
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
namespace ConjData
def Fup (y : Phase) : Phase := Q.X.D₂.disk (eC (Q.Φ (aC y)))
def Fband (y : Phase) : Phase := Bd q Q.X.B.a (eC (Q.G (vC y)))
open Classical in
def F (y : Phase) : Phase :=
  if |y 1| < Q.εS then Q.Fband y else if 0 < y 1 then Q.Fup y else -Q.Fup (-y)
def πS (x : Phase) : Phase := ν (eP x)
def f (x : Phase) : Phase := Q.F (πS x)
lemma πS_S0 {x : Phase} (hx : x ∈ S0) : πS x = x := by
  have h : eP x = x := by
    ext i; fin_cases i <;> simp [eP, hx.2]
  rw [πS, h, ν_of_sphere (S0_sphere hx)]
lemma nrm_eP_S0 {x : Phase} (hx : x ∈ S0) : nrm (eP x) ≠ 0 := by
  have h : eP x = x := by
    ext i; fin_cases i <;> simp [eP, hx.2]
  rw [h, hx.1]; norm_num
lemma πS_contDiffAt {x : Phase} (hx : x ∈ S0) : ContDiffAt ℝ ∞ πS x :=
  (ν_contDiffAt (nrm_eP_S0 hx)).comp x eP_contDiff.contDiffAt
lemma πS_mem {x : Phase} (hx : nrm (eP x) ≠ 0) : πS x ∈ S0 := ν_eP_mem hx
lemma πS_neg (x : Phase) : πS (-x) = -πS x := by
  rw [πS, πS, show eP (-x) = -eP x from eP_σs x, ν_neg]
lemma ev_S0 {x : Phase} (hx : x ∈ S0) : ∀ᶠ x' in 𝓝 x, πS x' ∈ S0 := by
  have hc : ContinuousAt (fun x => nrm (eP x)) x :=
    (nrm_contDiff.continuous.comp eP_contDiff.continuous).continuousAt
  filter_upwards [hc.eventually (isOpen_ne.mem_nhds (nrm_eP_S0 hx))] with x' hx'
  exact πS_mem hx'
lemma εS_lt_one : Q.εS < 1 := by linarith [Q.hεS1]
lemma vC_mem {y : Phase} (hy : y ∈ S0) (h1 : |y 1| < Q.εS) : vC y ∈ BdLab.Aε Q.ε := by
  have h1' : |y 1| < 1 := lt_trans h1 Q.εS_lt_one
  rw [BdLab.Aε, mem_setOf_eq, norm_vC hy h1']
  have := abs_lt.1 h1; have := Q.hεSε
  constructor <;> linarith
theorem band_eq_up {y : Phase} (hy : y ∈ S0) (h0 : 0 < y 1) (h1 : y 1 < Q.εS) :
    Q.Fband y = Q.Fup y := by
  have ha1 := norm_aC_lt hy h0
  have hab : aC y ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ha1
  have hsq : Real.sqrt (1 - Q.εS ^ 2) ≤ ‖aC y‖ := by
    rw [show ‖aC y‖ = Real.sqrt (‖aC y‖ ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm,
      normSq_aC hy]
    apply Real.sqrt_le_sqrt; nlinarith
  have hu := Q.hK _ hsq ha1
  have hu1 : ‖Q.Φ (aC y)‖ < 1 := mem_ball_zero_iff.1 (Q.hΦb _ hab)
  rw [Fup, Q.disk_collar hu hu1, Q.hPΦ _ hab, ← vC_eq_ζ hy h0.le]
  rfl
lemma band_neg {y : Phase} (hy : y ∈ S0) (h1 : |y 1| < Q.εS) : Q.Fband (-y) = -Q.Fband y := by
  have h1' : |y 1| < 1 := lt_trans h1 Q.εS_lt_one
  obtain ⟨-, -, -, hn, hι⟩ := Q.hG _ (Q.vC_mem hy h1)
  have hz : vC y ≠ 0 := by
    intro h; have := norm_vC hy h1'; rw [h, norm_zero] at this
    linarith [(abs_lt.1 h1').2]
  have hG0 : Q.G (vC y) ≠ 0 := by
    intro h; rw [h, norm_zero] at hn; exact hz (norm_eq_zero.1 hn.symm)
  rw [Fband, Fband, vC_neg hy h1', hι]
  apply Bd_ιc _ hG0
  rw [hn, norm_vC hy h1']; linarith [(abs_lt.1 h1').1]
lemma F_pos {y : Phase} (hy : y ∈ S0) (h0 : 0 < y 1) : Q.F y = Q.Fup y := by
  unfold F
  split_ifs with h
  · exact Q.band_eq_up hy h0 (abs_lt.1 h).2
  · rfl
lemma F_neg' {y : Phase} (hy : y ∈ S0) (h0 : y 1 < 0) : Q.F y = -Q.Fup (-y) := by
  unfold F
  split_ifs with h h'
  · have hny : -y ∈ S0 := S0_neg hy
    have h2 : |(-y) 1| < Q.εS := by simp only [Pi.neg_apply, abs_neg]; exact h
    rw [← Q.band_eq_up hny (by simp; linarith) (by simp only [Pi.neg_apply]; linarith [(abs_lt.1 h).1])]
    have := Q.band_neg hny h2
    rw [neg_neg] at this
    rw [this]
  · linarith
  · rfl
lemma F_zero {y : Phase} (h0 : y 1 = 0) : Q.F y = Q.Fband y := by
  unfold F
  rw [if_pos (by rw [h0, abs_zero]; exact Q.hεS)]
theorem F_odd {y : Phase} (hy : y ∈ S0) : Q.F (-y) = -Q.F y := by
  have hny := S0_neg hy
  rcases lt_trichotomy (y 1) 0 with h | h | h
  · rw [Q.F_pos hny (by simp; linarith), Q.F_neg' hy h, neg_neg]
  · rw [Q.F_zero (by simp [h]), Q.F_zero h]
    exact Q.band_neg hy (by rw [h, abs_zero]; exact Q.hεS)
  · rw [Q.F_neg' hny (by simp; linarith), Q.F_pos hy h, neg_neg]
lemma f_S0 {x : Phase} (hx : x ∈ S0) : Q.f x = Q.F x := by rw [f, πS_S0 hx]
lemma f_odd {x : Phase} (hx : x ∈ S0) : Q.f (-x) = -Q.f x := by
  rw [f, f, πS_neg, πS_S0 hx, Q.F_odd hx]
lemma Fup_sphere {y : Phase} (hy : y ∈ S0) (h0 : 0 < y 1) : Q.Fup y ∈ unitThreeSphere := by
  have hab : aC y ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_aC_lt hy h0)
  have h := mem_ball_zero_iff.1 (Q.hΦb _ hab)
  exact Q.X.D₂.sphere _ (mem_closedUnitDisk_eC.2 h.le)
lemma Fband_sphere {y : Phase} (hy : y ∈ S0) (h1 : |y 1| < Q.εS) :
    Q.Fband y ∈ unitThreeSphere := by
  have h1' : |y 1| < 1 := lt_trans h1 Q.εS_lt_one
  obtain ⟨-, -, -, hn, -⟩ := Q.hG _ (Q.vC_mem hy h1)
  apply Bd_sphere
  intro h
  have : Q.G (vC y) = 0 := eC.injective (h.trans (map_zero eC).symm)
  rw [this, norm_zero, norm_vC hy h1'] at hn
  linarith [(abs_lt.1 h1').2]
lemma neg_sphere {y : Phase} (hy : y ∈ unitThreeSphere) : -y ∈ unitThreeSphere := by
  rw [mem_sphere_iff] at hy ⊢; rw [nrm_neg]; exact hy
theorem F_sphere {y : Phase} (hy : y ∈ S0) : Q.F y ∈ unitThreeSphere := by
  rcases lt_trichotomy (y 1) 0 with h | h | h
  · rw [Q.F_neg' hy h]
    exact neg_sphere (Q.Fup_sphere (S0_neg hy) (by simp; linarith))
  · rw [Q.F_zero h]; exact Q.Fband_sphere hy (by rw [h, abs_zero]; exact Q.hεS)
  · rw [Q.F_pos hy h]; exact Q.Fup_sphere hy h
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set
open scoped ContDiff
namespace TopLevel
open SphereFlow
lemma S0_of_K₀ {y : Phase} (hy : y ∈ K₀) : y ∈ S0 := ⟨(mem_sphere_iff y).1 hy.1, hy.2.2⟩
lemma decomp {x : Phase} (hx : x ∈ S0) (v : Phase) :
    v = phaseDot x v • x + v 3 • dB + (v - phaseDot x v • x - v 3 • dB) ∧
      phaseDot x (v - phaseDot x v • x - v 3 • dB) = 0 ∧ (v - phaseDot x v • x - v 3 • dB) 3 = 0 := by
  have h1 : phaseDot x x = 1 := hx.1
  have h3 : x 3 = 0 := hx.2
  refine ⟨by abel, ?_, by simp [dB, h3]⟩
  have : phaseDot x (v - phaseDot x v • x - v 3 • dB) =
      phaseDot x v - phaseDot x v * phaseDot x x - v 3 * x 3 := by
    simp only [phaseDot, dB, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; simp; ring
  rw [this, h1, h3]; ring
end TopLevel
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
lemma aC_contDiff : ContDiff ℝ ∞ aC := by
  have e : aC = fun y : Phase => ((y 0 : ℝ) : ℂ) + ((y 2 : ℝ) : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp [aC]
  rw [e]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 4))).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (2 : Fin 4))).mul contDiff_const)
lemma vC_contDiffAt {y : Phase} (hy : aC y ≠ 0) : ContDiffAt ℝ ∞ vC y := by
  have hn : ContDiffAt ℝ ∞ (fun y => ‖aC y‖) y :=
    (contDiffAt_norm ℝ hy).comp y aC_contDiff.contDiffAt
  have hc : ContDiffAt ℝ ∞ (fun y : Phase => (1 - y 1) / ‖aC y‖) y :=
    (contDiffAt_const.sub (contDiff_apply ℝ ℝ (1 : Fin 4)).contDiffAt).div hn
      (norm_ne_zero_iff.2 hy)
  exact hc.smul aC_contDiff.contDiffAt
namespace ConjData
lemma Fup_contDiffAt {y : Phase} (hy : aC y ∈ ball (0 : ℂ) 1) : ContDiffAt ℝ ∞ Q.Fup y := by
  have h1 := Q.hΦs _ hy
  have h2 := mem_ball_zero_iff.1 (Q.hΦb _ hy)
  have h3 := Q.X.D₂.smooth _ (mem_closedUnitDisk_eC.2 h2.le)
  exact h3.comp y (eC.contDiff.contDiffAt.comp y (h1.comp y aC_contDiff.contDiffAt))
lemma Fband_contDiffAt {y : Phase} (hy : aC y ≠ 0) (hv : vC y ∈ BdLab.Aε Q.ε) :
    ContDiffAt ℝ ∞ Q.Fband y := by
  obtain ⟨-, -, hGs, hn, -⟩ := Q.hG _ hv
  have hG0 : Q.G (vC y) ≠ 0 := by
    intro h; rw [h, norm_zero] at hn
    have := hv.1; rw [← hn] at this; linarith [Q.hε, Q.hεη, Q.X.B.hη2]
  have hB := Bd_contDiffAt q Q.X.B.a (eC_ne hG0)
  exact hB.comp y (eC.contDiff.contDiffAt.comp y (hGs.comp y (vC_contDiffAt hy)))
lemma πS_tendsto {x : Phase} (hx : x ∈ S0) : Tendsto πS (𝓝 x) (𝓝 x) := by
  have := (πS_contDiffAt hx).continuousAt.tendsto
  rwa [πS_S0 hx] at this
theorem f_contDiffAt {x : Phase} (hx : x ∈ S0) : ContDiffAt ℝ ∞ Q.f x := by
  have hπ := πS_contDiffAt hx
  have hπx := πS_S0 hx
  rcases lt_trichotomy (x 1) 0 with h | h | h
  · -- lower hemisphere
    have hnx : -x ∈ S0 := S0_neg hx
    have hball : aC (-x) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_aC_lt hnx (by simp; linarith))
    have hsm : ContDiffAt ℝ ∞ (fun x' => -Q.Fup (-πS x')) x := by
      have h1 : ContDiffAt ℝ ∞ (fun x' => -πS x') x := hπ.neg
      have h2 : ContDiffAt ℝ ∞ Q.Fup (-πS x) := by rw [hπx]; exact Q.Fup_contDiffAt hball
      exact (h2.comp x h1).neg
    refine hsm.congr_of_eventuallyEq ?_
    have hop : ∀ᶠ y in 𝓝 x, y 1 < 0 :=
      (continuous_apply (1 : Fin 4)).continuousAt.eventually (gt_mem_nhds h)
    filter_upwards [ev_S0 hx, (πS_tendsto hx).eventually hop] with x' h1 h2
    exact Q.F_neg' h1 h2
  · -- the equator
    have hb : |x 1| < Q.εS := by rw [h, abs_zero]; exact Q.hεS
    have hne : aC x ≠ 0 := aC_ne hx (by rw [h, abs_zero]; exact one_pos)
    have hsm : ContDiffAt ℝ ∞ (fun x' => Q.Fband (πS x')) x := by
      have h2 : ContDiffAt ℝ ∞ Q.Fband (πS x) := by
        rw [hπx]; exact Q.Fband_contDiffAt hne (Q.vC_mem hx hb)
      exact h2.comp x hπ
    refine hsm.congr_of_eventuallyEq ?_
    have hop : ∀ᶠ y in 𝓝 x, |y 1| < Q.εS :=
      ((continuous_apply (1 : Fin 4)).abs).continuousAt.eventually (gt_mem_nhds hb)
    filter_upwards [(πS_tendsto hx).eventually hop] with x' h2
    show Q.F (πS x') = _
    unfold F; rw [if_pos h2]
  · -- upper hemisphere
    have hball : aC x ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_aC_lt hx h)
    have hsm : ContDiffAt ℝ ∞ (fun x' => Q.Fup (πS x')) x := by
      have h2 : ContDiffAt ℝ ∞ Q.Fup (πS x) := by rw [hπx]; exact Q.Fup_contDiffAt hball
      exact h2.comp x hπ
    refine hsm.congr_of_eventuallyEq ?_
    have hop : ∀ᶠ y in 𝓝 x, 0 < y 1 :=
      (continuous_apply (1 : Fin 4)).continuousAt.eventually (lt_mem_nhds h)
    filter_upwards [ev_S0 hx, (πS_tendsto hx).eventually hop] with x' h1 h2
    exact Q.F_pos h1 h2
lemma F_equator {y : Phase} (hy : y ∈ S0) (h0 : y 1 = 0) :
    Q.F y = D.disk (eC (gi Q.s (aC y))) := by
  have h1 : |y 1| < 1 := by rw [h0, abs_zero]; exact one_pos
  have hn : ‖aC y‖ = 1 := by
    have := normSq_aC hy; rw [h0] at this
    nlinarith [norm_nonneg (aC y)]
  have hv : vC y = aC y := by
    rw [vC, hn, h0]; simp
  rw [Q.F_zero h0, Fband, hv, Q.G_circle hn, Bd_circle q Q.X.B.a]
  rw [mem_unitCircle_eC, norm_gi, hn]
lemma K₀_S0 {y : Phase} (hy : y ∈ TopLevel.K₀) : y ∈ S0 := TopLevel.S0_of_K₀ hy
theorem f_K₀ : Q.f '' TopLevel.K₀ = K := by
  ext k
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Q.f_S0 (K₀_S0 hy), Q.F_equator (K₀_S0 hy) hy.2.1]
    have hn : ‖aC y‖ = 1 := by
      have := normSq_aC (K₀_S0 hy); rw [hy.2.1] at this
      nlinarith [norm_nonneg (aC y)]
    have hmem : D.disk (eC (gi Q.s (aC y))) ∈ D.disk '' unitCircle :=
      ⟨_, mem_unitCircle_eC.2 (by rw [norm_gi, hn]), rfl⟩
    rwa [D.boundary] at hmem
  · intro hk
    rw [← D.boundary] at hk
    obtain ⟨c, hc, rfl⟩ := hk
    set a := gi Q.s (eC.symm c)
    have hc' : ‖eC.symm c‖ = 1 := by
      rw [← mem_unitCircle_eC, ContinuousLinearEquiv.apply_symm_apply]; exact hc
    have ha : ‖a‖ = 1 := by rw [norm_gi, hc']
    set y : Phase := ![a.re, 0, a.im, 0]
    have hay : aC y = a := by apply Complex.ext <;> simp [aC, y]
    have hyK : y ∈ TopLevel.K₀ := by
      refine ⟨?_, by simp [y], by simp [y]⟩
      rw [mem_sphere_iff]
      have := Complex.sq_norm a
      rw [ha, Complex.normSq_apply] at this
      simp only [nrm, phaseDot, y]
      simp; nlinarith
    refine ⟨y, hyK, ?_⟩
    rw [Q.f_S0 (K₀_S0 hyK), Q.F_equator (K₀_S0 hyK) hyK.2.1, hay, gi_gi,
      ContinuousLinearEquiv.apply_symm_apply]
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
namespace ConjData
lemma S0_eq_of_aC {y y' : Phase} (hy : y ∈ S0) (hy' : y' ∈ S0) (h0 : 0 ≤ y 1) (h0' : 0 ≤ y' 1)
    (h : aC y = aC y') : y = y' := by
  rw [← model_aC hy h0, ← model_aC hy' h0', h]
lemma Φ_mem {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : eC (Q.Φ a) ∈ closedUnitDisk :=
  mem_closedUnitDisk_eC.2 (mem_ball_zero_iff.1 (Q.hΦb a ha)).le
lemma Φ_not_circle {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : eC (Q.Φ a) ∉ unitCircle := fun h => by
  rw [mem_unitCircle_eC] at h
  have := mem_ball_zero_iff.1 (Q.hΦb a ha); linarith
lemma ball_of_pos {y : Phase} (hy : y ∈ S0) (h : 0 < y 1) : aC y ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 (norm_aC_lt hy h)
lemma norm_aC_eq {y : Phase} (hy : y ∈ S0) (h : y 1 = 0) : ‖aC y‖ = 1 := by
  have := normSq_aC hy; rw [h] at this; nlinarith [norm_nonneg (aC y)]
lemma equator_boundary {y : Phase} (hy : y ∈ S0) (h : y 1 = 0) :
    ∃ c ∈ unitCircle, Q.F y = Q.X.D₂.disk c := by
  rw [Q.F_equator hy h]
  have hk : D.disk (eC (gi Q.s (aC y))) ∈ K := by
    have hmem : D.disk (eC (gi Q.s (aC y))) ∈ D.disk '' unitCircle :=
      ⟨_, mem_unitCircle_eC.2 (by rw [norm_gi, norm_aC_eq hy h]), rfl⟩
    rwa [D.boundary] at hmem
  have hk' : D.disk (eC (gi Q.s (aC y))) ∈ Q.X.D₂.disk '' unitCircle := by
    rw [Q.X.D₂.boundary]; exact hk
  obtain ⟨c, hc, hce⟩ := hk'
  exact ⟨c, hc, hce.symm⟩
lemma upper_ne_boundary {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {c : Plane} (hc : c ∈ unitCircle) :
    Q.X.D₂.disk (eC (Q.Φ a)) ≠ Q.X.D₂.disk c := fun h => by
  have := Q.X.D₂.injective (Q.Φ_mem ha) (unitCircle_sub hc) h
  exact Q.Φ_not_circle ha (this ▸ hc)
lemma upper_ne_neg_boundary {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {c : Plane} (hc : c ∈ unitCircle) :
    -Q.X.D₂.disk (eC (Q.Φ a)) ≠ Q.X.D₂.disk c := fun h => by
  have h' : Q.X.D₂.disk c = -Q.X.D₂.disk (eC (Q.Φ a)) := h.symm
  have := (Q.X.D₂.antipodal_fibers c (unitCircle_sub hc) _ (Q.Φ_mem ha)).1 h'
  exact Q.Φ_not_circle ha this.2.1
lemma upper_ne_neg_upper {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) :
    Q.X.D₂.disk (eC (Q.Φ a)) ≠ -Q.X.D₂.disk (eC (Q.Φ b)) := fun h => by
  have := (Q.X.D₂.antipodal_fibers _ (Q.Φ_mem ha) _ (Q.Φ_mem hb)).1 h
  exact Q.Φ_not_circle ha this.1
lemma upper_inj {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1)
    (h : Q.X.D₂.disk (eC (Q.Φ a)) = Q.X.D₂.disk (eC (Q.Φ b))) : a = b := by
  have h1 := eC.injective (Q.X.D₂.injective (Q.Φ_mem ha) (Q.Φ_mem hb) h)
  rw [← Q.hPΦ a ha, ← Q.hPΦ b hb, h1]
theorem F_injOn : InjOn Q.F S0 := by
  intro y hy y' hy' he
  rcases lt_trichotomy (y 1) 0 with h | h | h <;>
    rcases lt_trichotomy (y' 1) 0 with h' | h' | h'
  · -- lower, lower
    rw [Q.F_neg' hy h, Q.F_neg' hy' h', neg_inj] at he
    have hny := S0_neg hy; have hny' := S0_neg hy'
    have := Q.upper_inj (ball_of_pos hny (by simp; linarith))
      (ball_of_pos hny' (by simp; linarith)) he
    have := S0_eq_of_aC hny hny' (by simp; linarith) (by simp; linarith) this
    exact neg_inj.1 this
  · -- lower, equator
    obtain ⟨c, hc, hce⟩ := Q.equator_boundary hy' h'
    rw [Q.F_neg' hy h, hce] at he
    exact absurd he (Q.upper_ne_neg_boundary (ball_of_pos (S0_neg hy) (by simp; linarith)) hc)
  · -- lower, upper
    rw [Q.F_neg' hy h, Q.F_pos hy' h'] at he
    exact absurd he.symm (Q.upper_ne_neg_upper (ball_of_pos hy' h')
      (ball_of_pos (S0_neg hy) (by simp; linarith)))
  · -- equator, lower
    obtain ⟨c, hc, hce⟩ := Q.equator_boundary hy h
    rw [Q.F_neg' hy' h', hce] at he
    exact absurd he.symm (Q.upper_ne_neg_boundary (ball_of_pos (S0_neg hy') (by simp; linarith)) hc)
  · -- equator, equator
    rw [Q.F_equator hy h, Q.F_equator hy' h'] at he
    have hm : ∀ {z : ℂ}, ‖z‖ = 1 → eC (gi Q.s z) ∈ closedUnitDisk := fun hz =>
      mem_closedUnitDisk_eC.2 (by rw [norm_gi, hz])
    have h1 := eC.injective (D.injective (hm (norm_aC_eq hy h)) (hm (norm_aC_eq hy' h')) he)
    exact S0_eq_of_aC hy hy' h.ge h'.ge (gi_injective Q.s h1)
  · -- equator, upper
    obtain ⟨c, hc, hce⟩ := Q.equator_boundary hy h
    rw [Q.F_pos hy' h', hce] at he
    exact absurd he.symm (Q.upper_ne_boundary (ball_of_pos hy' h') hc)
  · -- upper, lower
    rw [Q.F_pos hy h, Q.F_neg' hy' h'] at he
    exact absurd he (Q.upper_ne_neg_upper (ball_of_pos hy h)
      (ball_of_pos (S0_neg hy') (by simp; linarith)))
  · -- upper, equator
    obtain ⟨c, hc, hce⟩ := Q.equator_boundary hy' h'
    rw [Q.F_pos hy h, hce] at he
    exact absurd he (Q.upper_ne_boundary (ball_of_pos hy h) hc)
  · -- upper, upper
    rw [Q.F_pos hy h, Q.F_pos hy' h'] at he
    exact S0_eq_of_aC hy hy' h.le h'.le
      (Q.upper_inj (ball_of_pos hy h) (ball_of_pos hy' h') he)
theorem f_injOn : InjOn Q.f S0 := fun x hx x' hx' h => by
  rw [Q.f_S0 hx, Q.f_S0 hx'] at h
  exact Q.F_injOn hx hx' h
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
def Tf (x : Phase) : Phase := ![-x 2, 0, x 0, 0]
def Mf (x : Phase) : Phase := ![x 0 * x 1, -(x 0 ^ 2 + x 2 ^ 2), x 1 * x 2, 0]
lemma Tf_tangent (x : Phase) : phaseDot x (Tf x) = 0 := by
  simp [phaseDot, Tf]; ring
lemma Mf_tangent {x : Phase} (hx : x ∈ S0) : phaseDot x (Mf x) = 0 := by
  have h3 := hx.2
  simp [phaseDot, Mf, h3]; ring
lemma lam_Mf (x : Phase) (hx3 : x 3 = 0) : phaseRadialContact x (Mf x) = 0 := by
  simp [phaseRadialContact, phaseSymplecticForm, Mf, hx3]; ring
lemma lam_Tf (x : Phase) (hx3 : x 3 = 0) :
    phaseRadialContact x (Tf x) = -(x 0 ^ 2 + x 2 ^ 2) / 2 := by
  simp [phaseRadialContact, phaseSymplecticForm, Tf, hx3]; ring
lemma Tf_neg (x : Phase) : Tf (-x) = -Tf x := by
  ext i; fin_cases i <;> simp [Tf]
lemma Mf_neg (x : Phase) : Mf (-x) = Mf x := by
  ext i; fin_cases i <;> simp [Mf]
lemma lam_char (f : Plane → Phase) (u : Plane) :
    phaseRadialContact (f u) (fderiv ℝ f u (diskCharacteristic f u)) = 0 := by
  have hv : diskCharacteristic f u = (diskCharacteristic f u 0) • planeCoordinateVector 0 +
      (diskCharacteristic f u 1) • planeCoordinateVector 1 := by
    ext i; fin_cases i <;> simp [planeCoordinateVector]
  rw [hv, map_add, map_smul, map_smul, lam_add, lam_smul, lam_smul]
  simp only [diskCharacteristic, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
namespace ConjData
lemma fderiv_curve {x : Phase} (hx : x ∈ S0) {c : ℝ → Phase} {v : Phase} {t₀ : ℝ}
    (hc : HasDerivAt c v t₀) (hc0 : c t₀ = x) (hcS : ∀ᶠ t in 𝓝 t₀, c t ∈ S0) {L : Phase}
    (hF : HasDerivAt (fun t => Q.F (c t)) L t₀) : fderiv ℝ Q.f x v = L := by
  have hf := ((Q.f_contDiffAt hx).differentiableAt (by simp)).hasFDerivAt
  have hf0 : HasFDerivAt Q.f (fderiv ℝ Q.f x) (c t₀) := by rw [hc0]; exact hf
  have h1 := hf0.comp_hasDerivAt t₀ hc
  refine h1.unique (hF.congr_of_eventuallyEq ?_)
  filter_upwards [hcS] with t ht
  exact Q.f_S0 ht
lemma fderiv_neg {x : Phase} (hx : x ∈ S0) {c : ℝ → Phase} {v : Phase}
    (hc : HasDerivAt c v 0) (hc0 : c 0 = x) (hcS : ∀ᶠ t in 𝓝 0, c t ∈ S0) :
    fderiv ℝ Q.f (-x) v = fderiv ℝ Q.f x v := by
  have hf := ((Q.f_contDiffAt hx).differentiableAt (by simp)).hasFDerivAt
  have hf0 : HasFDerivAt Q.f (fderiv ℝ Q.f x) (c 0) := by rw [hc0]; exact hf
  have h1 := hf0.comp_hasDerivAt (0 : ℝ) hc
  have hnc : HasDerivAt (fun t => -c t) (-v) 0 := hc.neg
  have hnx : -x ∈ S0 := S0_neg hx
  have hfn := ((Q.f_contDiffAt hnx).differentiableAt (by simp)).hasFDerivAt
  have hfn0 : HasFDerivAt Q.f (fderiv ℝ Q.f (-x)) ((fun t => -c t) 0) := by
    show HasFDerivAt Q.f (fderiv ℝ Q.f (-x)) (-c 0)
    rw [hc0]; exact hfn
  have h2 := hfn0.comp_hasDerivAt (0 : ℝ) hnc
  have h3 : HasDerivAt (fun t => Q.f (-c t)) (-fderiv ℝ Q.f x v) 0 := by
    refine h1.neg.congr_of_eventuallyEq ?_
    filter_upwards [hcS] with t ht
    show Q.f (-c t) = -Q.f (c t)
    rw [Q.f_odd ht]
  have h4 := h2.unique h3
  rw [map_neg] at h4
  exact neg_inj.1 h4
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
namespace ConjData
local notation "WW" => GF.W Q.X.D₂
def dF (u : ℂ) : ℝ := fderiv ℝ Q.LC.Fh u ((WW).X u)
lemma dF_pos {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) : 0 < Q.dF u := Q.LC.dFh_W hu0 hu1
lemma P_W {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    fderiv ℝ (Q.LC.P Q.s) u ((WW).X u) = (Q.dF u : ℂ) * Q.LC.P Q.s u := by
  have hP := ((Q.LC.P_contDiffAt_ne Q.s hu0 hu1).differentiableAt (by simp)).hasFDerivAt
  have hP0 : HasFDerivAt (Q.LC.P Q.s) (fderiv ℝ (Q.LC.P Q.s) u) ((WW).Fl 0 u) := by
    rw [(WW).Fl_zero]; exact hP
  have h1 := hP0.comp_hasDerivAt (0 : ℝ) ((WW).Fl_deriv u 0)
  rw [(WW).Fl_zero] at h1
  have hF := ((Q.LC.Fh_contDiffAt hu0 hu1).differentiableAt (by simp)).hasFDerivAt
  have hF0 : HasFDerivAt Q.LC.Fh (fderiv ℝ Q.LC.Fh u) ((WW).Fl 0 u) := by
    rw [(WW).Fl_zero]; exact hF
  have hFt : HasDerivAt (fun t => Q.LC.Fh ((WW).Fl t u)) (Q.dF u) 0 := by
    have := hF0.comp_hasDerivAt (0 : ℝ) ((WW).Fl_deriv u 0)
    rw [(WW).Fl_zero] at this
    exact this
  have hE : HasDerivAt (fun t => ((Real.exp (Q.LC.Fh ((WW).Fl t u)) : ℝ) : ℂ) * Θ Q.hcol Q.s u)
      (((Real.exp (Q.LC.Fh u) * Q.dF u : ℝ) : ℂ) * Θ Q.hcol Q.s u) 0 := by
    have h2 := (hFt.exp).ofReal_comp.mul_const (Θ Q.hcol Q.s u)
    beta_reduce at h2
    rw [(WW).Fl_zero] at h2
    exact h2
  have hev : (fun t => Q.LC.P Q.s ((WW).Fl t u)) =ᶠ[𝓝 0]
      fun t => ((Real.exp (Q.LC.Fh ((WW).Fl t u)) : ℝ) : ℂ) * Θ Q.hcol Q.s u := by
    filter_upwards with t
    rw [Q.LC.P_of_ne Q.s (GF.Fl_ne_zero Q.X.D₂ hu0 t), Θ, Θ,
      lab_flow Q.hcol hu0 hu1]
  have h3 := (hE.congr_of_eventuallyEq hev).unique h1
  rw [← h3, Q.LC.P_of_ne Q.s hu0]
  push_cast; ring
lemma Φ_radial {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (ha0 : a ≠ 0) :
    fderiv ℝ Q.Φ a a = ((Q.dF (Q.Φ a))⁻¹ : ℝ) • (WW).X (Q.Φ a) := by
  set u := Q.Φ a
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.1 (Q.hΦb a ha)
  have hu0 : u ≠ 0 := fun h => by
    have := Q.hPΦ a ha; rw [show Q.Φ a = 0 from h, Q.LC.P_zero] at this; exact ha0 this.symm
  have hPu : Q.LC.P Q.s u = a := Q.hPΦ a ha
  have hP := ((Q.LC.P_contDiffAt_ne Q.s hu0 hu1).differentiableAt (by simp)).hasFDerivAt
  have hΦ := ((Q.hΦs a ha).differentiableAt (by simp)).hasFDerivAt
  have hΦ' : HasFDerivAt Q.Φ (fderiv ℝ Q.Φ a) (Q.LC.P Q.s u) := by rw [hPu]; exact hΦ
  have hcomp := hΦ'.comp u hP
  have hid : (Q.Φ ∘ Q.LC.P Q.s) =ᶠ[𝓝 u] id := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hu1)] with v hv
    exact Q.hΦP v hv
  have hd := hcomp.congr_of_eventuallyEq hid.symm
  have hdid := hd.unique (hasFDerivAt_id u)
  have h1 := congrArg (fun L => L ((WW).X u)) hdid
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
  rw [Q.P_W hu0 hu1, hPu] at h1
  have hd0 := (Q.dF_pos hu0 hu1).ne'
  rw [← h1, ← Complex.real_smul, map_smul, smul_smul, inv_mul_cancel₀ hd0, one_smul]
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
def cross (p q : Plane) : ℝ := p 0 * q 1 - p 1 * q 0
lemma lam_cross (f : Plane → Phase) (u v : Plane) :
    phaseRadialContact (f u) (fderiv ℝ f u v) = cross (diskCharacteristic f u) v := by
  rw [map_plane (fderiv ℝ f u) v, lam_add, lam_smul, lam_smul]
  simp only [cross, diskCharacteristic, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring
lemma cross_map (M : Plane →L[ℝ] Plane) (p r : Plane) :
    cross (M p) (M r) = detP M * cross p r := by
  rw [map_plane M p, map_plane M r]
  simp only [cross, detP, mat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  try ring
lemma cross_eC_I (a : ℂ) : cross (eC a) (eC (Complex.I * a)) = ‖a‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [cross, eC_apply0, eC_apply1]
  try ring
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
namespace ConjData
local notation "WW" => GF.W Q.X.D₂
def DΦh (a : ℂ) : Plane →L[ℝ] Plane :=
  (eC : ℂ →L[ℝ] Plane).comp ((fderiv ℝ Q.Φ a).comp (eC.symm : Plane →L[ℝ] ℂ))
lemma DΦh_apply (a z : ℂ) : Q.DΦh a (eC z) = eC (fderiv ℝ Q.Φ a z) := by
  simp [DΦh]
lemma Φ_zero : Q.Φ 0 = 0 := by
  have := Q.hΦP 0 (mem_ball_self one_pos)
  rwa [Q.LC.P_zero] at this
lemma Φψ : ∀ᶠ w in 𝓝 (0 : ℂ), Q.Φ (Q.X.L.cc.ψ w) = w := by
  filter_upwards [Q.LC.P_eq_ψ Q.hs Q.he, isOpen_ball.mem_nhds (mem_ball_self one_pos)]
    with w hw hwb
  rw [← hw, Q.hΦP w hwb]
lemma det_DΦh_zero : detP (Q.DΦh 0) < 0 := by
  have h0W : eC (0 : ℂ) ∈ Q.X.L.cc.W := by simp; exact Q.X.L.cc.zero_mem
  have hψ := Q.X.L.cc.ψ_hasFDerivAt h0W
  have hψ0 : Q.X.L.cc.ψ 0 = 0 := Q.X.L.cc.ψ_zero
  have hΦ := ((Q.hΦs 0 (mem_ball_self one_pos)).differentiableAt (by simp)).hasFDerivAt
  have hΦ' : HasFDerivAt Q.Φ (fderiv ℝ Q.Φ 0) (Q.X.L.cc.ψ 0) := by rw [hψ0]; exact hΦ
  have hcomp := (hΦ'.comp (0 : ℂ) hψ).congr_of_eventuallyEq (Q.Φψ.mono fun w hw => hw.symm)
  have hid := hcomp.unique (hasFDerivAt_id (0 : ℂ))
  have hφ := Q.X.L.cc.det0
  have hmat : (Q.DΦh 0).comp (fderiv ℝ Q.X.L.cc.φ 0) = ContinuousLinearMap.id ℝ Plane := by
    ext1 v
    have := congrArg (fun L => L (eC.symm v)) hid
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe] at this
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, DΦh,
      ContinuousLinearEquiv.coe_coe]
    rw [show (0 : Plane) = eC 0 by simp] at *
    simp only [map_zero] at this ⊢
    have h2 := congrArg eC this
    rw [ContinuousLinearEquiv.apply_symm_apply] at h2
    simpa using h2
  have := congrArg detP hmat
  rw [detP_comp, detP_id] at this
  have hφ0 : detP (fderiv ℝ Q.X.L.cc.φ 0) < 0 := hφ
  nlinarith [sq_nonneg (detP (Q.DΦh 0))]
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
namespace ConjData
lemma DΦh_entry (a : ℂ) (i j : Fin 2) :
    mat (Q.DΦh a) i j = eC (fderiv ℝ Q.Φ a (eC.symm (planeCoordinateVector j))) i := by
  simp [mat, DΦh]
lemma detΦ_continuousAt {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ContinuousAt (fun a => detP (Q.DΦh a)) a := by
  have hd : ContinuousAt (fderiv ℝ Q.Φ) a :=
    ((Q.hΦs a ha).fderiv_right (m := 0) (by simp)).continuousAt
  have he : ∀ (i j : Fin 2), ContinuousAt (fun a => mat (Q.DΦh a) i j) a := fun i j => by
    simp only [DΦh_entry]
    exact ((continuous_apply i).comp eC.continuous).continuousAt.comp
      (hd.clm_apply continuousAt_const)
  simp only [detP]
  exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
lemma DΦ_DP {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    (fderiv ℝ Q.Φ a).comp (fderiv ℝ (Q.LC.P Q.s) (Q.Φ a)) = ContinuousLinearMap.id ℝ ℂ := by
  set u := Q.Φ a
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.1 (Q.hΦb a ha)
  have hPu : Q.LC.P Q.s u = a := Q.hPΦ a ha
  have hP := ((Q.LC.P_contDiffAt Q.hs Q.he hu1).differentiableAt (by simp)).hasFDerivAt
  have hΦ := ((Q.hΦs a ha).differentiableAt (by simp)).hasFDerivAt
  have hΦ' : HasFDerivAt Q.Φ (fderiv ℝ Q.Φ a) (Q.LC.P Q.s u) := by rw [hPu]; exact hΦ
  have hid : (Q.Φ ∘ Q.LC.P Q.s) =ᶠ[𝓝 u] id := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hu1)] with v hv
    exact Q.hΦP v hv
  exact ((hΦ'.comp u hP).congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id u)
lemma detΦ_ne {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : detP (Q.DΦh a) ≠ 0 := by
  intro h0
  set Pd : Plane →L[ℝ] Plane := (eC : ℂ →L[ℝ] Plane).comp
    ((fderiv ℝ (Q.LC.P Q.s) (Q.Φ a)).comp (eC.symm : Plane →L[ℝ] ℂ))
  have hc : (Q.DΦh a).comp Pd = ContinuousLinearMap.id ℝ Plane := by
    ext1 v
    have := congrArg (fun L => L (eC.symm v)) (Q.DΦ_DP ha)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    simp only [DΦh, Pd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.id_apply]
    rw [this, ContinuousLinearEquiv.apply_symm_apply]
  have := congrArg detP hc
  rw [detP_comp, detP_id, h0, zero_mul] at this
  exact zero_ne_one this
theorem detΦ_neg {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : detP (Q.DΦh a) < 0 := by
  by_contra hc
  push Not at hc
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * a ∈ ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff] at ha ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg a]
  have hcont : ContinuousOn (fun t : ℝ => detP (Q.DΦh ((t : ℂ) * a))) (Icc 0 1) := fun t ht =>
    (ContinuousAt.comp (g := fun a => detP (Q.DΦh a)) (f := fun t : ℝ => (t : ℂ) * a) (x := t)
      (Q.detΦ_continuousAt (hseg t ht))
      ((Complex.continuous_ofReal.mul continuous_const).continuousAt)).continuousWithinAt
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc zero_le_one hcont
    (show (0 : ℝ) ∈ Icc (detP (Q.DΦh ((0 : ℝ) * a))) (detP (Q.DΦh ((1 : ℝ) * a))) from
      ⟨by simp only [Complex.ofReal_zero, zero_mul]; exact Q.det_DΦh_zero.le,
        by simp only [Complex.ofReal_one, one_mul]; exact hc⟩)
  exact Q.detΦ_ne (hseg t ht) ht0
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
namespace ConjData
local notation "WW" => GF.W Q.X.D₂
def α (x v : Phase) : ℝ := phaseRadialContact (Q.f x) (fderiv ℝ Q.f x v)
lemma up_curve {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {γ : ℝ → ℂ} {γ' : ℂ} (hγ : HasDerivAt γ γ' 0)
    (hγ0 : γ 0 = a) :
    HasDerivAt (fun t => Q.X.D₂.disk (eC (Q.Φ (γ t))))
      (fderiv ℝ Q.X.D₂.disk (eC (Q.Φ a)) (eC (fderiv ℝ Q.Φ a γ'))) 0 := by
  have hu1 := mem_ball_zero_iff.1 (Q.hΦb a ha)
  have hΦ := ((Q.hΦs a ha).differentiableAt (by simp)).hasFDerivAt
  have hΦ0 : HasFDerivAt Q.Φ (fderiv ℝ Q.Φ a) (γ 0) := by rw [hγ0]; exact hΦ
  have hD := ((Q.X.D₂.smooth _ (mem_closedUnitDisk_eC.2 hu1.le)).differentiableAt
    (by simp)).hasFDerivAt
  have h1 := hΦ0.comp_hasDerivAt (0 : ℝ) hγ
  have h2 := (eC : ℂ →L[ℝ] Plane).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hD0 : HasFDerivAt Q.X.D₂.disk (fderiv ℝ Q.X.D₂.disk (eC (Q.Φ a)))
      ((fun t => eC (Q.Φ (γ t))) 0) := by simp only [hγ0]; exact hD
  exact hD0.comp_hasDerivAt (0 : ℝ) h2
lemma eC_Φ_radial {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (ha0 : a ≠ 0) :
    eC (fderiv ℝ Q.Φ a a) =
      ((Q.dF (Q.Φ a))⁻¹ * GF.χ (Q.Φ a)) • diskCharacteristic Q.X.D₂.disk (eC (Q.Φ a)) := by
  rw [Q.Φ_radial ha ha0, GF.W_X, smul_smul, map_smul]
  simp [Yc]
lemma upper_S0 {x : Phase} (hx : x ∈ S0) (h : 0 < x 1) : x 1 = Real.sqrt (1 - ‖aC x‖ ^ 2) :=
  y1_eq_sqrt hx h.le
theorem α_Mf_up {x : Phase} (hx : x ∈ S0) (h : 0 < x 1) : Q.α x (Mf x) = 0 := by
  set a := aC x
  have ha := ball_of_pos hx h
  by_cases ha0 : a = 0
  · have h0 : x 0 = 0 ∧ x 2 = 0 := by
      have := congrArg Complex.re ha0; have := congrArg Complex.im ha0
      simp [a, aC] at *; tauto
    have : Mf x = 0 := by ext i; fin_cases i <;> simp [Mf, h0.1, h0.2]
    rw [α, this, map_zero]; simp [phaseRadialContact, phaseSymplecticForm]
  have hx1 := upper_S0 hx h
  have hna : ‖a‖ ^ 2 < 1 := by have := normSq_aC hx; nlinarith
  set g : ℝ → ℝ := fun r => 1 - (1 + r) ^ 2 * ‖a‖ ^ 2
  have hg0 : g 0 = x 1 ^ 2 := by simp only [g]; rw [hx1, Real.sq_sqrt (by linarith)]; ring
  have hgd : HasDerivAt g (-(2 * ‖a‖ ^ 2)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2 |>.mul_const (‖a‖ ^ 2)
    have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub this
    exact h2.congr_deriv (by norm_num <;> ring)
  set c : ℝ → Phase := fun r => ![(1 + r) * a.re, Real.sqrt (g r), (1 + r) * a.im, 0]
  set v : Phase := ![a.re, -(‖a‖ ^ 2) / x 1, a.im, 0]
  have hsq : HasDerivAt (fun r => Real.sqrt (g r)) (-(‖a‖ ^ 2) / x 1) 0 := by
    have := hgd.sqrt (by rw [hg0]; positivity)
    refine this.congr_deriv ?_
    rw [hg0, Real.sqrt_sq h.le]; field_simp
  have hc : HasDerivAt c v 0 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [c, v] using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const a.re
    · exact hsq
    · simpa [c, v] using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const a.im
    · simpa [c, v] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hc0 : c 0 = x := by
    ext i; fin_cases i
    · simp [c, a, aC]
    · simp [c]; rw [hg0, Real.sqrt_sq h.le]
    · simp [c, a, aC]
    · simp [c]; exact hx.2.symm
  have hgpos : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < g r := by
    have hcont : ContinuousAt g 0 := hgd.continuousAt
    exact hcont.eventually (lt_mem_nhds (by rw [hg0]; positivity))
  have hcS : ∀ᶠ r in 𝓝 (0 : ℝ), c r ∈ S0 ∧ 0 < c r 1 := by
    filter_upwards [hgpos] with r hr
    refine ⟨⟨?_, by simp [c]⟩, by show 0 < Real.sqrt (g r); exact Real.sqrt_pos.2 hr⟩
    simp only [nrm, phaseDot, c]
    simp
    rw [Real.mul_self_sqrt hr.le]
    simp only [g]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have haC : ∀ r, aC (c r) = ((1 + r : ℝ) : ℂ) * a := fun r => by
    apply Complex.ext <;> simp [aC, c]
  have hcurve : HasDerivAt (fun r => ((1 + r : ℝ) : ℂ) * a) a 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).ofReal_comp).mul_const a
  have hup := Q.up_curve ha hcurve (by simp [a])
  have hF : HasDerivAt (fun r => Q.F (c r))
      (fderiv ℝ Q.X.D₂.disk (eC (Q.Φ a)) (eC (fderiv ℝ Q.Φ a a))) 0 := by
    refine hup.congr_of_eventuallyEq ?_
    filter_upwards [hcS] with r hr
    rw [Q.F_pos hr.1 hr.2, Fup, haC]
  have hfd := Q.fderiv_curve hx hc hc0 (hcS.mono fun r hr => hr.1) hF
  have hMf : Mf x = x 1 • v := by
    ext i; fin_cases i <;> simp [Mf, v, a, aC] <;> field_simp <;> ring_nf
    · rw [Complex.sq_norm, Complex.normSq_apply]; simp [aC]; ring
  rw [α, hMf, map_smul, hfd, lam_smul, Q.f_S0 hx, Q.F_pos hx h, Fup, Q.eC_Φ_radial ha ha0,
    map_smul, lam_smul, lam_char, mul_zero, mul_zero]
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
namespace ConjData
lemma cross_smul_left (k : ℝ) (p r : Plane) : cross (k • p) r = k * cross p r := by
  simp [cross]; ring
lemma rot_curve (a : ℂ) :
    HasDerivAt (fun θ : ℝ => Complex.exp (θ * Complex.I) * a) (Complex.I * a) 0 := by
  have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * Complex.I) Complex.I 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I
  have := (h1.cexp).mul_const a
  simpa using this
theorem α_Tf_up {x : Phase} (hx : x ∈ S0) (h : 0 < x 1) (ha0 : aC x ≠ 0) : Q.α x (Tf x) < 0 := by
  set a := aC x
  have ha := ball_of_pos hx h
  have hna : ‖a‖ ^ 2 + x 1 ^ 2 = 1 := by have := normSq_aC hx; linarith
  set ρ : ℝ → Phase := fun θ =>
    ![(Complex.exp (θ * Complex.I) * a).re, x 1, (Complex.exp (θ * Complex.I) * a).im, 0]
  have hrot := rot_curve a
  have hρ : HasDerivAt ρ (Tf x) 0 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hrot).congr_deriv
        (by simp [Tf, a, aC])
    · simpa [ρ, Tf] using hasDerivAt_const (0 : ℝ) (x 1)
    · exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hrot).congr_deriv
        (by simp [Tf, a, aC])
    · simpa [ρ, Tf] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hρ0 : ρ 0 = x := by
    ext i; fin_cases i
    · simp [ρ, a, aC]
    · simp [ρ]
    · simp [ρ, a, aC]
    · simp [ρ]; exact hx.2.symm
  have hρS : ∀ θ : ℝ, ρ θ ∈ S0 ∧ 0 < ρ θ 1 := fun θ => by
    have hn : ‖Complex.exp (θ * Complex.I) * a‖ = ‖a‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp only [ρ]
    generalize Complex.exp (θ * Complex.I) * a = z at hn ⊢
    have h2 := Complex.sq_norm z
    rw [hn, Complex.normSq_apply] at h2
    refine ⟨⟨?_, by simp⟩, by simp; exact h⟩
    simp [nrm, phaseDot]
    nlinarith
  have haC : ∀ θ, aC (ρ θ) = Complex.exp (θ * Complex.I) * a := fun θ => by
    apply Complex.ext <;> simp [aC, ρ]
  have hup := Q.up_curve ha hrot (by simp [a])
  have hF : HasDerivAt (fun θ => Q.F (ρ θ))
      (fderiv ℝ Q.X.D₂.disk (eC (Q.Φ a)) (eC (fderiv ℝ Q.Φ a (Complex.I * a)))) 0 := by
    refine hup.congr_of_eventuallyEq ?_
    filter_upwards with θ
    rw [Q.F_pos (hρS θ).1 (hρS θ).2, Fup, haC]
  have hfd := Q.fderiv_curve hx hρ hρ0 (Eventually.of_forall fun θ => (hρS θ).1) hF
  set u := Q.Φ a
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.1 (Q.hΦb a ha)
  have hu0 : u ≠ 0 := fun h0 => by
    have := Q.hPΦ a ha; rw [show Q.Φ a = 0 from h0, Q.LC.P_zero] at this; exact ha0 this.symm
  have hd := Q.dF_pos hu0 hu1
  have hχ := GF.χ_pos hu1
  have hrad := Q.eC_Φ_radial ha ha0
  set k := (Q.dF u)⁻¹ * GF.χ u
  have hk : 0 < k := mul_pos (inv_pos.2 hd) hχ
  have hchar : diskCharacteristic Q.X.D₂.disk (eC u) = k⁻¹ • eC (fderiv ℝ Q.Φ a a) := by
    rw [hrad, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  rw [α, hfd, Q.f_S0 hx, Q.F_pos hx h, Fup, lam_cross, hchar, cross_smul_left,
    ← Q.DΦh_apply, ← Q.DΦh_apply, cross_map, cross_eC_I]
  have hdet := Q.detΦ_neg ha
  have hna0 : 0 < ‖a‖ ^ 2 := by positivity
  have : 0 < k⁻¹ := inv_pos.2 hk
  have := mul_pos this hna0
  nlinarith
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
namespace BdLab
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
  {p : S.Params} (B : BdData p)
lemma H_X (s : ℝ) {w : ℂ} (hw : w ∈ Ao B) :
    ∃ k : ℝ, 0 < k ∧ fderiv ℝ (H B s) w (B.V.X w) = (k : ℂ) * gi s (B.OC.pt w) := by
  have hw0 := Ao_ne B hw
  have hcr := cross B hw.1.le hw.2.le
  have hHd := ((H_contDiffAt B s hw).differentiableAt (by simp)).hasFDerivAt
  have hN : HasDerivAt (fun t => ‖B.V.Fl t w‖) (fderiv ℝ norm w (B.V.X w)) 0 := by
    have h1 : HasFDerivAt norm (fderiv ℝ norm w) (B.V.Fl 0 w) := by
      rw [B.V.Fl_zero]
      exact ((contDiffAt_norm (n := ∞) ℝ hw0).differentiableAt (by simp)).hasFDerivAt
    have := h1.comp_hasDerivAt (0 : ℝ) (B.V.Fl_deriv w 0)
    rwa [B.V.Fl_zero] at this
  set k := fderiv ℝ norm w (B.V.X w)
  have hipX : 0 < ip (B.V.X w) w := lt_of_lt_of_le B.hc (B.ip_ge hw.1.le hw.2.le)
  have hk : 0 < k := by
    have h1 := hN.pow 2
    have h2 := DiskDyn.hasDerivAt_normSq_complex (B.V.Fl_deriv w 0)
    rw [B.V.Fl_zero] at h1 h2
    have := h1.unique h2
    norm_num at this
    have hn := norm_pos_iff.2 hw0
    nlinarith
  refine ⟨k, hk, ?_⟩
  have h1 : HasDerivAt (fun t => H B s (B.V.Fl t w)) (fderiv ℝ (H B s) w (B.V.X w)) 0 := by
    have hH0 : HasFDerivAt (H B s) (fderiv ℝ (H B s) w) (B.V.Fl 0 w) := by
      rw [B.V.Fl_zero]; exact hHd
    have := hH0.comp_hasDerivAt (0 : ℝ) (B.V.Fl_deriv w 0)
    rwa [B.V.Fl_zero] at this
  have h2 : HasDerivAt (fun t => H B s (B.V.Fl t w)) ((k : ℂ) * gi s (B.OC.pt w)) 0 := by
    have e : (fun t => H B s (B.V.Fl t w)) =
        fun t => ((‖B.V.Fl t w‖ : ℝ) : ℂ) * gi s (B.OC.pt w) := by
      funext t; rw [H, B.OC.pt_flow hcr]
    rw [e]
    exact (hN.ofReal_comp).mul_const _
  exact h1.unique h2
end BdLab
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
namespace ConjData
lemma DG_radial {a : ℂ} (ha : ‖a‖ = 1) :
    ∃ k : ℝ, 0 < k ∧ fderiv ℝ Q.G a a = (k⁻¹ : ℝ) • Q.X.B.V.X (gi Q.s a) := by
  have hη := Q.X.B.hη
  set w := gi Q.s a
  have hw : w ∈ BdLab.Ao Q.X.B := ⟨by rw [norm_gi, ha]; linarith, by rw [norm_gi, ha]; linarith⟩
  have hGa : Q.G a = w := Q.G_circle ha
  have hpt : Q.X.B.OC.pt w = w := by
    rw [LField.OutCircle.pt, Q.X.B.OC.time_eq (t := 0)
      (by rw [Q.X.B.V.Fl_zero]; show ‖w‖ = 1; rw [norm_gi, ha]), Q.X.B.V.Fl_zero]
  obtain ⟨k, hk, hX⟩ := BdLab.H_X Q.X.B Q.s hw
  rw [hpt, gi_gi] at hX
  have hHa : BdLab.H Q.X.B Q.s w = a := BdLab.H_circle Q.X.B Q.s ha
  have haε : a ∈ BdLab.Aε Q.ε := ⟨by rw [ha]; linarith [Q.hε], by rw [ha]; linarith [Q.hε]⟩
  obtain ⟨-, -, hGs, -, -⟩ := Q.hG a haε
  have hG := (hGs.differentiableAt (by simp)).hasFDerivAt
  have hG' : HasFDerivAt Q.G (fderiv ℝ Q.G a) (BdLab.H Q.X.B Q.s w) := by rw [hHa]; exact hG
  have hH := ((BdLab.H_contDiffAt Q.X.B Q.s hw).differentiableAt (by simp)).hasFDerivAt
  have hid : (Q.G ∘ BdLab.H Q.X.B Q.s) =ᶠ[𝓝 w] id := by
    filter_upwards [(BdLab.Ao_open Q.X.B).mem_nhds hw] with v hv
    exact Q.hGH v hv
  have hcomp := ((hG'.comp w hH).congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id w)
  have h1 := congrArg (fun L => L (Q.X.B.V.X w)) hcomp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
  rw [hX, ← Complex.real_smul, map_smul] at h1
  refine ⟨k, hk, ?_⟩
  rw [← h1, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
namespace ConjData
lemma lam_neg_neg (y v : Phase) : phaseRadialContact (-y) (-v) = phaseRadialContact y v := by
  simp [phaseRadialContact, phaseSymplecticForm]
lemma lam_neg_left (y v : Phase) : phaseRadialContact (-y) v = -phaseRadialContact y v := by
  simp [phaseRadialContact, phaseSymplecticForm]; ring
lemma tangent_curve {x v : Phase} (hx : x ∈ S0) (hv : phaseDot x v = 0) (hv3 : v 3 = 0) :
    HasDerivAt (fun t : ℝ => πS (x + t • v)) v 0 ∧ πS (x + (0 : ℝ) • v) = x ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), πS (x + t • v) ∈ S0 := by
  have he : ∀ t : ℝ, eP (x + t • v) = x + t • v := fun t => by
    ext i; fin_cases i <;> simp [eP, hx.2, hv3]
  refine ⟨?_, by rw [zero_smul, add_zero, πS_S0 hx], ?_⟩
  · have := ν_line hx.1 hv
    refine this.congr_of_eventuallyEq ?_
    filter_upwards with t
    rw [πS, he]
  · have hc : ContinuousAt (fun t : ℝ => nrm (eP (x + t • v))) 0 :=
      (nrm_contDiff.continuous.comp (eP_contDiff.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))).continuousAt
    have h0 : nrm (eP (x + (0 : ℝ) • v)) ≠ 0 := by
      rw [zero_smul, add_zero, eP_of_S0 hx, hx.1]; norm_num
    filter_upwards [hc.eventually (isOpen_ne.mem_nhds h0)] with t ht
    exact πS_mem ht
lemma fderiv_even {x v : Phase} (hx : x ∈ S0) (hv : phaseDot x v = 0) (hv3 : v 3 = 0) :
    fderiv ℝ Q.f (-x) v = fderiv ℝ Q.f x v := by
  obtain ⟨hc, hc0, hcS⟩ := tangent_curve hx hv hv3
  exact Q.fderiv_neg hx hc (by simpa using hc0) hcS
lemma α_neg_Mf {x : Phase} (hx : x ∈ S0) : Q.α (-x) (Mf (-x)) = -Q.α x (Mf x) := by
  rw [α, α, Mf_neg, Q.fderiv_even hx (Mf_tangent hx) (by simp [Mf]), Q.f_odd hx, lam_neg_left]
lemma α_neg_Tf {x : Phase} (hx : x ∈ S0) : Q.α (-x) (Tf (-x)) = Q.α x (Tf x) := by
  rw [α, α, Tf_neg, map_neg, Q.fderiv_even hx (Tf_tangent x) (by simp [Tf]), Q.f_odd hx,
    lam_neg_neg]
lemma equator_a {x : Phase} (hx : x ∈ S0) (h0 : x 1 = 0) : ‖aC x‖ = 1 := norm_aC_eq hx h0
theorem α_Mf_eq {x : Phase} (hx : x ∈ S0) (h0 : x 1 = 0) : Q.α x (Mf x) = 0 := by
  set a := aC x
  have ha : ‖a‖ = 1 := equator_a hx h0
  have hare : a.re ^ 2 + a.im ^ 2 = 1 := by
    have := Complex.sq_norm a; rw [ha, Complex.normSq_apply] at this; nlinarith
  set g : ℝ → ℝ := fun t => 1 - t ^ 2
  have hg : HasDerivAt (fun t => Real.sqrt (g t)) 0 0 := by
    have h1 : HasDerivAt g (-(2 * (0 : ℝ))) 0 := by
      have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).pow 2)
      exact this.congr_deriv (by simp)
    have := h1.sqrt (by simp [g])
    exact this.congr_deriv (by simp)
  set c : ℝ → Phase := fun t => ![Real.sqrt (g t) * a.re, t, Real.sqrt (g t) * a.im, 0]
  set e₁ : Phase := ![0, 1, 0, 0]
  have hc : HasDerivAt c e₁ 0 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [c, e₁] using hg.mul_const a.re
    · simpa [c, e₁] using hasDerivAt_id' (0 : ℝ)
    · simpa [c, e₁] using hg.mul_const a.im
    · simpa [c, e₁] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hc0 : c 0 = x := by
    ext i; fin_cases i
    · simp [c, g, a, aC]
    · simp [c, h0]
    · simp [c, g, a, aC]
    · simp [c]; exact hx.2.symm
  have hcS : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ S0 ∧ |t| < Q.εS ∧ |t| < 1 := by
    filter_upwards [(continuous_abs.continuousAt (x := (0 : ℝ))).eventually
      (gt_mem_nhds (show |(0 : ℝ)| < Q.εS by simpa using Q.hεS)),
      (continuous_abs.continuousAt (x := (0 : ℝ))).eventually
      (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))] with t ht ht1
    refine ⟨⟨?_, by simp [c]⟩, ht, ht1⟩
    have hgt : 0 ≤ g t := by simp only [g]; nlinarith [abs_lt.1 ht1, sq_abs t]
    simp only [nrm, phaseDot, c]
    simp
    have hs : Real.sqrt (g t) * Real.sqrt (g t) = 1 - t ^ 2 := Real.mul_self_sqrt hgt
    have e : Real.sqrt (g t) * a.re * (Real.sqrt (g t) * a.re) + t * t +
        Real.sqrt (g t) * a.im * (Real.sqrt (g t) * a.im) =
        (Real.sqrt (g t) * Real.sqrt (g t)) * (a.re ^ 2 + a.im ^ 2) + t ^ 2 := by ring
    rw [e, hs, hare]; ring
  have hvC : ∀ t, |t| < 1 → vC (c t) = ((1 - t : ℝ) : ℂ) * a := fun t ht => by
    have hgt : 0 < g t := by simp only [g]; nlinarith [abs_lt.1 ht, sq_abs t]
    have haC : aC (c t) = ((Real.sqrt (g t) : ℝ) : ℂ) * a := by
      apply Complex.ext <;> simp [aC, c]
    have hn : ‖aC (c t)‖ = Real.sqrt (g t) := by
      rw [haC, norm_mul, ha, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [vC, hn, haC, Complex.real_smul, ← mul_assoc]
    congr 1
    have : ((Real.sqrt (g t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hgt).ne'
    simp only [show c t 1 = t from rfl]
    push_cast; field_simp
  set w := gi Q.s a
  obtain ⟨k, hk, hDG⟩ := Q.DG_radial ha
  have haε : a ∈ BdLab.Aε Q.ε := ⟨by rw [ha]; linarith [Q.hε], by rw [ha]; linarith [Q.hε]⟩
  obtain ⟨-, -, hGs, -, -⟩ := Q.hG a haε
  have hGa : Q.G a = w := Q.G_circle ha
  have hw0 : w ≠ 0 := by
    intro h
    have := norm_gi Q.s a
    rw [show gi Q.s a = w from rfl, h, norm_zero, ha] at this
    norm_num at this
  have hlin : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ) * a) (-a) 0 := by
    have := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).ofReal_comp).mul_const a
    exact this.congr_deriv (by simp)
  have hG := (hGs.differentiableAt (by simp)).hasFDerivAt
  have hG0 : HasFDerivAt Q.G (fderiv ℝ Q.G a) ((fun t : ℝ => ((1 - t : ℝ) : ℂ) * a) 0) := by
    simpa using hG
  have hB := ((Bd_contDiffAt q Q.X.B.a (eC_ne hw0)).differentiableAt (by simp)).hasFDerivAt
  have hB0 : HasFDerivAt (Bd q Q.X.B.a) (fderiv ℝ (Bd q Q.X.B.a) (eC w))
      ((fun t : ℝ => eC (Q.G (((1 - t : ℝ) : ℂ) * a))) 0) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_zero, sub_zero, one_mul]
    rw [hGa]; exact hB
  have h1 := hB0.comp_hasDerivAt (0 : ℝ)
    ((eC : ℂ →L[ℝ] Plane).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hG0.comp_hasDerivAt (0 : ℝ) hlin))
  have hF : HasDerivAt (fun t => Q.F (c t))
      (fderiv ℝ (Bd q Q.X.B.a) (eC w) (eC (fderiv ℝ Q.G a (-a)))) 0 := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hcS] with t ht
    show Q.F (c t) = Bd q Q.X.B.a (eC (Q.G (((1 - t : ℝ) : ℂ) * a)))
    unfold F
    rw [if_pos (by simpa [c] using ht.2.1), Fband, hvC t ht.2.2]
  have hfd := Q.fderiv_curve hx hc hc0 (hcS.mono fun t ht => ht.1) hF
  have hMf : Mf x = -e₁ := by
    ext i; fin_cases i <;> simp [Mf, e₁, h0]
    have : x 0 ^ 2 + x 2 ^ 2 = 1 := by simpa [a, aC] using hare
    linarith
  have hX : Q.X.B.V.X w = Yc (Bd q Q.X.B.a) w := by
    have hwn : ‖w‖ = 1 := by rw [norm_gi, ha]
    exact BdLab.X_eq Q.X.B (by rw [hwn]; linarith [Q.X.B.hη]) (by rw [hwn]; linarith [Q.X.B.hη])
  have hvx : vC x = a := by
    rw [vC, h0]; show ((1 - 0) / ‖a‖ : ℝ) • a = a; rw [ha]; simp
  have hfx : Q.f x = Bd q Q.X.B.a (eC w) := by
    rw [Q.f_S0 hx, Q.F_zero h0, Fband, hvx, hGa]
  have hDG' : fderiv ℝ Q.G a a = k⁻¹ • Q.X.B.V.X w := hDG
  have hval : fderiv ℝ Q.f x (Mf x) =
      k⁻¹ • fderiv ℝ (Bd q Q.X.B.a) (eC w) (diskCharacteristic (Bd q Q.X.B.a) (eC w)) := by
    rw [hMf, map_neg, hfd, map_neg, map_neg, map_neg, neg_neg, hDG', hX, map_smul, map_smul]
    simp only [Yc, ContinuousLinearEquiv.apply_symm_apply]
  rw [α, hval, hfx, lam_smul, lam_char, mul_zero]
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
lemma eC_I_mul (z : ℂ) : eC (Complex.I * z) = circleTangent (eC z) := by
  ext i; fin_cases i <;> simp [circleTangent, eC_apply0, eC_apply1]
lemma gi_I_mul (s : ℝ) (z : ℂ) : gi s (Complex.I * z) = Complex.I * gi s z ∨
    gi s (Complex.I * z) = -(Complex.I * gi s z) := by
  by_cases h : s = 1
  · left; simp [gi, h]
  · right; simp [gi, h]
namespace ConjData
theorem α_Tf_eq_ne {x : Phase} (hx : x ∈ S0) (h0 : x 1 = 0) : Q.α x (Tf x) ≠ 0 := by
  set a := aC x
  have ha : ‖a‖ = 1 := norm_aC_eq hx h0
  set ρ : ℝ → Phase := fun θ =>
    ![(Complex.exp (θ * Complex.I) * a).re, 0, (Complex.exp (θ * Complex.I) * a).im, 0]
  have hrot := rot_curve a
  have hρ : HasDerivAt ρ (Tf x) 0 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hrot).congr_deriv
        (by simp [Tf, a, aC])
    · simpa [ρ, Tf] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hrot).congr_deriv
        (by simp [Tf, a, aC])
    · simpa [ρ, Tf] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hρ0 : ρ 0 = x := by
    ext i; fin_cases i
    · simp [ρ, a, aC]
    · simp [ρ, h0]
    · simp [ρ, a, aC]
    · simp [ρ]; exact hx.2.symm
  have hρS : ∀ θ : ℝ, ρ θ ∈ S0 ∧ ρ θ 1 = 0 := fun θ => by
    have hn : ‖Complex.exp (θ * Complex.I) * a‖ = 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ha]
    simp only [ρ]
    generalize Complex.exp (θ * Complex.I) * a = z at hn ⊢
    have h2 := Complex.sq_norm z
    rw [hn, Complex.normSq_apply] at h2
    refine ⟨⟨?_, by simp⟩, by simp⟩
    simp [nrm, phaseDot]
    nlinarith
  have haC : ∀ θ, aC (ρ θ) = Complex.exp (θ * Complex.I) * a := fun θ => by
    apply Complex.ext <;> simp [aC, ρ]
  set c := eC (gi Q.s a)
  have hc : c ∈ unitCircle := mem_unitCircle_eC.2 (by rw [norm_gi, ha])
  have hD := ((D.smooth c (unitCircle_sub hc)).differentiableAt (by simp)).hasFDerivAt
  have hgi : HasDerivAt (fun θ : ℝ => eC (gi Q.s (Complex.exp (θ * Complex.I) * a)))
      (eC (gi Q.s (Complex.I * a))) 0 := by
    have h1 := (giL Q.s).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hrot
    have h2 := (eC : ℂ →L[ℝ] Plane).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)).congr_deriv ?_
    · simp [giL_apply]
    · simp [giL_apply]
  have hD0 : HasFDerivAt D.disk (fderiv ℝ D.disk c)
      ((fun θ : ℝ => eC (gi Q.s (Complex.exp (θ * Complex.I) * a))) 0) := by
    simpa [c] using hD
  have hF : HasDerivAt (fun θ => Q.F (ρ θ)) (fderiv ℝ D.disk c (eC (gi Q.s (Complex.I * a)))) 0 := by
    refine (hD0.comp_hasDerivAt (0 : ℝ) hgi).congr_of_eventuallyEq ?_
    filter_upwards with θ
    rw [Q.F_equator (hρS θ).1 (hρS θ).2, haC]; rfl
  have hfd := Q.fderiv_curve hx hρ hρ0 (Eventually.of_forall fun θ => (hρS θ).1) hF
  have hpos := D.positive_boundary c hc
  rw [α, hfd, Q.f_S0 hx, Q.F_equator hx h0]
  rcases gi_I_mul Q.s a with h | h
  · rw [h, eC_I_mul]; exact hpos.ne'
  · rw [h, map_neg, eC_I_mul, map_neg]
    simp only [phaseRadialContact, phaseSymplecticForm] at hpos ⊢
    simp at hpos ⊢; intro h'; linarith
lemma lam_continuous : Continuous fun p : Phase × Phase => phaseRadialContact p.1 p.2 := by
  unfold phaseRadialContact phaseSymplecticForm; fun_prop
lemma Tf_continuous : Continuous Tf := by
  unfold Tf; refine continuous_pi fun i => ?_; fin_cases i <;> simp <;> fun_prop
lemma α_Tf_continuousAt {x : Phase} (hx : x ∈ S0) : ContinuousAt (fun y => Q.α y (Tf y)) x := by
  have hf := (Q.f_contDiffAt hx).continuousAt
  have hdf : ContinuousAt (fderiv ℝ Q.f) x :=
    ((Q.f_contDiffAt hx).fderiv_right (m := 0) (by simp)).continuousAt
  show ContinuousAt (fun y => phaseRadialContact (Q.f y) (fderiv ℝ Q.f y (Tf y))) x
  exact ContinuousAt.comp (g := fun p : Phase × Phase => phaseRadialContact p.1 p.2)
    (f := fun y => (Q.f y, fderiv ℝ Q.f y (Tf y))) lam_continuous.continuousAt
    (hf.prodMk (hdf.clm_apply Tf_continuous.continuousAt))
theorem α_Tf_neg {x : Phase} (hx : x ∈ S0) (h1 : |x 1| < 1) : Q.α x (Tf x) < 0 := by
  have hne : aC x ≠ 0 := aC_ne hx h1
  rcases lt_trichotomy (x 1) 0 with h | h | h
  · have hnx := S0_neg hx
    have h' := Q.α_neg_Tf hnx
    rw [neg_neg] at h'
    rw [h']
    exact Q.α_Tf_up hnx (by simp; linarith) (by rw [aC_neg]; exact neg_ne_zero.2 hne)
  · -- continuity from the upper hemisphere
    set e₁ : Phase := ![0, 1, 0, 0]
    have hv : phaseDot x e₁ = 0 := by simp [phaseDot, e₁, h]
    obtain ⟨hc, hc0, hcS⟩ := tangent_curve hx hv (by simp [e₁])
    have hc0' : πS (x + (0 : ℝ) • e₁) = x := hc0
    have hg : ContinuousAt (fun t : ℝ => Q.α (πS (x + t • e₁)) (Tf (πS (x + t • e₁)))) 0 :=
      ContinuousAt.comp_of_eq (g := fun y => Q.α y (Tf y)) (Q.α_Tf_continuousAt hx)
        hc.continuousAt hc0'
    have hc1 : ∀ t : ℝ, 0 < t → 0 < πS (x + t • e₁) 1 := fun t ht => by
      have he : eP (x + t • e₁) = x + t • e₁ := by
        ext i; fin_cases i <;> simp [eP, e₁, hx.2]
      have hn : 0 < nrm (x + t • e₁) := by
        have : nrm (x + t • e₁) = 1 + t ^ 2 := by
          have h3 := hx.1
          simp only [nrm, phaseDot] at h3 ⊢
          simp [e₁, h] at h3 ⊢
          nlinarith
        rw [this]; positivity
      rw [πS, he, ν, Pi.smul_apply, smul_eq_mul]
      have h4 : (x + t • e₁) 1 = t := by simp [e₁, h]
      rw [h4]
      exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 hn)) ht
    have hlt1 : ∀ᶠ t in 𝓝 (0 : ℝ), |πS (x + t • e₁) 1| < 1 := by
      have hcc : ContinuousAt (fun t : ℝ => |πS (x + t • e₁) 1|) 0 :=
        ContinuousAt.comp_of_eq (g := fun y : Phase => |y 1|)
          (continuous_abs.comp (continuous_apply (1 : Fin 4))).continuousAt hc.continuousAt hc0'
      exact hcc.eventually (gt_mem_nhds (by
        show |πS (x + (0 : ℝ) • e₁) 1| < 1
        rw [hc0', h, abs_zero]; exact one_pos))
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        Q.α (πS (x + t • e₁)) (Tf (πS (x + t • e₁))) < 0 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hcS, nhdsWithin_le_nhds hlt1]
        with t ht htS htl
      exact Q.α_Tf_up htS (hc1 t ht) (aC_ne htS htl)
    have hle : Q.α x (Tf x) ≤ 0 := by
      have hlim := hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [hc0'] at hlim
      exact le_of_tendsto hlim (hpos.mono fun t ht => ht.le)
    exact lt_of_le_of_ne hle (Q.α_Tf_eq_ne hx h)
  · exact Q.α_Tf_up hx h hne
theorem α_Mf {x : Phase} (hx : x ∈ S0) : Q.α x (Mf x) = 0 := by
  rcases lt_trichotomy (x 1) 0 with h | h | h
  · have hnx := S0_neg hx
    have h' := Q.α_neg_Mf hnx
    rw [neg_neg] at h'
    rw [h', Q.α_Mf_up hnx (by simp; linarith), neg_zero]
  · exact Q.α_Mf_eq hx h
  · exact Q.α_Mf_up hx h
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
lemma LuFun_dot (p y v : Phase) : phaseDot (LuFun p y) (LuFun p v) = nrm p * phaseDot y v := by
  simp only [phaseDot, nrm, LuFun]; simp; ring
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
namespace ConjData
def c₀ : Phase := Q.X.D₂.disk 0
lemma nrm_c₀ : nrm Q.c₀ = 1 := CenterChart.nrm_p (D := Q.X.D₂)
theorem F_pole : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ S0, ‖aC y‖ < δ → Q.F y = Lu Q.c₀ y := by
  have hΦc : ContinuousAt Q.Φ 0 := (Q.hΦs 0 (mem_ball_self one_pos)).continuousAt
  have h0W : eC (0 : ℂ) ∈ Q.X.L.cc.W := by simp; exact Q.X.L.cc.zero_mem
  have hW : {w : ℂ | eC w ∈ Q.X.L.cc.W} ∈ 𝓝 (0 : ℂ) :=
    (Q.X.L.cc.Wopen.preimage eC.continuous).mem_nhds h0W
  have hPψ := Q.LC.P_eq_ψ Q.hs Q.he
  have hev : ∀ᶠ a in 𝓝 (0 : ℂ), eC (Q.Φ a) ∈ Q.X.L.cc.W ∧
      Q.LC.P Q.s (Q.Φ a) = Q.X.L.cc.ψ (Q.Φ a) := by
    have h1 : Tendsto Q.Φ (𝓝 0) (𝓝 0) := by
      have := hΦc.tendsto; rwa [Q.Φ_zero] at this
    exact (h1.eventually hW).and (h1.eventually hPψ)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min δ₁ 1
  refine ⟨δ, lt_min hδ₁ one_pos, fun y hy hδ => ?_⟩
  have hδ1 : ‖aC y‖ < δ₁ := lt_of_lt_of_le hδ (min_le_left _ _)
  have hδ2 : ‖aC y‖ < 1 := lt_of_lt_of_le hδ (min_le_right _ _)
  have key : ∀ z ∈ S0, 0 < z 1 → ‖aC z‖ < δ₁ → Q.F z = Lu Q.c₀ z := by
    intro z hz hz1 hzδ
    have hab := ball_of_pos hz hz1
    obtain ⟨hzW, hzP⟩ := hball (by rw [dist_zero_right]; exact hzδ)
    have hψ : Q.X.L.cc.ψ (Q.Φ (aC z)) = aC z := by rw [← hzP, Q.hPΦ _ hab]
    have hφ : Q.X.L.cc.φ (eC (Q.Φ (aC z))) = eC (aC z) := by
      have := congrArg eC hψ
      rwa [CenterChart.ψ, ContinuousLinearEquiv.apply_symm_apply] at this
    rw [Q.F_pos hz hz1, Fup, Q.X.L.cc.eq _ hzW, hφ, model_aC hz hz1.le]
    rfl
  rcases lt_trichotomy (y 1) 0 with h | h | h
  · have hny := S0_neg hy
    rw [Q.F_neg' hy h, ← Q.F_pos hny (by simp; linarith),
      key (-y) hny (by simp; linarith) (by rw [aC_neg, norm_neg]; exact hδ1), map_neg, neg_neg]
  · have := norm_aC_eq hy h; linarith
  · exact key y hy h hδ1
lemma πS_fderiv_tangent {x w : Phase} (hx : x ∈ S0) (hw : phaseDot x w = 0) (hw3 : w 3 = 0) :
    fderiv ℝ πS x w = w := by
  obtain ⟨hc, hc0, -⟩ := tangent_curve hx hw hw3
  have hπ := ((πS_contDiffAt hx).differentiableAt (by simp)).hasFDerivAt
  have hπ0 : HasFDerivAt πS (fderiv ℝ πS x) (x + (0 : ℝ) • w) := by simpa using hπ
  have hline : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have h1 := HasFDerivAt.comp_hasDerivAt (l := πS) (f := fun t : ℝ => x + t • w) (0 : ℝ) hπ0 hline
  exact h1.unique hc
theorem α_pole {δ : ℝ} (hδ : ∀ y ∈ S0, ‖aC y‖ < δ → Q.F y = Lu Q.c₀ y) {x w : Phase} (hx : x ∈ S0)
    (hxδ : ‖aC x‖ < δ) (hw : phaseDot x w = 0) (hw3 : w 3 = 0) :
    Q.α x w = phaseRadialContact x w := by
  have hev : Q.f =ᶠ[𝓝 x] fun x' => Lu Q.c₀ (πS x') := by
    have hc : ContinuousAt (fun x' => ‖aC (πS x')‖) x :=
      ((aC_contDiff.continuous.norm).continuousAt).comp (πS_contDiffAt hx).continuousAt
    filter_upwards [ev_S0 hx, hc.eventually (gt_mem_nhds
      (show ‖aC (πS x)‖ < δ by rw [πS_S0 hx]; exact hxδ))]
      with x' h1 h2
    exact hδ _ h1 h2
  have hπ := ((πS_contDiffAt hx).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (fun x' => Lu Q.c₀ (πS x')) ((Lu Q.c₀).comp (fderiv ℝ πS x)) x :=
    (Lu Q.c₀).hasFDerivAt.comp x hπ
  rw [α, hev.fderiv_eq, hd.fderiv, hev.eq_of_nhds]
  simp only [ContinuousLinearMap.comp_apply, πS_S0 hx, πS_fderiv_tangent hx hw hw3, Lu_apply,
    LuFun_lam, Q.nrm_c₀, one_mul]
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
lemma tangent_decomp {x w : Phase} (hx : x ∈ S0) (hw : phaseDot x w = 0) (hw3 : w 3 = 0) :
    (x 0 ^ 2 + x 2 ^ 2) • w = phaseDot w (Tf x) • Tf x + phaseDot w (Mf x) • Mf x := by
  have hn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h := hx.1; have h3 := hx.2
    simp only [nrm, phaseDot] at h
    simp [h3] at h; nlinarith
  have hd : x 0 * w 0 + x 1 * w 1 + x 2 * w 2 = 0 := by
    have h3 := hx.2
    simp only [phaseDot] at hw
    simp [h3] at hw; linarith
  ext i; fin_cases i
  · simp [phaseDot, Tf, Mf, hw3]
    linear_combination (x 0 * (x 0 ^ 2 + x 2 ^ 2)) * hd -
      (x 0 * (w 0 * x 0 + w 2 * x 2)) * hn
  · simp [phaseDot, Tf, Mf, hw3]
    linear_combination ((x 0 ^ 2 + x 2 ^ 2) * x 1) * hd - ((x 0 ^ 2 + x 2 ^ 2) * w 1) * hn
  · simp [phaseDot, Tf, Mf, hw3]
    linear_combination (x 2 * (x 0 ^ 2 + x 2 ^ 2)) * hd -
      (x 2 * (w 0 * x 0 + w 2 * x 2)) * hn
  · simp [Tf, Mf, hw3]
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
namespace ConjData
lemma α_add (x v w : Phase) : Q.α x (v + w) = Q.α x v + Q.α x w := by
  rw [α, α, α, map_add, lam_add]
lemma α_smul (x : Phase) (r : ℝ) (v : Phase) : Q.α x (r • v) = r * Q.α x v := by
  rw [α, α, map_smul, lam_smul]
theorem form_tangent {x w : Phase} (hx : x ∈ S0) (h1 : |x 1| < 1) (hw : phaseDot x w = 0)
    (hw3 : w 3 = 0) {h : ℝ} (hh : h * Q.α x (Tf x) = phaseRadialContact x (Tf x)) :
    phaseRadialContact x w = h * Q.α x w := by
  have hr : 0 < x 0 ^ 2 + x 2 ^ 2 := by
    have := normSq_aC hx
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    simp only [aC] at this
    have : x 1 ^ 2 < 1 := by nlinarith [abs_lt.1 h1, sq_abs (x 1)]
    nlinarith
  have hdec := tangent_decomp hx hw hw3
  have hlam := congrArg (phaseRadialContact x) hdec
  rw [lam_smul, lam_add, lam_smul, lam_smul, lam_Mf x hx.2, mul_zero, add_zero] at hlam
  have hα := congrArg (Q.α x) hdec
  rw [Q.α_smul, Q.α_add, Q.α_smul, Q.α_smul, Q.α_Mf hx, mul_zero, add_zero] at hα
  have : (x 0 ^ 2 + x 2 ^ 2) * (phaseRadialContact x w - h * Q.α x w) = 0 := by
    rw [mul_sub, hlam, ← mul_assoc, mul_comm _ h, mul_assoc, hα, ← hh]; ring
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
namespace ConjData
def δp : ℝ := Classical.choose Q.F_pole
lemma δp_pos : 0 < Q.δp := (Classical.choose_spec Q.F_pole).1
lemma F_pole' {y : Phase} (hy : y ∈ S0) (h : ‖aC y‖ < Q.δp) : Q.F y = Lu Q.c₀ y :=
  (Classical.choose_spec Q.F_pole).2 y hy h
def hS (y : Phase) : ℝ := phaseRadialContact y (Tf y) / Q.α y (Tf y)
open Classical in
def h (x : Phase) : ℝ := if ‖aC (πS x)‖ < Q.δp / 2 then 1 else Q.hS (πS x)
lemma lam_Tf_ne {y : Phase} (hy : y ∈ S0) (h0 : aC y ≠ 0) : phaseRadialContact y (Tf y) ≠ 0 := by
  rw [lam_Tf y hy.2]
  have : 0 < y 0 ^ 2 + y 2 ^ 2 := by
    have h1 := norm_pos_iff.2 h0
    have h2 : ‖aC y‖ ^ 2 = y 0 ^ 2 + y 2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [aC]; ring
    rw [← h2]; positivity
  linarith
lemma abs1_of_aC {y : Phase} (hy : y ∈ S0) (h0 : aC y ≠ 0) : |y 1| < 1 := by
  have h1 := norm_pos_iff.2 h0
  have h2 := normSq_aC hy
  rw [abs_lt]; constructor <;> nlinarith [sq_nonneg (y 1)]
lemma α_Tf_pole {y : Phase} (hy : y ∈ S0) (h : ‖aC y‖ < Q.δp) :
    Q.α y (Tf y) = phaseRadialContact y (Tf y) :=
  Q.α_pole (fun z hz hzδ => Q.F_pole' hz hzδ) hy h (Tf_tangent y) (by simp [Tf])
lemma hS_pole {y : Phase} (hy : y ∈ S0) (h1 : Q.δp / 2 ≤ ‖aC y‖) (h2 : ‖aC y‖ < Q.δp) :
    Q.hS y = 1 := by
  have h0 : aC y ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith [Q.δp_pos]
  rw [hS, Q.α_Tf_pole hy h2, div_self (lam_Tf_ne hy h0)]
lemma h_S0 {x : Phase} (hx : x ∈ S0) :
    Q.h x = if ‖aC x‖ < Q.δp / 2 then 1 else Q.hS x := by
  rw [h, πS_S0 hx]
theorem h_contDiffAt {x : Phase} (hx : x ∈ S0) : ContDiffAt ℝ ∞ Q.h x := by
  have hc : ContinuousAt (fun x' => ‖aC (πS x')‖) x :=
    ((aC_contDiff.continuous.norm).continuousAt).comp (πS_contDiffAt hx).continuousAt
  have hδ := Q.δp_pos
  rcases lt_or_ge ‖aC x‖ Q.δp with hlt | hge
  · -- near a pole: `h = 1`
    refine contDiffAt_const (c := (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [ev_S0 hx, hc.eventually (gt_mem_nhds
      (show ‖aC (πS x)‖ < Q.δp by rw [πS_S0 hx]; exact hlt))] with x' h1 h2
    rw [h]
    split_ifs with h3
    · rfl
    · exact Q.hS_pole h1 (not_lt.1 h3) h2
  · -- away from the poles
    have hx0 : aC x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hge; linarith
    have h1 := abs1_of_aC hx hx0
    have hden := (Q.α_Tf_neg hx h1).ne
    have hf := Q.f_contDiffAt hx
    have hdf : ContDiffAt ℝ ∞ (fderiv ℝ Q.f) x := hf.fderiv_right (m := ∞) (by simp)
    have hT : ContDiff ℝ ∞ Tf := by
      unfold Tf; refine contDiff_pi.2 fun i => ?_; fin_cases i <;> simp <;> fun_prop
    have hlam : ContDiff ℝ ∞ fun p : Phase × Phase => phaseRadialContact p.1 p.2 := by
      unfold phaseRadialContact phaseSymplecticForm; fun_prop
    have hnum : ContDiffAt ℝ ∞ (fun y => phaseRadialContact y (Tf y)) x :=
      hlam.contDiffAt.comp x (contDiffAt_id.prodMk hT.contDiffAt)
    have hα : ContDiffAt ℝ ∞ (fun y => Q.α y (Tf y)) x := by
      show ContDiffAt ℝ ∞ (fun y => phaseRadialContact (Q.f y) (fderiv ℝ Q.f y (Tf y))) x
      exact hlam.contDiffAt.comp x (hf.prodMk (hdf.clm_apply hT.contDiffAt))
    have hS_s : ContDiffAt ℝ ∞ Q.hS x := hnum.div hα hden
    have hS' : ContDiffAt ℝ ∞ Q.hS (πS x) := by rw [πS_S0 hx]; exact hS_s
    refine (hS'.comp x (πS_contDiffAt hx)).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (lt_mem_nhds
      (show Q.δp / 2 < ‖aC (πS x)‖ by rw [πS_S0 hx]; linarith))] with x' h2
    rw [h, if_neg (not_lt.2 h2.le)]; rfl
theorem h_pos {x : Phase} (hx : x ∈ S0) : 0 < Q.h x := by
  rw [Q.h_S0 hx]
  split_ifs with h1
  · exact one_pos
  · have hx0 : aC x ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1; linarith [Q.δp_pos]
    have hα := Q.α_Tf_neg hx (abs1_of_aC hx hx0)
    have hl : phaseRadialContact x (Tf x) < 0 := by
      rw [lam_Tf x hx.2]
      have h2 := norm_pos_iff.2 hx0
      have h3 : ‖aC x‖ ^ 2 = x 0 ^ 2 + x 2 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [aC]; ring
      have : 0 < x 0 ^ 2 + x 2 ^ 2 := by rw [← h3]; positivity
      linarith
    exact div_pos_of_neg_of_neg hl hα
theorem h_even {x : Phase} (hx : x ∈ S0) : Q.h (-x) = Q.h x := by
  rw [Q.h_S0 (S0_neg hx), Q.h_S0 hx, aC_neg, norm_neg]
  split_ifs
  · rfl
  · rw [hS, hS, Q.α_neg_Tf hx, Tf_neg, lam_neg_neg]
theorem h_form {x w : Phase} (hx : x ∈ S0) (hw : phaseDot x w = 0) (hw3 : w 3 = 0) :
    phaseRadialContact x w = Q.h x * Q.α x w := by
  rw [Q.h_S0 hx]
  split_ifs with h1
  · rw [one_mul, Q.α_pole (fun z hz hzδ => Q.F_pole' hz hzδ) hx (by linarith [Q.δp_pos]) hw hw3]
  · have hx0 : aC x ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1; linarith [Q.δp_pos]
    have hx1 := abs1_of_aC hx hx0
    refine Q.form_tangent hx hx1 hw hw3 ?_
    rw [hS, div_mul_cancel₀ _ (Q.α_Tf_neg hx hx1).ne]
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit Twist
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
  (p : S.Params) (a : ℝ)
def kv (v : Plane) : Phase := mkq (nz v) ((a * (1 - rad v)) • S.τP p.σr (nz v))
lemma τP_ne {x : Plane} (hx : x ∈ unitCircle) : S.τP p.σr x ≠ 0 := by
  intro h
  have := S.norm_τS hx (σb := p.σr) ⟨p.hσr.1, p.hσr.2.le⟩
  have h2 : S.τS p.σr x = 0 := by
    have := congrArg eC.symm h
    simpa [CollarData.τP] using this
  rw [h2, norm_zero] at this; norm_num at this
theorem Bd_fderiv_injective_circle (ha : 0 < a) {v₀ : Plane} (hv : v₀ ∈ unitCircle) :
    Function.Injective (fderiv ℝ (Bd p a) v₀) := by
  have hv1 : planeNormSq v₀ = 1 := hv
  have hv0 : v₀ ≠ 0 := fun h => by rw [h] at hv1; simp [planeNormSq] at hv1
  have hnz : nz v₀ = v₀ := nz_of_unit hv1
  have hrad : rad v₀ = 1 := Exit.rad_circle hv
  have hq₀ : kv p a v₀ = mkq v₀ 0 := by simp [kv, hnz, hrad]
  obtain ⟨ε, hε, hU⟩ := tube_product D
  have hqU : kv p a v₀ ∈ (tube D).U := by
    rw [hq₀]; exact hU v₀ hv 0 (by simp [planeNormSq]; exact hε)
  have hTinj := Tm_fderiv_injective hqU
  have hσr : p.σr ∈ Ioo 0 S.σmax := p.hσr
  have hn : planeNormSq v₀ ≠ 0 := by rw [hv1]; norm_num
  have hnzc : ContDiffAt ℝ ∞ nz v₀ := nz_contDiffAt hn
  have hτ : ContDiffAt ℝ ∞ (S.τP p.σr) (nz v₀) := by
    rw [hnz]
    exact eC.contDiff.contDiffAt.comp v₀ (S.τS_contDiffAt p.hσr hv)
  have hkv : ContDiffAt ℝ ∞ (kv p a) v₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun v => ((nz v, (a * (1 - rad v)) • S.τP p.σr (nz v)) :
        Plane × Plane)) v₀ :=
      hnzc.prodMk ((contDiffAt_const.mul (contDiffAt_const.sub (rad_contDiffAt hv0))).smul
        (hτ.comp v₀ hnzc))
    exact mkqL.contDiff.contDiffAt.comp v₀ h1
  have hkd := (hkv.differentiableAt (by simp)).hasFDerivAt
  have hTd := ((Tm_contDiffAt (tknot D) ((tube D).shell_ne hqU)).differentiableAt
    (by simp)).hasFDerivAt
  have hBd : fderiv ℝ (Bd p a) v₀ = (fderiv ℝ (Tm D.disk) (kv p a v₀)).comp
      (fderiv ℝ (kv p a) v₀) := (hTd.comp v₀ hkd).fderiv
  have hrad_d : fderiv ℝ (kv p a) v₀ v₀ = mkq 0 ((-a) • S.τP p.σr v₀) := by
    have hc : HasDerivAt (fun s : ℝ => (1 + s) • v₀) v₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const v₀
    have hkd0 : HasFDerivAt (kv p a) (fderiv ℝ (kv p a) v₀) ((fun s : ℝ => (1 + s) • v₀) 0) := by
      simpa using hkd
    have h1 := hkd0.comp_hasDerivAt (0 : ℝ) hc
    have h2 : HasDerivAt (fun s : ℝ => mkqL (v₀, (-a * s) • S.τP p.σr v₀))
        (mkqL (0, (-a) • S.τP p.σr v₀)) 0 := by
      have h3 : HasDerivAt (fun s : ℝ => ((v₀, (-a * s) • S.τP p.σr v₀) : Plane × Plane))
          (0, (-a) • S.τP p.σr v₀) 0 := by
        refine (hasDerivAt_const (0 : ℝ) v₀).prodMk ?_
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-a)).smul_const (S.τP p.σr v₀)
      exact mkqL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    have hev : (fun s : ℝ => kv p a ((1 + s) • v₀)) =ᶠ[𝓝 0]
        fun s : ℝ => mkqL (v₀, (-a * s) • S.τP p.σr v₀) := by
      filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
      have hs' : 0 < 1 + s := by linarith
      rw [mkqL_apply, kv, nz_smul hs', hnz, rad_smul hs'.le, hrad]
      congr 2; ring
    have := (h2.congr_of_eventuallyEq hev).unique h1
    rw [← this, mkqL_apply]
  have htan_d : fderiv ℝ (kv p a) v₀ (Jp v₀) = mkq (Jp v₀) 0 := by
    have hc : HasDerivAt (fun s : ℝ => rot s v₀) (Jp v₀) 0 := by
      have := rot_curve_hasDerivAt (hasDerivAt_id (0 : ℝ)) v₀
      simpa [rot_zero] using this
    have hkd0 : HasFDerivAt (kv p a) (fderiv ℝ (kv p a) v₀) ((fun s : ℝ => rot s v₀) 0) := by
      simpa [rot_zero] using hkd
    have h1 := hkd0.comp_hasDerivAt (0 : ℝ) hc
    have h2 : HasDerivAt (fun s : ℝ => mkqL (rot s v₀, 0)) (mkqL (Jp v₀, 0)) 0 :=
      mkqL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc.prodMk (hasDerivAt_const (0 : ℝ) (0 : Plane)))
    have hev : (fun s : ℝ => kv p a (rot s v₀)) =ᶠ[𝓝 0] fun s : ℝ => mkqL (rot s v₀, 0) := by
      filter_upwards with s
      have hu : planeNormSq (rot s v₀) = 1 := by rw [planeNormSq_rot, hv1]
      rw [mkqL_apply, kv, nz_of_unit hu, Exit.rad_circle (show rot s v₀ ∈ unitCircle from hu)]
      simp
    have := (h2.congr_of_eventuallyEq hev).unique h1
    rw [← this, mkqL_apply]
  rw [hBd]
  intro d₁ d₂ hd
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hd
  have hk := hTinj hd
  have hdec := decomp_basis hn (d₁ - d₂)
  have h0 : fderiv ℝ (kv p a) v₀ (d₁ - d₂) = 0 := by rw [map_sub, hk, sub_self]
  rw [hdec, map_add, map_smul, map_smul, hrad_d, htan_d] at h0
  set c₁ := pdot (d₁ - d₂) v₀ / planeNormSq v₀
  set c₂ := pdot (d₁ - d₂) (Jp v₀) / planeNormSq v₀
  have hpP : ∀ (x n : Plane) (c : ℝ), pP (c • mkq x n) = c • x := fun x n c => by
    ext i; fin_cases i <;> simp [pP, mkq]
  have hnP : ∀ (x n : Plane) (c : ℝ), nP (c • mkq x n) = c • n := fun x n c => by
    ext i; fin_cases i <;> simp [nP, mkq]
  have hpp : pP (c₁ • mkq 0 ((-a) • S.τP p.σr v₀) + c₂ • mkq (Jp v₀) 0) = 0 := by
    rw [h0]; ext i; fin_cases i <;> simp [pP]
  have hnn' : nP (c₁ • mkq 0 ((-a) • S.τP p.σr v₀) + c₂ • mkq (Jp v₀) 0) = 0 := by
    rw [h0]; ext i; fin_cases i <;> simp [nP]
  have hpP_add : ∀ y z : Phase, pP (y + z) = pP y + pP z := fun y z => by
    ext i; fin_cases i <;> simp [pP]
  have hnP_add : ∀ y z : Phase, nP (y + z) = nP y + nP z := fun y z => by
    ext i; fin_cases i <;> simp [nP]
  rw [hpP_add, hpP, hpP, smul_zero, zero_add] at hpp
  rw [hnP_add, hnP, hnP, smul_zero, add_zero, smul_smul] at hnn'
  have hJ0 : Jp v₀ ≠ 0 := fun h => by
    have := congrArg (fun w => w 0) h; have h' := congrArg (fun w => w 1) h
    simp [Jp] at this h'; rw [show v₀ = 0 by ext i; fin_cases i <;> simp [this, h']] at hv1
    simp [planeNormSq] at hv1
  have hc₂ : c₂ = 0 := (smul_eq_zero.1 hpp).resolve_right hJ0
  have hc₁ : c₁ = 0 := by
    rcases smul_eq_zero.1 hnn' with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact h'
      · linarith
    · exact absurd h (τP_ne p hv)
  have : d₁ - d₂ = 0 := by rw [hdec, hc₁, hc₂, zero_smul, zero_smul, add_zero]
  exact sub_eq_zero.1 this
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
namespace ConjData
lemma Φ_ne {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (ha0 : a ≠ 0) : Q.Φ a ≠ 0 := by
  intro h
  have := Q.hPΦ a ha
  rw [h, LyapConst.P_zero] at this
  exact ha0 this.symm
theorem fderiv_Mf_up {x : Phase} (hx : x ∈ S0) (h : 0 < x 1) (ha0 : aC x ≠ 0) :
    fderiv ℝ Q.f x (Mf x) = x 1 • (((Q.dF (Q.Φ (aC x)))⁻¹ * GF.χ (Q.Φ (aC x))) •
      fderiv ℝ Q.X.D₂.disk (eC (Q.Φ (aC x)))
        (diskCharacteristic Q.X.D₂.disk (eC (Q.Φ (aC x))))) := by
  set a := aC x
  have ha := ball_of_pos hx h
  have hx1 := upper_S0 hx h
  have hna : ‖a‖ ^ 2 < 1 := by have := normSq_aC hx; nlinarith
  set g : ℝ → ℝ := fun r => 1 - (1 + r) ^ 2 * ‖a‖ ^ 2
  have hg0 : g 0 = x 1 ^ 2 := by simp only [g]; rw [hx1, Real.sq_sqrt (by linarith)]; ring
  have hgd : HasDerivAt g (-(2 * ‖a‖ ^ 2)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2 |>.mul_const (‖a‖ ^ 2)
    have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub this
    exact h2.congr_deriv (by norm_num <;> ring)
  set c : ℝ → Phase := fun r => ![(1 + r) * a.re, Real.sqrt (g r), (1 + r) * a.im, 0]
  set v : Phase := ![a.re, -(‖a‖ ^ 2) / x 1, a.im, 0]
  have hsq : HasDerivAt (fun r => Real.sqrt (g r)) (-(‖a‖ ^ 2) / x 1) 0 := by
    have := hgd.sqrt (by rw [hg0]; positivity)
    refine this.congr_deriv ?_
    rw [hg0, Real.sqrt_sq h.le]; field_simp
  have hc : HasDerivAt c v 0 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [c, v] using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const a.re
    · exact hsq
    · simpa [c, v] using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const a.im
    · simpa [c, v] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hc0 : c 0 = x := by
    ext i; fin_cases i
    · simp [c, a, aC]
    · simp [c]; rw [hg0, Real.sqrt_sq h.le]
    · simp [c, a, aC]
    · simp [c]; exact hx.2.symm
  have hgpos : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < g r := by
    have hcont : ContinuousAt g 0 := hgd.continuousAt
    exact hcont.eventually (lt_mem_nhds (by rw [hg0]; positivity))
  have hcS : ∀ᶠ r in 𝓝 (0 : ℝ), c r ∈ S0 ∧ 0 < c r 1 := by
    filter_upwards [hgpos] with r hr
    refine ⟨⟨?_, by simp [c]⟩, by show 0 < Real.sqrt (g r); exact Real.sqrt_pos.2 hr⟩
    simp only [nrm, phaseDot, c]
    simp
    rw [Real.mul_self_sqrt hr.le]
    simp only [g]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have haC : ∀ r, aC (c r) = ((1 + r : ℝ) : ℂ) * a := fun r => by
    apply Complex.ext <;> simp [aC, c]
  have hcurve : HasDerivAt (fun r => ((1 + r : ℝ) : ℂ) * a) a 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).ofReal_comp).mul_const a
  have hup := Q.up_curve ha hcurve (by simp [a])
  have hF : HasDerivAt (fun r => Q.F (c r))
      (fderiv ℝ Q.X.D₂.disk (eC (Q.Φ a)) (eC (fderiv ℝ Q.Φ a a))) 0 := by
    refine hup.congr_of_eventuallyEq ?_
    filter_upwards [hcS] with r hr
    rw [Q.F_pos hr.1 hr.2, Fup, haC]
  have hfd := Q.fderiv_curve hx hc hc0 (hcS.mono fun r hr => hr.1) hF
  have hMf : Mf x = x 1 • v := by
    ext i; fin_cases i <;> simp [Mf, v, a, aC] <;> field_simp <;> ring_nf
    · rw [Complex.sq_norm, Complex.normSq_apply]; simp [aC]; ring
  rw [hMf, map_smul, hfd, Q.eC_Φ_radial ha ha0, map_smul]
theorem Df_Mf_up_ne {x : Phase} (hx : x ∈ S0) (h : 0 < x 1) (h1 : x 1 < 1) :
    fderiv ℝ Q.f x (Mf x) ≠ 0 := by
  have ha0 : aC x ≠ 0 := aC_ne hx (by rw [abs_of_pos h]; exact h1)
  have ha := ball_of_pos hx h
  have hΦb := mem_ball_zero_iff.1 (Q.hΦb _ ha)
  have hΦ0 := Q.Φ_ne ha ha0
  rw [Q.fderiv_Mf_up hx h ha0]
  have hk : ((Q.dF (Q.Φ (aC x)))⁻¹ * GF.χ (Q.Φ (aC x))) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Q.dF_pos hΦ0 hΦb).ne') (GF.χ_pos hΦb).ne'
  refine smul_ne_zero h.ne' (smul_ne_zero hk ?_)
  intro h0
  have hinj := Q.X.D₂.immersion _ (mem_closedUnitDisk_eC.2 hΦb.le)
  have hc0 : diskCharacteristic Q.X.D₂.disk (eC (Q.Φ (aC x))) = 0 :=
    hinj (h0.trans (map_zero _).symm)
  apply DiskDyn.Yc_ne (D := Q.X.D₂) hΦ0 hΦb
  simp [Yc, hc0]
theorem fderiv_Mf_eq {x : Phase} (hx : x ∈ S0) (h0 : x 1 = 0) :
    ∃ k : ℝ, 0 < k ∧ fderiv ℝ Q.f x (Mf x) = k⁻¹ • fderiv ℝ (Bd q Q.X.B.a) (eC (gi Q.s (aC x)))
      (diskCharacteristic (Bd q Q.X.B.a) (eC (gi Q.s (aC x)))) := by
  set a := aC x
  have ha : ‖a‖ = 1 := equator_a hx h0
  have hare : a.re ^ 2 + a.im ^ 2 = 1 := by
    have := Complex.sq_norm a; rw [ha, Complex.normSq_apply] at this; nlinarith
  set g : ℝ → ℝ := fun t => 1 - t ^ 2
  have hg : HasDerivAt (fun t => Real.sqrt (g t)) 0 0 := by
    have h1 : HasDerivAt g (-(2 * (0 : ℝ))) 0 := by
      have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).pow 2)
      exact this.congr_deriv (by simp)
    have := h1.sqrt (by simp [g])
    exact this.congr_deriv (by simp)
  set c : ℝ → Phase := fun t => ![Real.sqrt (g t) * a.re, t, Real.sqrt (g t) * a.im, 0]
  set e₁ : Phase := ![0, 1, 0, 0]
  have hc : HasDerivAt c e₁ 0 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [c, e₁] using hg.mul_const a.re
    · simpa [c, e₁] using hasDerivAt_id' (0 : ℝ)
    · simpa [c, e₁] using hg.mul_const a.im
    · simpa [c, e₁] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hc0 : c 0 = x := by
    ext i; fin_cases i
    · simp [c, g, a, aC]
    · simp [c, h0]
    · simp [c, g, a, aC]
    · simp [c]; exact hx.2.symm
  have hcS : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ S0 ∧ |t| < Q.εS ∧ |t| < 1 := by
    filter_upwards [(continuous_abs.continuousAt (x := (0 : ℝ))).eventually
      (gt_mem_nhds (show |(0 : ℝ)| < Q.εS by simpa using Q.hεS)),
      (continuous_abs.continuousAt (x := (0 : ℝ))).eventually
      (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))] with t ht ht1
    refine ⟨⟨?_, by simp [c]⟩, ht, ht1⟩
    have hgt : 0 ≤ g t := by simp only [g]; nlinarith [abs_lt.1 ht1, sq_abs t]
    simp only [nrm, phaseDot, c]
    simp
    have hs : Real.sqrt (g t) * Real.sqrt (g t) = 1 - t ^ 2 := Real.mul_self_sqrt hgt
    have e : Real.sqrt (g t) * a.re * (Real.sqrt (g t) * a.re) + t * t +
        Real.sqrt (g t) * a.im * (Real.sqrt (g t) * a.im) =
        (Real.sqrt (g t) * Real.sqrt (g t)) * (a.re ^ 2 + a.im ^ 2) + t ^ 2 := by ring
    rw [e, hs, hare]; ring
  have hvC : ∀ t, |t| < 1 → vC (c t) = ((1 - t : ℝ) : ℂ) * a := fun t ht => by
    have hgt : 0 < g t := by simp only [g]; nlinarith [abs_lt.1 ht, sq_abs t]
    have haC : aC (c t) = ((Real.sqrt (g t) : ℝ) : ℂ) * a := by
      apply Complex.ext <;> simp [aC, c]
    have hn : ‖aC (c t)‖ = Real.sqrt (g t) := by
      rw [haC, norm_mul, ha, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [vC, hn, haC, Complex.real_smul, ← mul_assoc]
    congr 1
    have : ((Real.sqrt (g t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hgt).ne'
    simp only [show c t 1 = t from rfl]
    push_cast; field_simp
  set w := gi Q.s a
  obtain ⟨k, hk, hDG⟩ := Q.DG_radial ha
  have haε : a ∈ BdLab.Aε Q.ε := ⟨by rw [ha]; linarith [Q.hε], by rw [ha]; linarith [Q.hε]⟩
  obtain ⟨-, -, hGs, -, -⟩ := Q.hG a haε
  have hGa : Q.G a = w := Q.G_circle ha
  have hw0 : w ≠ 0 := by
    intro h
    have := norm_gi Q.s a
    rw [show gi Q.s a = w from rfl, h, norm_zero, ha] at this
    norm_num at this
  have hlin : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ) * a) (-a) 0 := by
    have := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).ofReal_comp).mul_const a
    exact this.congr_deriv (by simp)
  have hG := (hGs.differentiableAt (by simp)).hasFDerivAt
  have hG0 : HasFDerivAt Q.G (fderiv ℝ Q.G a) ((fun t : ℝ => ((1 - t : ℝ) : ℂ) * a) 0) := by
    simpa using hG
  have hB := ((Bd_contDiffAt q Q.X.B.a (eC_ne hw0)).differentiableAt (by simp)).hasFDerivAt
  have hB0 : HasFDerivAt (Bd q Q.X.B.a) (fderiv ℝ (Bd q Q.X.B.a) (eC w))
      ((fun t : ℝ => eC (Q.G (((1 - t : ℝ) : ℂ) * a))) 0) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_zero, sub_zero, one_mul]
    rw [hGa]; exact hB
  have h1 := hB0.comp_hasDerivAt (0 : ℝ)
    ((eC : ℂ →L[ℝ] Plane).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hG0.comp_hasDerivAt (0 : ℝ) hlin))
  have hF : HasDerivAt (fun t => Q.F (c t))
      (fderiv ℝ (Bd q Q.X.B.a) (eC w) (eC (fderiv ℝ Q.G a (-a)))) 0 := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hcS] with t ht
    show Q.F (c t) = Bd q Q.X.B.a (eC (Q.G (((1 - t : ℝ) : ℂ) * a)))
    unfold F
    rw [if_pos (by simpa [c] using ht.2.1), Fband, hvC t ht.2.2]
  have hfd := Q.fderiv_curve hx hc hc0 (hcS.mono fun t ht => ht.1) hF
  have hMf : Mf x = -e₁ := by
    ext i; fin_cases i <;> simp [Mf, e₁, h0]
    have : x 0 ^ 2 + x 2 ^ 2 = 1 := by simpa [a, aC] using hare
    linarith
  have hX : Q.X.B.V.X w = Yc (Bd q Q.X.B.a) w := by
    have hwn : ‖w‖ = 1 := by rw [norm_gi, ha]
    exact BdLab.X_eq Q.X.B (by rw [hwn]; linarith [Q.X.B.hη]) (by rw [hwn]; linarith [Q.X.B.hη])
  have hvx : vC x = a := by
    rw [vC, h0]; show ((1 - 0) / ‖a‖ : ℝ) • a = a; rw [ha]; simp
  have hfx : Q.f x = Bd q Q.X.B.a (eC w) := by
    rw [Q.f_S0 hx, Q.F_zero h0, Fband, hvx, hGa]
  have hDG' : fderiv ℝ Q.G a a = k⁻¹ • Q.X.B.V.X w := hDG
  have hval : fderiv ℝ Q.f x (Mf x) =
      k⁻¹ • fderiv ℝ (Bd q Q.X.B.a) (eC w) (diskCharacteristic (Bd q Q.X.B.a) (eC w)) := by
    rw [hMf, map_neg, hfd, map_neg, map_neg, map_neg, neg_neg, hDG', hX, map_smul, map_smul]
    simp only [Yc, ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨k, hk, hval⟩
theorem Df_Mf_eq_ne {x : Phase} (hx : x ∈ S0) (h0 : x 1 = 0) :
    fderiv ℝ Q.f x (Mf x) ≠ 0 := by
  obtain ⟨k, hk, hv⟩ := Q.fderiv_Mf_eq hx h0
  have ha : ‖aC x‖ = 1 := equator_a hx h0
  have hw : ‖gi Q.s (aC x)‖ = 1 := by rw [norm_gi, ha]
  have hwC : eC (gi Q.s (aC x)) ∈ unitCircle := mem_unitCircle_eC.2 hw
  rw [hv]
  refine smul_ne_zero (inv_ne_zero hk.ne') ?_
  intro h
  have hinj := Bd_fderiv_injective_circle q Q.X.B.a Q.X.B.ha hwC
  have hc0 : diskCharacteristic (Bd q Q.X.B.a) (eC (gi Q.s (aC x))) = 0 :=
    hinj (h.trans (map_zero _).symm)
  have hpos := ip_Yc_Bd_pos q Q.X.B.a hw
  simp [Yc, hc0, ip] at hpos
theorem Df_Mf_ne {x : Phase} (hx : x ∈ S0) (h1 : |x 1| < 1) : fderiv ℝ Q.f x (Mf x) ≠ 0 := by
  rcases lt_trichotomy (x 1) 0 with h | h | h
  · have hx' := S0_neg hx
    have hpos : 0 < (-x) 1 := by simp; linarith
    have hlt : (-x) 1 < 1 := by simp; linarith [(abs_lt.1 h1).1]
    have := Q.Df_Mf_up_ne hx' hpos hlt
    rwa [← Q.fderiv_even hx' (Mf_tangent hx') (by simp [Mf]), neg_neg, Mf_neg] at this
  · exact Q.Df_Mf_eq_ne hx h
  · exact Q.Df_Mf_up_ne hx h (lt_of_abs_lt h1)
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
def cr3 (a b c : Phase) : Phase :=
  ![det4 a b c ![1, 0, 0, 0], det4 a b c ![0, 1, 0, 0], det4 a b c ![0, 0, 1, 0],
    det4 a b c ![0, 0, 0, 1]]
lemma det4_cr3 (a b c d : Phase) : det4 a b c d = phaseDot (cr3 a b c) d := by
  simp [cr3, det4, phaseDot]; ring
lemma cr3_dot_a (a b c : Phase) : phaseDot (cr3 a b c) a = 0 := by
  rw [← det4_cr3]; simp [det4]; ring
lemma cr3_dot_b (a b c : Phase) : phaseDot (cr3 a b c) b = 0 := by
  rw [← det4_cr3]; simp [det4]; ring
lemma cr3_neg (a b c : Phase) : cr3 (-a) (-b) c = cr3 a b c := by
  ext i; fin_cases i <;> simp [cr3, det4] <;> ring
lemma nrm_cr3 (a b c : Phase) : nrm (cr3 a b c) =
    nrm a * nrm b * nrm c + 2 * phaseDot a b * phaseDot b c * phaseDot a c -
      nrm a * phaseDot b c ^ 2 - nrm b * phaseDot a c ^ 2 - nrm c * phaseDot a b ^ 2 := by
  simp only [nrm, phaseDot, cr3, det4]; simp; ring
lemma nrm_cr3_frame {a b c : Phase} (ha : nrm a = 1) (hb : phaseDot a b = 0)
    (hc : phaseDot a c = 0) : nrm (cr3 a b c) = nrm b * nrm c - phaseDot b c ^ 2 := by
  rw [nrm_cr3, ha, hb, hc]; ring
lemma lam_comb (y b c : Phase) (r s : ℝ) :
    phaseRadialContact y (r • b - s • c) = r * phaseRadialContact y b - s * phaseRadialContact y c := by
  simp [phaseRadialContact, phaseSymplecticForm]; ring
lemma gram_pos {y b c : Phase} (hc : c ≠ 0) (hb : phaseRadialContact y b ≠ 0)
    (hc0 : phaseRadialContact y c = 0) : 0 < nrm b * nrm c - phaseDot b c ^ 2 := by
  set w := nrm c • b - phaseDot b c • c
  have hnc : 0 < nrm c := Twist.nrm_pos_of_ne fun h => hc (nrm_eq_zero h)
  have hw : w ≠ 0 := by
    intro h
    have := lam_comb y b c (nrm c) (phaseDot b c)
    rw [show nrm c • b - phaseDot b c • c = w from rfl, h, hc0, mul_zero, sub_zero] at this
    have h0 : phaseRadialContact y 0 = 0 := by simp [phaseRadialContact, phaseSymplecticForm]
    rw [h0] at this
    exact mul_ne_zero hnc.ne' hb this.symm
  have hnw : 0 < nrm w := Twist.nrm_pos_of_ne fun h => hw (nrm_eq_zero h)
  have e : nrm w = nrm c * (nrm b * nrm c - phaseDot b c ^ 2) := by
    simp only [w, nrm, phaseDot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e] at hnw
  exact pos_of_mul_pos_right hnw hnc.le
lemma detL_Lu (p : Phase) : detL (Lu p) = nrm p ^ 2 := by
  simp only [detL, Lu_apply, LuFun, det4, nrm, phaseDot]; simp; ring
lemma det4_frame {x : Phase} (hx : x ∈ S0) :
    det4 x (Tf x) (Mf x) dB = x 0 ^ 2 + x 2 ^ 2 := by
  have h1 : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 = 1 := hx.1
  have h3 : x 3 = 0 := hx.2
  simp [det4, Tf, Mf, dB, h3]
  rw [h3] at h1
  linear_combination (x 0 ^ 2 + x 2 ^ 2) * h1
lemma det4_linear (a b c d e : Phase) (r s : ℝ) :
    det4 a b c (r • d + s • e) = r * det4 a b c d + s * det4 a b c e := by
  simp only [det4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma cr3_contDiff : ContDiff ℝ ∞ fun p : Phase × Phase × Phase => cr3 p.1 p.2.1 p.2.2 := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [cr3] <;> simp <;> unfold det4 <;> fun_prop
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
namespace ConjData
lemma f_eq_Lu_near {x : Phase} (hx : x ∈ S0) (hxδ : ‖aC x‖ < Q.δp) :
    Q.f =ᶠ[𝓝 x] fun x' => Lu Q.c₀ (πS x') := by
  have hc : ContinuousAt (fun x' => ‖aC (πS x')‖) x :=
    ((aC_contDiff.continuous.norm).continuousAt).comp (πS_contDiffAt hx).continuousAt
  filter_upwards [ev_S0 hx, hc.eventually (gt_mem_nhds
    (show ‖aC (πS x)‖ < Q.δp by rw [πS_S0 hx]; exact hxδ))] with x' h1 h2
  exact Q.F_pole' h1 h2
lemma f_pole {x : Phase} (hx : x ∈ S0) (hxδ : ‖aC x‖ < Q.δp) : Q.f x = Lu Q.c₀ x := by
  rw [(Q.f_eq_Lu_near hx hxδ).eq_of_nhds, πS_S0 hx]
lemma fderiv_pole {x w : Phase} (hx : x ∈ S0) (hxδ : ‖aC x‖ < Q.δp) (hw : phaseDot x w = 0)
    (hw3 : w 3 = 0) : fderiv ℝ Q.f x w = Lu Q.c₀ w := by
  have hπ := ((πS_contDiffAt hx).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (fun x' => Lu Q.c₀ (πS x')) ((Lu Q.c₀).comp (fderiv ℝ πS x)) x :=
    (Lu Q.c₀).hasFDerivAt.comp x hπ
  rw [(Q.f_eq_Lu_near hx hxδ).fderiv_eq, hd.fderiv, ContinuousLinearMap.comp_apply,
    πS_fderiv_tangent hx hw hw3]
lemma f_nrm {x : Phase} (hx : x ∈ S0) : nrm (Q.f x) = 1 := by
  rw [Q.f_S0 hx]; exact (mem_sphere_iff _).1 (Q.F_sphere hx)
lemma dot_f_Df {x w : Phase} (hx : x ∈ S0) (hw : phaseDot x w = 0) (hw3 : w 3 = 0) :
    phaseDot (Q.f x) (fderiv ℝ Q.f x w) = 0 := by
  obtain ⟨hc, hc0, hcS⟩ := tangent_curve hx hw hw3
  have hf := ((Q.f_contDiffAt hx).differentiableAt (by simp)).hasFDerivAt
  have hf0 : HasFDerivAt Q.f (fderiv ℝ Q.f x) ((fun t : ℝ => πS (x + t • w)) 0) := by
    simp only; rw [hc0]; exact hf
  have h1 := hf0.comp_hasDerivAt (0 : ℝ) hc
  have h2 := nrm_hasDerivAt_comp h1
  have h3 : HasDerivAt (fun t : ℝ => nrm ((Q.f ∘ fun t : ℝ => πS (x + t • w)) t)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hcS] with t ht
    show nrm (Q.f (πS (x + t • w))) = 1
    rw [← πS_S0 ht]; exact Q.f_nrm ht |>.trans rfl |> fun h => by rw [πS_S0 ht]; exact h
  have := h2.unique h3
  simp only [Function.comp, hc0] at this
  linarith
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
lemma conv_eq {β A B c : ℝ} (hA : β ≠ 0 → A = c) (hB : 1 - β ≠ 0 → B = c) :
    β * A + (1 - β) * B = c := by
  by_cases h1 : β = 0
  · rw [h1, zero_mul, zero_add, sub_zero, one_mul]; exact hB (by rw [h1]; norm_num)
  · by_cases h2 : 1 - β = 0
    · rw [h2, zero_mul, add_zero, show β = 1 by linarith, one_mul]
      exact hA (by linarith)
    · rw [hA h1, hB h2]; ring
lemma conv_pos {β A B : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (hA : β ≠ 0 → 0 < A)
    (hB : 1 - β ≠ 0 → 0 < B) : 0 < β * A + (1 - β) * B := by
  by_cases e1 : β = 0
  · rw [e1, zero_mul, zero_add, sub_zero, one_mul]; exact hB (by rw [e1]; norm_num)
  · have hA' := hA e1
    have hβ : 0 < β := lt_of_le_of_ne h0 (Ne.symm e1)
    by_cases e2 : 1 - β = 0
    · rw [e2, zero_mul, add_zero]; exact mul_pos hβ hA'
    · have hB' := hB e2
      have : 0 < 1 - β := lt_of_le_of_ne (by linarith) (Ne.symm e2)
      nlinarith [mul_pos hβ hA', mul_pos this hB']
lemma sq_norm_aC (y : Phase) : ‖aC y‖ ^ 2 = y 0 ^ 2 + y 2 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [aC]; ring
lemma Tf_contDiff : ContDiff ℝ ∞ Tf := by
  unfold Tf; refine contDiff_pi.2 fun i => ?_; fin_cases i <;> simp <;> fun_prop
lemma Mf_contDiff : ContDiff ℝ ∞ Mf := by
  unfold Mf; refine contDiff_pi.2 fun i => ?_; fin_cases i <;> simp <;> fun_prop
lemma lam_contDiff : ContDiff ℝ ∞ fun p : Phase × Phase => phaseRadialContact p.1 p.2 := by
  unfold phaseRadialContact phaseSymplecticForm; fun_prop
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
namespace ConjData
def Af (y : Phase) : Phase := fderiv ℝ Q.f y (Tf y)
def Bf (y : Phase) : Phase := fderiv ℝ Q.f y (Mf y)
def νS (y : Phase) : Phase := cr3 (Q.f y) (Q.Af y) (Q.Bf y)
def cval (y : Phase) : ℝ := phaseRadialContact y dB / Q.h y
def τN (y : Phase) : ℝ := (Q.cval y - phaseRadialContact (Q.f y) (Q.νS y)) / Q.α y (Tf y)
def Ngen (y : Phase) : Phase := Q.νS y + Q.τN y • Q.Af y
def βN (y : Phase) : ℝ := cut ((Q.δp / 4) ^ 2) ((Q.δp / 2) ^ 2) (y 0 ^ 2 + y 2 ^ 2)
def Npole : Phase := Lu Q.c₀ dB
def N (y : Phase) : Phase := Q.βN y • Q.Npole + (1 - Q.βN y) • Q.Ngen y
lemma α_Tf_eq (y : Phase) : Q.α y (Tf y) = phaseRadialContact (Q.f y) (Q.Af y) := rfl
lemma δ_lt : (Q.δp / 4) ^ 2 < (Q.δp / 2) ^ 2 := by
  have := Q.δp_pos; nlinarith
lemma βN_nonneg (y : Phase) : 0 ≤ Q.βN y := cut_nonneg _ _ _
lemma βN_le_one (y : Phase) : Q.βN y ≤ 1 := cut_le_one _ _ _
lemma βN_contDiff : ContDiff ℝ ∞ Q.βN :=
  (cut_contDiff _ _).comp (by fun_prop)
lemma βN_neg (y : Phase) : Q.βN (-y) = Q.βN y := by simp [βN]
lemma polar_of_βN {y : Phase} (h : Q.βN y ≠ 0) : ‖aC y‖ < Q.δp / 2 := by
  have hlt : y 0 ^ 2 + y 2 ^ 2 < (Q.δp / 2) ^ 2 := by
    by_contra h'
    exact h (cut_zero Q.δ_lt (not_lt.1 h'))
  have hδ := Q.δp_pos
  rw [← sq_norm_aC] at hlt
  exact (abs_lt_of_sq_lt_sq' hlt (by positivity)).2
lemma off_of_βN {y : Phase} (h : 1 - Q.βN y ≠ 0) : (Q.δp / 4) ^ 2 < y 0 ^ 2 + y 2 ^ 2 := by
  by_contra h'
  exact h (by rw [βN, cut_one Q.δ_lt (not_lt.1 h')]; norm_num)
lemma aC_ne_of_βN {y : Phase} (h : 1 - Q.βN y ≠ 0) : aC y ≠ 0 := by
  intro h0
  have := Q.off_of_βN h
  rw [← sq_norm_aC, h0, norm_zero] at this
  have := Q.δp_pos
  nlinarith
lemma Af_contDiffAt {x : Phase} (hx : x ∈ S0) : ContDiffAt ℝ ∞ Q.Af x :=
  ((Q.f_contDiffAt hx).fderiv_right (m := ∞) (by simp)).clm_apply Tf_contDiff.contDiffAt
lemma Bf_contDiffAt {x : Phase} (hx : x ∈ S0) : ContDiffAt ℝ ∞ Q.Bf x :=
  ((Q.f_contDiffAt hx).fderiv_right (m := ∞) (by simp)).clm_apply Mf_contDiff.contDiffAt
lemma νS_contDiffAt {x : Phase} (hx : x ∈ S0) : ContDiffAt ℝ ∞ Q.νS x :=
  cr3_contDiff.contDiffAt.comp x
    ((Q.f_contDiffAt hx).prodMk ((Q.Af_contDiffAt hx).prodMk (Q.Bf_contDiffAt hx)))
lemma Ngen_contDiffAt {x : Phase} (hx : x ∈ S0) (h1 : |x 1| < 1) : ContDiffAt ℝ ∞ Q.Ngen x := by
  have hf := Q.f_contDiffAt hx
  have hA := Q.Af_contDiffAt hx
  have hcv : ContDiffAt ℝ ∞ Q.cval x :=
    (lam_contDiff.contDiffAt.comp x (contDiffAt_id.prodMk contDiffAt_const)).div
      (Q.h_contDiffAt hx) (Q.h_pos hx).ne'
  have hl : ContDiffAt ℝ ∞ (fun y => phaseRadialContact (Q.f y) (Q.νS y)) x :=
    lam_contDiff.contDiffAt.comp x (hf.prodMk (Q.νS_contDiffAt hx))
  have hα : ContDiffAt ℝ ∞ (fun y => Q.α y (Tf y)) x :=
    lam_contDiff.contDiffAt.comp x (hf.prodMk hA)
  have hτ : ContDiffAt ℝ ∞ Q.τN x := (hcv.sub hl).div hα (Q.α_Tf_neg hx h1).ne
  exact (Q.νS_contDiffAt hx).add (hτ.smul hA)
theorem N_contDiffAt {x : Phase} (hx : x ∈ S0) : ContDiffAt ℝ ∞ Q.N x := by
  have hδ := Q.δp_pos
  rcases lt_or_ge (x 0 ^ 2 + x 2 ^ 2) ((Q.δp / 4) ^ 2) with hlt | hge
  · refine contDiffAt_const (c := Q.Npole).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun y : Phase => y 0 ^ 2 + y 2 ^ 2) x := by fun_prop
    filter_upwards [hc.eventually (gt_mem_nhds hlt)] with y hy
    rw [N, βN, cut_one Q.δ_lt hy.le]; simp
  · have hx0 : aC x ≠ 0 := by
      intro h0
      rw [← sq_norm_aC, h0, norm_zero] at hge
      nlinarith
    have h1 := abs1_of_aC hx hx0
    exact (Q.βN_contDiff.contDiffAt.smul contDiffAt_const).add
      ((contDiffAt_const.sub Q.βN_contDiff.contDiffAt).smul (Q.Ngen_contDiffAt hx h1))
lemma Af_neg {x : Phase} (hx : x ∈ S0) : Q.Af (-x) = -Q.Af x := by
  rw [Af, Af, Tf_neg, map_neg, Q.fderiv_even hx (Tf_tangent x) (by simp [Tf])]
lemma Bf_neg {x : Phase} (hx : x ∈ S0) : Q.Bf (-x) = Q.Bf x := by
  rw [Bf, Bf, Mf_neg, Q.fderiv_even hx (Mf_tangent hx) (by simp [Mf])]
lemma νS_neg {x : Phase} (hx : x ∈ S0) : Q.νS (-x) = Q.νS x := by
  rw [νS, νS, Q.f_odd hx, Q.Af_neg hx, Q.Bf_neg hx, cr3_neg]
lemma cval_neg {x : Phase} (hx : x ∈ S0) : Q.cval (-x) = -Q.cval x := by
  rw [cval, cval, lam_neg_left, Q.h_even hx, neg_div]
lemma τN_neg {x : Phase} (hx : x ∈ S0) : Q.τN (-x) = -Q.τN x := by
  rw [τN, τN, Q.cval_neg hx, Q.f_odd hx, Q.νS_neg hx, lam_neg_left, Q.α_neg_Tf hx]; ring
lemma Ngen_neg {x : Phase} (hx : x ∈ S0) : Q.Ngen (-x) = Q.Ngen x := by
  rw [Ngen, Ngen, Q.νS_neg hx, Q.τN_neg hx, Q.Af_neg hx, neg_smul_neg]
theorem N_neg {x : Phase} (hx : x ∈ S0) : Q.N (-x) = Q.N x := by
  rw [N, N, Q.βN_neg, Q.Ngen_neg hx]
lemma dot_lin (y a b : Phase) (r s : ℝ) :
    phaseDot y (r • a + s • b) = r * phaseDot y a + s * phaseDot y b := by
  simp only [phaseDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma lam_lin (y a b : Phase) (r s : ℝ) :
    phaseRadialContact y (r • a + s • b) =
      r * phaseRadialContact y a + s * phaseRadialContact y b := by
  rw [lam_add, lam_smul, lam_smul]
lemma dot_comm' (a b : Phase) : phaseDot a b = phaseDot b a := by
  simp only [phaseDot]; ring
lemma polar_pole {x : Phase} (hx : x ∈ S0) (h : Q.βN x ≠ 0) : Q.f x = Lu Q.c₀ x :=
  Q.f_pole hx (by linarith [Q.polar_of_βN h, Q.δp_pos])
lemma dot_Ngen {x : Phase} (hx : x ∈ S0) : phaseDot (Q.f x) (Q.Ngen x) = 0 := by
  rw [Ngen, show Q.νS x + Q.τN x • Q.Af x = (1 : ℝ) • Q.νS x + Q.τN x • Q.Af x by rw [one_smul],
    dot_lin, νS, dot_comm', cr3_dot_a, Af, Q.dot_f_Df hx (Tf_tangent x) (by simp [Tf])]
  ring
theorem dot_N {x : Phase} (hx : x ∈ S0) : phaseDot (Q.f x) (Q.N x) = 0 := by
  rw [N, dot_lin]
  refine conv_eq (fun h => ?_) (fun _ => Q.dot_Ngen hx)
  rw [Q.polar_pole hx h, Npole, Lu_apply, Lu_apply, LuFun_dot, Q.nrm_c₀, one_mul]
  simp [phaseDot, dB, hx.2]
lemma lam_Ngen {x : Phase} (hx : x ∈ S0) (h1 : |x 1| < 1) :
    phaseRadialContact (Q.f x) (Q.Ngen x) = Q.cval x := by
  have hα := (Q.α_Tf_neg hx h1).ne
  rw [Ngen, lam_add, lam_smul, ← Q.α_Tf_eq, τN, div_mul_cancel₀ _ hα]; ring
lemma h_polar {x : Phase} (hx : x ∈ S0) (h : Q.βN x ≠ 0) : Q.h x = 1 := by
  rw [Q.h_S0 hx, if_pos (Q.polar_of_βN h)]
theorem lam_N {x : Phase} (hx : x ∈ S0) : phaseRadialContact (Q.f x) (Q.N x) = Q.cval x := by
  rw [N, lam_lin]
  refine conv_eq (fun h => ?_) (fun h => Q.lam_Ngen hx (abs1_of_aC hx (Q.aC_ne_of_βN h)))
  rw [Q.polar_pole hx h, Npole, Lu_apply, Lu_apply, LuFun_lam, Q.nrm_c₀, one_mul, cval,
    Q.h_polar hx h, div_one]
theorem form_N {x : Phase} (hx : x ∈ S0) :
    phaseRadialContact x dB = Q.h x * phaseRadialContact (Q.f x) (Q.N x) := by
  rw [Q.lam_N hx, cval, mul_div_cancel₀ _ (Q.h_pos hx).ne']
end ConjData
end
end Conj
end
section
open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real
namespace Conj
noncomputable section
open DiskDyn Rounding Exit
variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (Q : ConjData q)
namespace ConjData
theorem ssurf : SSurf Q.f Q.N where
  smooth _ hx := Q.f_contDiffAt hx
  nsmooth _ hx := Q.N_contDiffAt hx
  sphere x hx := by rw [Q.f_S0 hx]; exact Q.F_sphere hx
  inj := Q.f_injOn
  perp _ hx := Q.dot_N hx
  odd _ hx := Q.f_odd hx
  neven _ hx := Q.N_neg hx
lemma detL_Lu_c₀ : detL (Lu Q.c₀) = 1 := by rw [detL_Lu, Q.nrm_c₀]; norm_num
lemma det_gen {x : Phase} (hx : x ∈ S0) (h1 : |x 1| < 1) :
    0 < det4 (Q.f x) (Q.Af x) (Q.Bf x) (Q.Ngen x) := by
  have hfA : phaseDot (Q.f x) (Q.Af x) = 0 := Q.dot_f_Df hx (Tf_tangent x) (by simp [Tf])
  have hfB : phaseDot (Q.f x) (Q.Bf x) = 0 := Q.dot_f_Df hx (Mf_tangent hx) (by simp [Mf])
  rw [det4_cr3, Ngen, show Q.νS x + Q.τN x • Q.Af x = (1 : ℝ) • Q.νS x + Q.τN x • Q.Af x by
    rw [one_smul], dot_lin, νS, cr3_dot_b, mul_zero, add_zero, one_mul]
  show 0 < nrm (cr3 (Q.f x) (Q.Af x) (Q.Bf x))
  rw [nrm_cr3_frame (Q.f_nrm hx) hfA hfB]
  refine gram_pos (y := Q.f x) (Q.Df_Mf_ne hx h1) (Q.α_Tf_neg hx h1).ne ?_
  exact Q.α_Mf hx
lemma det_pole {x : Phase} (hx : x ∈ S0) (h : Q.βN x ≠ 0) :
    det4 (Q.f x) (Q.Af x) (Q.Bf x) Q.Npole = x 0 ^ 2 + x 2 ^ 2 := by
  have hδ : ‖aC x‖ < Q.δp := by linarith [Q.polar_of_βN h, Q.δp_pos]
  rw [Q.polar_pole hx h, Af, Bf, Q.fderiv_pole hx hδ (Tf_tangent x) (by simp [Tf]),
    Q.fderiv_pole hx hδ (Mf_tangent hx) (by simp [Mf]), Npole, det4_map, Q.detL_Lu_c₀, one_mul,
    det4_frame hx]
theorem det_pos {x : Phase} (hx : x ∈ S0) : 0 < detL (fderiv ℝ (TS Q.f Q.N) x) := by
  have hS := Q.ssurf
  set M := fderiv ℝ (TS Q.f Q.N) x
  rcases (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 2))).lt_or_eq with hr | hr
  · -- off the poles
    have hx0 : aC x ≠ 0 := by
      intro h0; have := sq_norm_aC x; rw [h0, norm_zero] at this; nlinarith
    have h1 := abs1_of_aC hx hx0
    have key := det4_map M x (Tf x) (Mf x) dB
    rw [TS_d_radial hS hx, TS_d_tangent hS hx (Tf_tangent x) (by simp [Tf]),
      TS_d_tangent hS hx (Mf_tangent hx) (by simp [Mf]), TS_d_N hS hx, det4_frame hx] at key
    have hpos : 0 < det4 (Q.f x) (Q.Af x) (Q.Bf x) (Q.N x) := by
      rw [N, det4_linear]
      refine conv_pos (Q.βN_nonneg x) (Q.βN_le_one x) (fun h => ?_) (fun _ => Q.det_gen hx h1)
      rw [Q.det_pole hx h]; exact hr
    rw [Af, Bf, key] at hpos
    exact pos_of_mul_pos_left hpos hr.le
  · -- at the poles `DTS = Lu c₀`
    have h0 : x 0 = 0 ∧ x 2 = 0 := by
      constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    have haC : ‖aC x‖ = 0 := by
      have h2 : ‖aC x‖ ^ 2 = 0 := by rw [sq_norm_aC, h0.1, h0.2]; norm_num
      exact (pow_eq_zero_iff two_ne_zero).1 h2
    have hδ : ‖aC x‖ < Q.δp := by rw [haC]; exact Q.δp_pos
    have hβ : Q.βN x = 1 := by
      rw [βN, h0.1, h0.2]; apply cut_one Q.δ_lt; norm_num; positivity
    have hN : Q.N x = Lu Q.c₀ dB := by rw [N, hβ, Npole]; simp
    have hM : M = Lu Q.c₀ := by
      ext1 v
      obtain ⟨hv, hw1, hw2⟩ := TopLevel.decomp hx v
      have e : M v = M (phaseDot x v • x + v 3 • dB +
          (v - phaseDot x v • x - v 3 • dB)) := by rw [← hv]
      rw [e, map_add, map_add, map_smul, map_smul, TS_d_radial hS hx, TS_d_N hS hx,
        TS_d_tangent hS hx hw1 hw2, Q.f_pole hx hδ, hN, Q.fderiv_pole hx hδ hw1 hw2,
        ← map_smul, ← map_smul, ← map_add, ← map_add, ← hv]
    rw [hM, Q.detL_Lu_c₀]; norm_num
theorem admissible : TopLevel.Admissible Q.f Q.N where
  surf := Q.ssurf
  det _ hx := Q.det_pos hx
  form := by
    refine ⟨Q.h, fun x hx => Q.h_contDiffAt hx, fun x hx => Q.h_pos hx,
      fun x hx => Q.h_even hx, fun x hx w hw hw3 => ?_, fun x hx => ?_⟩
    · simp only [TopLevel.f₀, fderiv_id, ContinuousLinearMap.id_apply, id]
      exact Q.h_form hx hw hw3
    · simp only [TopLevel.f₀, TopLevel.N₀, id]
      exact Q.form_N hx
theorem conjugateSphere (Q' : ConjData q) : TopLevel.ConjugateSphere K :=
  ⟨Q'.f, Q'.N, Q'.admissible, Q'.f_K₀⟩
end ConjData
end
end Conj
end
end BirkhoffGlobalSection
open BirkhoffGlobalSection BirkhoffGlobalSection.DiskDyn BirkhoffGlobalSection.Rounding BirkhoffGlobalSection.Exit BirkhoffGlobalSection.Planar in
theorem solution {K : Set Phase} {D : PositiveEllipticRationalDisk K}
    {C : Collar D} {RS : RoundSetup C} {q : RS.Params} (Q : Conj.ConjData q) :
    TopLevel.ConjugateSphere K :=
  Conj.ConjData.conjugateSphere Q
