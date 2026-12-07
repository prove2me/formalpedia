-- Prove2me | solution 1 for BirkhoffGlobalSection.positive_elliptic_rational_disks_contact_equivalent
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @arleee
-- created : 2026-12-07T06:53:41.812131+00:00
-- url     : https://prove2.me/submissions/33792597-5c23-49a8-b47d-b36d065837b6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_e9.hex_65.Def_BirkhoffGlobalSection_EllipticRationalDisk
import Definitions.hex_b4.hex_85.Def_BirkhoffGlobalSection_SphereContact
import Definitions.hex_ea.hex_95.Def_BirkhoffGlobalSection_SphereDiffeoIsotopy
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
import Theorems.hex_0a.hex_91.Thm_BirkhoffGlobalSection_conjugateSphere_of_noPeriodic
import Theorems.hex_61.hex_bd.Thm_BirkhoffGlobalSection_admissible_sphere_germ
import Theorems.hex_e5.hex_dd.Thm_BirkhoffGlobalSection_equivariant_contact_germ_extends_to_diffeomorphism
import Theorems.hex_e7.hex_be.Thm_BirkhoffGlobalSection_contactomorphism_rel_equator
import Theorems.hex_18.hex_0e.Thm_FiniteEnergyPlane_charField_eq_zero_of_periodic

namespace BirkhoffGlobalSection

section
-- from Scratch/SF7.lean

/-!
# Blueprint Lemma 2.0e: sphere-tangent fields on `Phase`

From a field `W` that is smooth on the shell `1/2 ≤ |y|² ≤ 3/2`, we build the compactly supported
field `X t y = χ(|y|²) · P_y (W t y)` (`P_y` the orthogonal projection onto `y^⊥`), which is
everywhere orthogonal to `y`. Its flow preserves every round sphere, tangent vectors and (for odd
`W`) commutes with the antipodal map. If `W` is tangent along `S³`, then `X = W` on `S³`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

lemma nrm_eq (y : Phase) : nrm y = zNormSq y + wNormSq y := by
  simp only [nrm, phaseDot, zNormSq, wNormSq]; ring

lemma mem_sphere_iff (y : Phase) : y ∈ unitThreeSphere ↔ nrm y = 1 := by
  rw [nrm_eq]; rfl

lemma nrm_contDiff : ContDiff ℝ ∞ nrm := by
  unfold nrm phaseDot; fun_prop

lemma nrm_nonneg (y : Phase) : 0 ≤ nrm y := by
  simp only [nrm, phaseDot]
  nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1), mul_self_nonneg (y 2),
    mul_self_nonneg (y 3)]

lemma nrm_eq_zero {y : Phase} (h : nrm y = 0) : y = 0 := by
  simp only [nrm, phaseDot] at h
  have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  have h2 : y 2 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  have h3 : y 3 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  ext i; fin_cases i <;> simp [h0, h1, h2, h3]

variable {W : ℝ → Phase → Phase}

/-! ### Flows of fields orthogonal to the position vector -/

/-- `2 ⟨y, ·⟩`, the derivative of `nrm`. -/
lemma nrm_hasDerivAt_comp {c : ℝ → Phase} {c' : Phase} {t : ℝ} (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => nrm (c s)) (2 * phaseDot (c t) c') t := by
  have hi : ∀ i, HasDerivAt (fun s => c s i) (c' i) t := fun i => (hasDerivAt_pi.1 hc) i
  have := (((hi 0).mul (hi 0)).add ((hi 1).mul (hi 1))).add ((hi 2).mul (hi 2)) |>.add
    ((hi 3).mul (hi 3))
  have e2 : c' 0 * c t 0 + c t 0 * c' 0 + (c' 1 * c t 1 + c t 1 * c' 1) +
      (c' 2 * c t 2 + c t 2 * c' 2) + (c' 3 * c t 3 + c t 3 * c' 3) = 2 * phaseDot (c t) c' := by
    simp only [phaseDot]; ring
  rw [e2] at this
  exact this

variable {X : ℝ → Phase → Phase} {R : ℝ}

end

end SphereFlow

end

section
-- from Scratch/SF8.lean

/-!
# Equivariant sphere contactomorphisms: group structure and flows

* Tangent vectors of `S³` are velocities of curves in `S³`.
* `escRefl`, `escComp`, `escSymm`: identity, composition and inverse.
* `escOfFlow`: the time-one map of a compactly supported, position-orthogonal, odd field whose
  flow is contact on `S³` is an `EquivariantSphereContactomorphism`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

/-! ### Curves in the sphere -/

lemma nrm_smul (c : ℝ) (z : Phase) : nrm (c • z) = c ^ 2 * nrm z := by
  simp only [nrm, phaseDot, Pi.smul_apply, smul_eq_mul]; ring

lemma nrm_neg (z : Phase) : nrm (-z) = nrm z := by
  simp only [nrm, phaseDot, Pi.neg_apply]; ring

lemma nrm_add_smul (y v : Phase) (s : ℝ) (h : phaseDot y v = 0) :
    nrm (y + s • v) = nrm y + s ^ 2 * nrm v := by
  simp only [nrm, phaseDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  linear_combination (2 * s) * h

lemma neg_mem_sphere {y : Phase} (hy : y ∈ unitThreeSphere) : -y ∈ unitThreeSphere := by
  rw [mem_sphere_iff] at hy ⊢; rwa [nrm_neg]

/-- A curve in `S³` through `y` with velocity `v ⊥ y`. -/
lemma sphere_curve {y v : Phase} (hy : y ∈ unitThreeSphere) (hv : phaseDot y v = 0) :
    ∃ c : ℝ → Phase, c 0 = y ∧ HasDerivAt c v 0 ∧ ∀ s, c s ∈ unitThreeSphere := by
  rw [mem_sphere_iff] at hy
  set n : ℝ → ℝ := fun s => nrm (y + s • v)
  have hn : ∀ s, n s = 1 + s ^ 2 * nrm v := fun s => by
    simp only [n]; rw [nrm_add_smul y v s hv, hy]
  have hnpos : ∀ s, 0 < n s := fun s => by
    rw [hn]; nlinarith [nrm_nonneg v, sq_nonneg s]
  set g : ℝ → ℝ := fun s => (Real.sqrt (n s))⁻¹
  refine ⟨fun s => g s • (y + s • v), ?_, ?_, fun s => ?_⟩
  · simp [g, n, hy]
  · have hl : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
    have hnd : HasDerivAt n 0 0 := by
      have := nrm_hasDerivAt_comp hl
      simpa [hv] using this
    have hsq := hnd.sqrt (hnpos 0).ne'
    have hinv := hsq.inv (Real.sqrt_pos.2 (hnpos 0)).ne'
    have := hinv.smul hl
    have hg0 : g 0 = 1 := by simp [g, n, hy]
    simp only [zero_div, neg_zero] at this
    have key : HasDerivAt (fun s => g s • (y + s • v)) (g 0 • v + (0:ℝ) • (y + (0:ℝ) • v)) 0 :=
      this
    have e : g 0 • v + (0:ℝ) • (y + (0:ℝ) • v) = v := by rw [hg0]; simp
    rw [e] at key
    exact key
  · rw [mem_sphere_iff, nrm_smul]
    have h1 : nrm (y + s • v) = n s := rfl
    rw [h1, inv_pow, Real.sq_sqrt (hnpos s).le, inv_mul_cancel₀ (hnpos s).ne']

/-- Maps of the sphere send tangent vectors to tangent vectors. -/
lemma tangent_of_mapsTo {f : Phase → Phase} {y v : Phase} (hy : y ∈ unitThreeSphere)
    (hv : phaseDot y v = 0) (hf : DifferentiableAt ℝ f y)
    (hmaps : MapsTo f unitThreeSphere unitThreeSphere) :
    phaseDot (f y) (fderiv ℝ f y v) = 0 := by
  obtain ⟨c, hc0, hc, hcS⟩ := sphere_curve hy hv
  have h1 := nrm_hasDerivAt_comp (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hc hc0.symm)
  have hconst : (fun s => nrm ((f ∘ c) s)) = fun _ => 1 :=
    funext fun s => (mem_sphere_iff _).1 (hmaps (hcS s))
  rw [hconst] at h1
  have := h1.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  simp only [Function.comp_apply, hc0] at this
  linarith

/-- Chain rule for a one-sided inverse on the sphere. -/
lemma deriv_of_leftInv {f g : Phase → Phase} {z v : Phase} (hz : z ∈ unitThreeSphere)
    (hv : phaseDot z v = 0) (hg : DifferentiableAt ℝ g z) (hf : DifferentiableAt ℝ f (g z))
    (hfg : ∀ w ∈ unitThreeSphere, f (g w) = w) :
    fderiv ℝ f (g z) (fderiv ℝ g z v) = v := by
  obtain ⟨c, hc0, hc, hcS⟩ := sphere_curve hz hv
  have h1 := hg.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hc hc0.symm
  have h2 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) h1 (by simp [hc0])
  have hfun : (f ∘ g ∘ c) = c := funext fun s => hfg _ (hcS s)
  rw [hfun] at h2
  exact h2.unique hc

/-! ### Group structure -/

lemma diff_of_smooth {f : Phase → Phase} {y : Phase} (h : ContDiffAt ℝ ∞ f y) :
    DifferentiableAt ℝ f y := h.differentiableAt (by simp)

/-- Composition `F ∘ G`. -/
def escComp (F G : EquivariantSphereContactomorphism) : EquivariantSphereContactomorphism where
  toFun := F.toFun ∘ G.toFun
  invFun := G.invFun ∘ F.invFun
  smooth y hy := (F.smooth _ (G.maps_sphere hy)).comp y (G.smooth y hy)
  inv_smooth y hy := (G.inv_smooth _ (F.inv_maps_sphere hy)).comp y (F.inv_smooth y hy)
  maps_sphere := F.maps_sphere.comp G.maps_sphere
  inv_maps_sphere := G.inv_maps_sphere.comp F.inv_maps_sphere
  left_inv y hy := by
    simp only [Function.comp_apply]
    rw [F.left_inv _ (G.maps_sphere hy), G.left_inv y hy]
  right_inv y hy := by
    simp only [Function.comp_apply]
    rw [G.right_inv _ (F.inv_maps_sphere hy), F.right_inv y hy]
  antipodal y hy := by
    simp only [Function.comp_apply]
    rw [G.antipodal y hy, F.antipodal _ (G.maps_sphere hy)]
  contact y hy := by
    have hGy := G.maps_sphere hy
    obtain ⟨aG, haG, hG⟩ := G.contact y hy
    obtain ⟨aF, haF, hF⟩ := F.contact _ hGy
    refine ⟨aF * aG, mul_pos haF haG, fun v hv => ?_⟩
    have hdG := diff_of_smooth (G.smooth y hy)
    have hdF := diff_of_smooth (F.smooth _ hGy)
    rw [fderiv_comp y hdF hdG, ContinuousLinearMap.comp_apply, Function.comp_apply,
      hF _ (tangent_of_mapsTo hy hv hdG G.maps_sphere), hG v hv, mul_assoc]

/-- Inverse. -/
def escSymm (F : EquivariantSphereContactomorphism) : EquivariantSphereContactomorphism where
  toFun := F.invFun
  invFun := F.toFun
  smooth := F.inv_smooth
  inv_smooth := F.smooth
  maps_sphere := F.inv_maps_sphere
  inv_maps_sphere := F.maps_sphere
  left_inv := F.right_inv
  right_inv := F.left_inv
  antipodal z hz := by
    set w := F.invFun z
    have hw : w ∈ unitThreeSphere := F.inv_maps_sphere hz
    have hFw : F.toFun w = z := F.right_inv z hz
    have : F.toFun (-w) = -z := by rw [F.antipodal w hw, hFw]
    rw [← this, F.left_inv _ (neg_mem_sphere hw)]
  contact z hz := by
    set w := F.invFun z
    have hw : w ∈ unitThreeSphere := F.inv_maps_sphere hz
    have hFw : F.toFun w = z := F.right_inv z hz
    obtain ⟨a, ha, hF⟩ := F.contact w hw
    refine ⟨a⁻¹, inv_pos.2 ha, fun v hv => ?_⟩
    have hdI := diff_of_smooth (F.inv_smooth z hz)
    have hdF := diff_of_smooth (F.smooth w hw)
    have hu := tangent_of_mapsTo hz hv hdI F.inv_maps_sphere
    have hinv := deriv_of_leftInv hz hv hdI hdF F.right_inv
    have := hF _ hu
    rw [hinv, hFw] at this
    rw [this]; field_simp

/-! ### Flows -/

variable {X : ℝ → Phase → Phase} {R : ℝ}

end

end SphereFlow

end

section
-- from Scratch/SF12.lean

/-!
# Gray stability on `S³` (Blueprint Lemma 2.2, global form)

Let `α : ℝ × Phase → Phase →L ℝ` be a smooth family of ambient 1-forms whose restrictions to
`S³` are contact for every `t` (`κ ≠ 0`) and which are odd in `y`. Then the time-one map `φ` of
the (shell-extended, radially projected) Gray field satisfies, for `y ∈ S³` and `v ⊥ y`,

  `α₁(φ y)(Dφ v) = f(y) · α₀(y)(v)` with `f(y) > 0`,

and `φ` commutes with the antipodal map and preserves `S³`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

variable (α : ℝ × Phase → (Phase →L[ℝ] ℝ))

/-! ### Radial projection -/

lemma ν_of_sphere {y : Phase} (hy : y ∈ unitThreeSphere) : ν y = y := by
  rw [mem_sphere_iff] at hy; simp [ν, hy]

lemma ν_mem {y : Phase} (hy : nrm y ≠ 0) : ν y ∈ unitThreeSphere := by
  rw [mem_sphere_iff, ν, nrm_smul, inv_pow, Real.sq_sqrt (nrm_nonneg y), inv_mul_cancel₀ hy]

lemma ν_neg (y : Phase) : ν (-y) = -ν y := by simp [ν, nrm_neg]

lemma ν_contDiffAt {y : Phase} (hy : nrm y ≠ 0) : ContDiffAt ℝ ∞ ν y := by
  have hpos : 0 < nrm y := lt_of_le_of_ne (nrm_nonneg y) (Ne.symm hy)
  have hs : ContDiffAt ℝ ∞ (fun z => Real.sqrt (nrm z)) y :=
    nrm_contDiff.contDiffAt.sqrt hy
  exact (hs.inv (Real.sqrt_pos.2 hpos).ne').smul contDiffAt_id

/-! ### Smoothness of the Gray vector -/

variable {α}

section smooth

variable (hα : ContDiff ℝ ∞ α)
include hα

end smooth

/-! ### Equivariance -/

end

end SphereFlow

end

section
-- from Scratch/SF18.lean

/-!
# Tubular maps of transverse knots (Blueprint Lemma 2.1, part 2): derivatives along the knot

At `qOf u` the derivative of `Tm γ` sends

* `qOf u ↦ γ u`, `qOf (circleTangent u) ↦ γ'(u)`, `e₂ ↦ K γ u`, `e₃ ↦ L γ u`,

and is invertible (positive transversality). Hence `Tc γ` is a diffeomorphism from a neighbourhood
of the core circle onto a neighbourhood of the knot.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

variable {γ : Plane → Phase}

/-- Derivative of `ν` along a tangent line at a sphere point. -/
lemma ν_line {y v : Phase} (hy : nrm y = 1) (hv : phaseDot y v = 0) :
    HasDerivAt (fun s : ℝ => ν (y + s • v)) v 0 := by
  set n : ℝ → ℝ := fun s => nrm (y + s • v)
  have hn : ∀ s, n s = 1 + s ^ 2 * nrm v := fun s => by
    simp only [n]; rw [nrm_add_smul y v s hv, hy]
  have hnpos : ∀ s, 0 < n s := fun s => by
    rw [hn]; nlinarith [nrm_nonneg v, sq_nonneg s]
  have hl : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
  have hnd : HasDerivAt n 0 0 := by
    have := nrm_hasDerivAt_comp hl
    simpa [hv] using this
  have hsq := hnd.sqrt (hnpos 0).ne'
  have hinv := hsq.inv (Real.sqrt_pos.2 (hnpos 0)).ne'
  have key := hinv.smul hl
  simp only [zero_div, neg_zero] at key
  have hg0 : (Real.sqrt (n 0))⁻¹ = 1 := by simp [n, hy]
  have e : (fun y => √(n y))⁻¹ 0 • v + (0:ℝ) • (y + (0:ℝ) • v) = v := by
    simp only [Pi.inv_apply, hg0]; simp
  rw [e] at key
  exact key

end

end SphereFlow

end

section
-- from Scratch/SG1.lean

/-!
# Blueprint Lemma 2.3, part 1: `λ ∧ dλ` is a determinant

`Tz z a b c = -(1/2) det[z, a, b, c]` as a polynomial identity. Consequently, for a map `Ψ` with
`Ψ z = DΨ(z) z` (radially homogeneous) the Gray quantity of `Ψ^*λ` is `det DΨ(z) · κ(λ)(z)`; in
particular it is positive at sphere points iff `det DΨ(z) > 0`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

end

end SphereFlow

end

section
-- from Scratch/SG3.lean

/-!
# Blueprint Lemma 2.3, part 2: tubular maps of spheres

A sphere in `S³` is parametrized by `f` on the standard sphere `S₀ = S³ ∩ {y₃ = 0}`, together with
a transverse field `N` along it. Its tubular map is

  `TS f N q = |e q| · ν(f(ν(e q)) + q₃ N(ν(e q)))`,  `e q = (q₀, q₁, q₂, 0)`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

lemma S0_sphere {x : Phase} (hx : x ∈ S0) : x ∈ unitThreeSphere := (mem_sphere_iff x).2 hx.1

lemma S0_neg {x : Phase} (hx : x ∈ S0) : -x ∈ S0 := ⟨by rw [nrm_neg]; exact hx.1, by simp [hx.2]⟩

variable {f N : Phase → Phase}

/-! ### Cut-off -/

end

end SphereFlow

end

section
-- from Scratch/DD1.lean

/-!
# Disk dynamics, part 1: the characteristic field of a rational disk as a planar source disk

Given a `PositiveEllipticRationalDisk` whose characteristic field has no periodic orbit in the
punctured open disk, we build a bounded Lipschitz planar field that agrees with the characteristic
field (in complex coordinates) on the closed unit disk and satisfies the source-disk hypotheses.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace DiskDyn

noncomputable section

/-- Complex coordinates on the parameter plane. -/
def eC : ℂ ≃L[ℝ] Plane :=
  Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm

lemma eC_apply0 (w : ℂ) : eC w 0 = w.re := rfl
lemma eC_apply1 (w : ℂ) : eC w 1 = w.im := rfl

lemma eC_symm_re (u : Plane) : (eC.symm u).re = u 0 := rfl
lemma eC_symm_im (u : Plane) : (eC.symm u).im = u 1 := rfl

lemma planeNormSq_eC (w : ℂ) : planeNormSq (eC w) = ‖w‖ ^ 2 := by
  rw [planeNormSq, eC_apply0, eC_apply1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma mem_closedUnitDisk_eC {w : ℂ} : eC w ∈ closedUnitDisk ↔ ‖w‖ ≤ 1 := by
  simp only [closedUnitDisk, mem_setOf_eq, planeNormSq_eC]
  constructor
  · intro h; nlinarith [norm_nonneg w]
  · intro h; nlinarith [norm_nonneg w]

lemma mem_openUnitDisk_eC {w : ℂ} : eC w ∈ openUnitDisk ↔ ‖w‖ < 1 := by
  simp only [openUnitDisk, mem_setOf_eq, planeNormSq_eC]
  constructor
  · intro h; nlinarith [norm_nonneg w]
  · intro h; nlinarith [norm_nonneg w]

/-- The characteristic field in complex coordinates. -/
def Yc (f : Plane → Phase) (w : ℂ) : ℂ := eC.symm (diskCharacteristic f (eC w))

variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)

end

end DiskDyn

end

section
-- from Scratch/TOP1.lean

/-!
# Top level, part 1: reduction to a normal form

Equivariant contactomorphisms form a group, so it suffices to move the standard circle
`K₀ = {(a, 0, b, 0) : a² + b² = 1}` (the boundary of the model disk) onto every knot bounding a
positive elliptic rational disk.
-/

open BirkhoffGlobalSection Set

namespace TopLevel

open SphereFlow

lemma K₀_sub : K₀ ⊆ unitThreeSphere := fun _ h => h.1

/-- The normal form statement. -/
def NormalForm : Prop :=
  ∀ (K : Set Phase), PositiveEllipticRationalDisk K →
    ∃ F : EquivariantSphereContactomorphism, F.toFun '' K₀ = K

lemma image_inv {F : EquivariantSphereContactomorphism} {S : Set Phase}
    (hS : S ⊆ unitThreeSphere) : F.invFun '' (F.toFun '' S) = S := by
  ext y; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rw [F.left_inv x (hS hx)]; exact hx
  · intro hy; exact ⟨F.toFun y, ⟨y, hy, rfl⟩, F.left_inv y (hS hy)⟩

/-- **Reduction.** The normal form implies the target theorem. -/
theorem target_of_normalForm (h : NormalForm) (K L : Set Phase)
    (DK : PositiveEllipticRationalDisk K) (DL : PositiveEllipticRationalDisk L) :
    ∃ F : EquivariantSphereContactomorphism, F.toFun '' K = L := by
  obtain ⟨FK, hFK⟩ := h K DK
  obtain ⟨FL, hFL⟩ := h L DL
  refine ⟨escComp FL (escSymm FK), ?_⟩
  show (FL.toFun ∘ FK.invFun) '' K = L
  rw [image_comp, ← hFK, image_inv K₀_sub, hFL]

end TopLevel

end

section
-- from Scratch/TOP2.lean

/-!
# Top level, part 2: reduction of the normal form to two statements

* `SphereExtension` (deep: Alexander's theorem + Eliashberg's uniqueness of tight balls):
  an equivariant sphere whose characteristic foliation matches that of the standard sphere `S0`
  (in the form required by the germ theorem `sphere_germ`) is the image of `S0` under an
  equivariant contactomorphism of `S³`.
* `ConjugateSphere K`: `K` lies on such a sphere as the image of the standard circle `K₀`.

We also check that the standard sphere data `(id, e₃)` satisfies the hypotheses of the germ
theorem (so the interface is not vacuous).
-/

open BirkhoffGlobalSection Set
open scoped ContDiff

namespace TopLevel

open SphereFlow

lemma S0_of_K₀ {y : Phase} (hy : y ∈ K₀) : y ∈ S0 := ⟨(mem_sphere_iff y).1 hy.1, hy.2.2⟩

/-- **Deep statement 1.** -/
def SphereExtension : Prop :=
  ∀ f N : Phase → Phase, Admissible f N →
    ∃ F : EquivariantSphereContactomorphism, ∀ x ∈ S0, F.toFun x = f x

/-- **Reduction.** -/
theorem normalForm_of (hext : SphereExtension) (hconj : ∀ K, PositiveEllipticRationalDisk K →
    ConjugateSphere K) : NormalForm := by
  intro K DK
  obtain ⟨f, N, hA, hK⟩ := hconj K DK
  obtain ⟨F, hF⟩ := hext f N hA
  refine ⟨F, ?_⟩
  rw [← hK]
  exact image_congr fun y hy => hF y (S0_of_K₀ hy)

end TopLevel

end

section
-- from Scratch/TOP3.lean

/-!
# Top level, part 3: the conditional proof of the target

The target theorem follows from
* `SphereExtension` (deep: Alexander's theorem + Eliashberg's uniqueness of tight balls),
* `Tight` (deep: Bennequin — no characteristic leaf of a rational disk is a closed orbit), and
* `ConjugateConstruction` (medium: leaf structure, collar rounding, centre twist, conjugacy).
-/

open BirkhoffGlobalSection Set

namespace TopLevel

/-- **Deep statement 2** (Bennequin / tightness of the standard sphere, in the form needed). -/
def Tight : Prop :=
  ∀ (K : Set Phase) (D : PositiveEllipticRationalDisk K), DiskDyn.NoPeriodic D.disk

/-- **Medium statement.** -/
def ConjugateConstruction : Prop :=
  Tight → ∀ K, PositiveEllipticRationalDisk K → ConjugateSphere K

/-- **The target theorem, conditionally.** -/
theorem target_conditional (hext : SphereExtension) (htight : Tight)
    (hconj : ConjugateConstruction) (K L : Set Phase) (DK : PositiveEllipticRationalDisk K)
    (DL : PositiveEllipticRationalDisk L) :
    ∃ F : EquivariantSphereContactomorphism, F.toFun '' K = L :=
  target_of_normalForm (normalForm_of hext (hconj htight)) K L DK DL

end TopLevel

end

section
-- from Scratch/BR1.lean

/-!
# Bridge 1: coordinates of the FiniteEnergyPlane library

`perm y = (y₂, y₀, y₃, y₁)` carries our contact form `phaseRadialContact` to the Liouville form
`λ₀ = ½ Σ (qₖ dpₖ - pₖ dqₖ)` of `FiniteEnergyPlane`, and the round sphere to `roundH = 1`.
-/

open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff Real

namespace Bridge

noncomputable section

/-- The coordinate permutation. -/
def permL : Phase →L[ℝ] FiniteEnergyPlane.V 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ![y 2, y 0, y 3, y 1]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }

lemma permL_apply (y : Phase) : permL y = ![y 2, y 0, y 3, y 1] := rfl

lemma j0_apply (v : FiniteEnergyPlane.V 1) :
    FiniteEnergyPlane.j0 v = ![-v 1, v 0, -v 3, v 2] := by
  ext k; fin_cases k <;> rfl

lemma liouville_permL (y v : Phase) :
    FiniteEnergyPlane.liouville (permL y) (permL v) = phaseRadialContact y v := by
  simp only [FiniteEnergyPlane.liouville, FiniteEnergyPlane.omega0, FiniteEnergyPlane.dot,
    j0_apply, permL_apply, phaseRadialContact, phaseSymplecticForm]
  change (∑ x : Fin 4, _) / 2 = _
  simp [Fin.sum_univ_four]; ring

lemma roundH_permL (y : Phase) : FiniteEnergyPlane.roundH (permL y) = SphereFlow.nrm y := by
  simp only [FiniteEnergyPlane.roundH, FiniteEnergyPlane.dot, permL_apply, SphereFlow.nrm, phaseDot]
  change (∑ x : Fin 4, _) = _
  simp [Fin.sum_univ_four]; ring

lemma permL_injective : Function.Injective permL := by
  intro a b h
  have h' := congrFun (show (permL a : Fin 4 → ℝ) = permL b from h)
  ext i; fin_cases i
  · simpa [permL_apply] using h' 1
  · simpa [permL_apply] using h' 3
  · simpa [permL_apply] using h' 0
  · simpa [permL_apply] using h' 2

end

end Bridge

end

section
-- from Scratch/BR2.lean

/-!
# Bridge 2: the round level is strictly star-shaped
-/

open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff Real

namespace Bridge

noncomputable section

open FiniteEnergyPlane (roundH)

lemma roundH_smul (r : ℝ) (y : FiniteEnergyPlane.V 1) : roundH (r • y) = r ^ 2 * roundH y := by
  simp only [roundH, FiniteEnergyPlane.dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma roundH_def (y : FiniteEnergyPlane.V 1) : roundH y = ∑ k, y k * y k := rfl

lemma roundH_nonneg (y : FiniteEnergyPlane.V 1) : 0 ≤ roundH y := by
  rw [roundH_def]; exact Finset.sum_nonneg fun k _ => mul_self_nonneg (y k)

lemma roundH_pos {y : FiniteEnergyPlane.V 1} (hy : y ≠ 0) : 0 < roundH y := by
  rcases (roundH_nonneg y).lt_or_eq with h | h
  · exact h
  · exfalso; apply hy
    rw [roundH_def] at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (y k))).1 h.symm
    ext k; simpa using h0 k (Finset.mem_univ _)

lemma roundH_contDiff : ContDiff ℝ ∞ roundH := by
  unfold roundH FiniteEnergyPlane.dot
  exact ContDiff.sum fun k _ => (contDiff_apply ℝ ℝ k).mul (contDiff_apply ℝ ℝ k)

/-- **The round sphere is a strictly star-shaped level.** -/
theorem roundH_starShaped : FiniteEnergyPlane.IsStrictlyStarShapedLevel roundH := by
  refine ⟨roundH_contDiff, fun u hu => ?_, fun x hx => ?_⟩
  · have hN := roundH_pos hu
    have hs := Real.sqrt_pos.2 hN
    refine ⟨(Real.sqrt (roundH u))⁻¹, ⟨by positivity, ?_⟩, ?_⟩
    · rw [roundH_smul, inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
    · rintro r ⟨hr, h⟩
      rw [roundH_smul] at h
      have ha : (r * Real.sqrt (roundH u)) ^ 2 = 1 := by rw [mul_pow, Real.sq_sqrt hN.le]; exact h
      have hpos : 0 < r * Real.sqrt (roundH u) := mul_pos hr hs
      have h1 : r * Real.sqrt (roundH u) = 1 := by nlinarith
      exact eq_inv_of_mul_eq_one_left h1
  · have hd : DifferentiableAt ℝ roundH x := (roundH_contDiff.differentiable (by simp)) x
    have hl : HasDerivAt (fun t : ℝ => x + t • x) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add x
    have h1 : HasDerivAt (fun t : ℝ => roundH (x + t • x)) (fderiv ℝ roundH x x) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have e : (fun t : ℝ => roundH (x + t • x)) = fun t => (1 + t) ^ 2 * roundH x := by
      funext t; rw [show x + t • x = (1 + t) • x by rw [add_smul, one_smul], roundH_smul]
    have h2 : HasDerivAt (fun t : ℝ => roundH (x + t • x)) (2 * roundH x) 0 := by
      rw [e]
      have := (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (roundH x)
      exact this.congr_deriv (by simp)
    rw [h1.unique h2, show roundH x = 1 from hx]; norm_num

end

end Bridge

end

section
-- from Scratch/BR3.lean

/-!
# Bridge 3: tightness from the FiniteEnergyPlane form of Bennequin's theorem

A periodic characteristic orbit `γ` of a positive elliptic rational disk `D` lies in a disk of radius
`r₀ < 1`. The rescaled, cut-off disk `e z = perm (D (s z))` embeds a disk of radius `ρ > 1` into the round
sphere, its characteristic field is `s · Yc D (s z)`, and `σ τ = s⁻¹ γ(s² τ)` is a periodic leaf of `e`.
Bennequin's theorem (`FiniteEnergyPlane.charField_eq_zero_of_periodic`) then forces a zero of `Yc D` on `γ`,
contradicting `characteristic_zero`.
-/

open BirkhoffGlobalSection Set Filter Topology Metric DiskDyn
open scoped ContDiff Real

namespace Bridge

noncomputable section

open FiniteEnergyPlane (roundH)

lemma lam_smul' (y a : Phase) (c : ℝ) :
    phaseRadialContact y (c • a) = c * phaseRadialContact y a := by
  simp only [phaseRadialContact, phaseSymplecticForm, Pi.smul_apply, smul_eq_mul]; ring

/-- Scaling data. -/
structure Scale where
  s : ℝ
  ρ : ℝ
  hs : 0 < s
  hρ : 1 < ρ
  hsρ : s * (ρ + 1) < 1

namespace Scale

variable (S : Scale)

/-- The cut-off. -/
def b : ContDiffBump (0 : ℂ) := ⟨S.ρ, S.ρ + 1, by linarith [S.hρ], by linarith⟩

/-- The parameter map: `s z` on the disk of radius `ρ`, with image in the open unit disk. -/
def g (z : ℂ) : ℂ := (S.s * S.b z : ℝ) • z

lemma g_contDiff : ContDiff ℝ ∞ S.g :=
  (contDiff_const.mul S.b.contDiff).smul contDiff_id

lemma norm_g_lt (z : ℂ) : ‖S.g z‖ < 1 := by
  have hsρ := S.hsρ
  have hs := S.hs
  by_cases hz : ‖z‖ ≤ S.ρ + 1
  · have hb0 : 0 ≤ S.b z := S.b.nonneg
    have hb1 : S.b z ≤ 1 := S.b.le_one
    rw [g, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.le hb0)]
    calc S.s * S.b z * ‖z‖ ≤ S.s * 1 * (S.ρ + 1) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hb1 hs.le) hz (norm_nonneg _) (by positivity)
      _ < 1 := by linarith
  · have h0 : S.b z = 0 := S.b.zero_of_le_dist (by
      rw [dist_zero_right]; show S.ρ + 1 ≤ ‖z‖; linarith)
    simp [g, h0]

lemma g_eq {z : ℂ} (hz : ‖z‖ ≤ S.ρ) : S.g z = S.s • z := by
  have h1 : S.b z = 1 := S.b.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hz)
  simp [g, h1]

lemma g_eventually {z : ℂ} (hz : z ∈ ball (0 : ℂ) S.ρ) : S.g =ᶠ[𝓝 z] fun z => S.s • z := by
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  exact S.g_eq (mem_ball_zero_iff.1 hy).le

variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)

lemma g_mem (z : ℂ) : eC (S.g z) ∈ closedUnitDisk :=
  mem_closedUnitDisk_eC.2 (S.norm_g_lt z).le

/-- The rescaled disk in the coordinates of `FiniteEnergyPlane`. -/
def e (z : ℂ) : FiniteEnergyPlane.V 1 := permL (D.disk (eC (S.g z)))

lemma e_contDiff : ContDiff ℝ ∞ (S.e D) := by
  rw [contDiff_iff_contDiffAt]; intro z
  exact permL.contDiff.contDiffAt.comp z ((D.smooth _ (S.g_mem z)).comp z
    (eC.contDiff.contDiffAt.comp z S.g_contDiff.contDiffAt))

/-- The linear part of the parameter map. -/
def L : ℂ →L[ℝ] Plane := (eC : ℂ →L[ℝ] Plane).comp (S.s • ContinuousLinearMap.id ℝ ℂ)

lemma L_apply (z : ℂ) : S.L z = eC (S.s • z) := rfl

lemma e_eventually {z : ℂ} (hz : z ∈ ball (0 : ℂ) S.ρ) :
    S.e D =ᶠ[𝓝 z] fun z => permL (D.disk (S.L z)) := by
  filter_upwards [S.g_eventually hz] with y hy
  rw [e, hy, L_apply]

lemma L_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) S.ρ) : S.L z ∈ closedUnitDisk := by
  rw [L_apply, ← S.g_eq (mem_ball_zero_iff.1 hz).le]; exact S.g_mem z

lemma e_hasFDerivAt {z : ℂ} (hz : z ∈ ball (0 : ℂ) S.ρ) :
    HasFDerivAt (S.e D) (permL.comp ((fderiv ℝ D.disk (S.L z)).comp S.L)) z := by
  have hD := ((D.smooth _ (S.L_mem hz)).differentiableAt (by simp)).hasFDerivAt
  have h := permL.hasFDerivAt.comp z (hD.comp z S.L.hasFDerivAt)
  exact h.congr_of_eventuallyEq (S.e_eventually D hz)

lemma e_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) S.ρ) : S.e D z = permL (D.disk (S.L z)) :=
  (S.e_eventually D hz).eq_of_nhds

/-- **The rescaled disk is an embedded disk in the round sphere.** -/
theorem isEmbedded : FiniteEnergyPlane.IsEmbeddedDisk roundH (S.e D) S.ρ := by
  refine ⟨S.e_contDiff D, S.hρ, fun z _ => ?_, fun z₁ hz₁ z₂ hz₂ h => ?_, fun z hz => ?_⟩
  · show roundH (S.e D z) = 1
    rw [e, roundH_permL]; exact (SphereFlow.mem_sphere_iff _).1 (D.sphere _ (S.g_mem z))
  · rw [S.e_apply D hz₁, S.e_apply D hz₂] at h
    have h1 := D.injective (S.L_mem hz₁) (S.L_mem hz₂) (permL_injective h)
    rw [L_apply, L_apply] at h1
    exact smul_right_injective ℂ S.hs.ne' (eC.injective h1)
  · rw [(S.e_hasFDerivAt D hz).fderiv]
    intro v w h
    simp only [ContinuousLinearMap.comp_apply] at h
    have h1 := D.immersion _ (S.L_mem hz) (permL_injective h)
    rw [L_apply, L_apply] at h1
    exact smul_right_injective ℂ S.hs.ne' (eC.injective h1)

lemma eC_one : eC 1 = planeCoordinateVector 0 := by
  ext j; fin_cases j <;> simp [planeCoordinateVector, eC_apply0, eC_apply1]

lemma eC_I : eC Complex.I = planeCoordinateVector 1 := by
  ext j; fin_cases j <;> simp [planeCoordinateVector, eC_apply0, eC_apply1]

/-- **The characteristic field of the rescaled disk.** -/
theorem charField_eq {z : ℂ} (hz : z ∈ ball (0 : ℂ) S.ρ) :
    FiniteEnergyPlane.charField (S.e D) z = S.s • Yc D.disk (S.s • z) := by
  have hfd := (S.e_hasFDerivAt D hz).fderiv
  have hL1 : S.L 1 = S.s • planeCoordinateVector 0 := by rw [L_apply, ← eC_one, map_smul]
  have hLI : S.L Complex.I = S.s • planeCoordinateVector 1 := by rw [L_apply, ← eC_I, map_smul]
  simp only [FiniteEnergyPlane.charField, FiniteEnergyPlane.ds, FiniteEnergyPlane.dt, hfd,
    ContinuousLinearMap.comp_apply, hL1, hLI, S.e_apply D hz]
  rw [liouville_permL, liouville_permL, map_smul, map_smul, lam_smul', lam_smul',
    show Yc D.disk (S.s • z) = eC.symm (diskCharacteristic D.disk (S.L z)) from rfl]
  apply Complex.ext
  · simp [Yc, diskCharacteristic, eC_symm_re]
  · simp [Yc, diskCharacteristic, eC_symm_im]

end Scale

/-- **Tightness from Bennequin's theorem.** -/
theorem tight : TopLevel.Tight := by
  intro K D γ P hP hper hγD hγ0 hγ
  set w : ℝ → ℂ := fun t => eC.symm (γ t)
  have hwc : Continuous w :=
    eC.symm.continuous.comp (continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt)
  obtain ⟨t₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hP.le)
    (continuous_norm.comp hwc).continuousOn
  set r₀ := ‖w t₀‖
  have hr₀ : r₀ < 1 := by
    have := hγD t₀
    rw [show γ t₀ = eC (w t₀) by simp [w]] at this
    exact mem_openUnitDisk_eC.1 this
  have hbound : ∀ t, ‖w t‖ ≤ r₀ := by
    intro t
    have hperw : Function.Periodic w P := fun t => by simp only [w, hper]
    obtain ⟨y, hy, hyt⟩ := hperw.exists_mem_Ico₀ hP t
    rw [hyt]; exact isMaxOn_iff.1 hmax y (Ico_subset_Icc_self hy)
  have hr₀0 : 0 ≤ r₀ := norm_nonneg _
  have h1r : 0 < 1 - r₀ := by linarith
  let S : Scale := ⟨(1 - r₀) / 4, 2 * (1 + r₀) / (1 - r₀), by positivity,
    by rw [lt_div_iff₀ h1r]; linarith, by field_simp; nlinarith⟩
  have hsρ : r₀ < S.s * S.ρ := by
    show r₀ < (1 - r₀) / 4 * (2 * (1 + r₀) / (1 - r₀))
    field_simp; nlinarith
  have hs := S.hs
  set σ : ℝ → ℂ := fun τ => (S.s⁻¹ : ℝ) • w (S.s ^ 2 * τ)
  have hσρ : range σ ⊆ ball (0 : ℂ) S.ρ := by
    rintro _ ⟨τ, rfl⟩
    rw [mem_ball_zero_iff]
    show ‖(S.s⁻¹ : ℝ) • w (S.s ^ 2 * τ)‖ < S.ρ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), inv_mul_lt_iff₀ hs]
    linarith [hbound (S.s ^ 2 * τ)]
  have hσs : ∀ τ, S.s • σ τ = w (S.s ^ 2 * τ) := fun τ => by
    simp only [σ, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hw : ∀ t, HasDerivAt w (Yc D.disk (w t)) t := fun t => by
    have h := (eC.symm : Plane →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have e1 : Yc D.disk (w t) = eC.symm (diskCharacteristic D.disk (γ t)) := by simp [Yc, w]
    rw [e1]; exact h
  have hσ : FiniteEnergyPlane.IsCharCurve (S.e D) σ := by
    intro τ
    rw [S.charField_eq D (hσρ ⟨τ, rfl⟩), hσs]
    have h1 := (hw (S.s ^ 2 * τ)).scomp τ ((hasDerivAt_id τ).const_mul (S.s ^ 2))
    have h2 := h1.const_smul (S.s⁻¹ : ℝ)
    refine h2.congr_deriv ?_
    simp only [smul_smul]; congr 1; field_simp
  have hper' : ∀ τ, σ (τ + P / S.s ^ 2) = σ τ := fun τ => by
    simp only [σ]
    rw [show S.s ^ 2 * (τ + P / S.s ^ 2) = S.s ^ 2 * τ + P by field_simp]
    simp only [w, hper]
  have key := FiniteEnergyPlane.charField_eq_zero_of_periodic roundH roundH_starShaped (S.e D) S.ρ
    (S.isEmbedded D) σ (P / S.s ^ 2) (by positivity) hσ hper' hσρ
  rw [S.charField_eq D (hσρ ⟨0, rfl⟩), hσs, mul_zero] at key
  have hY : Yc D.disk (w 0) = 0 := (smul_eq_zero.1 key).resolve_left hs.ne'
  have hdc : diskCharacteristic D.disk (γ 0) = 0 := by
    have := congrArg eC hY
    simpa [Yc, w] using this
  exact hγ0 0 ((D.characteristic_zero _ (hγD 0)).1 hdc)

end

end Bridge

end

section
-- from Scratch/SE1.lean

/-!
# Sphere extension, part 1: the two classical inputs

`SphereExtension` is split into
* `TopExtension` (Alexander's theorem and the extension of diffeomorphisms of `S²` over `B³`): an
  equivariant positive contact embedding germ along `S0` extends to an equivariant diffeomorphism;
* `EliashbergRel` (Eliashberg's uniqueness of tight balls rel boundary, plus Gray stability): a
  diffeomorphism of `S³` which is contact near `S0` agrees near `S0` with a contactomorphism.

Here: definitions, and derivatives along the sphere.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff

namespace TopLevel

open SphereFlow

noncomputable section

/-- **Topological input** (Alexander's theorem; diffeomorphisms of `S²` extend over `B³`). -/
def TopExtension : Prop :=
  ∀ (Ψ : Phase → Phase) (V : Set Phase), IsOpen V → S0 ⊆ V → (∀ y ∈ V, -y ∈ V) →
    (∀ y ∈ V ∩ unitThreeSphere, ContDiffAt ℝ ∞ Ψ y ∧ Ψ y ∈ unitThreeSphere ∧ Ψ (-y) = -Ψ y ∧
      IsContactAt Ψ y) →
    InjOn Ψ S0 →
    ∃ Φ : EquivariantSphereDiffeomorphism, ∃ U : Set Phase, IsOpen U ∧ S0 ⊆ U ∧
      ∀ y ∈ U ∩ unitThreeSphere, Φ.toFun y = Ψ y

/-- **Contact input** (Eliashberg's uniqueness of tight balls relative to the boundary). -/
def EliashbergRel : Prop :=
  ∀ (Φ : EquivariantSphereDiffeomorphism) (U : Set Phase), IsOpen U → S0 ⊆ U →
    (∀ y ∈ U ∩ unitThreeSphere, IsContactAt Φ.toFun y) →
    ∃ Ψ : SphereContacto, ∃ U' : Set Phase, IsOpen U' ∧ S0 ⊆ U' ∧
      ∀ y ∈ U' ∩ unitThreeSphere, Ψ.toFun y = Φ.toFun y

/-! ### Derivatives along the sphere -/

lemma sphere_curve {y v : Phase} (hy : y ∈ unitThreeSphere) (hv : phaseDot y v = 0) :
    HasDerivAt (fun s : ℝ => ν (y + s • v)) v 0 ∧ ν (y + (0 : ℝ) • v) = y ∧
      ∀ s : ℝ, ν (y + s • v) ∈ unitThreeSphere := by
  have h1 : nrm y = 1 := (mem_sphere_iff y).1 hy
  refine ⟨ν_line h1 hv, by simp [ν_of_sphere hy], fun s => ν_mem ?_⟩
  have : nrm (y + s • v) = 1 + s ^ 2 * nrm v := by rw [nrm_add_smul y v s hv, h1]
  rw [this]; nlinarith [nrm_nonneg v, sq_nonneg s]

/-- Maps agreeing on the sphere near `y` have the same tangential derivative. -/
lemma fderiv_tangent_congr {Φ Ψ : Phase → Phase} {y v : Phase} (hy : y ∈ unitThreeSphere)
    (hv : phaseDot y v = 0) (hΦ : DifferentiableAt ℝ Φ y) (hΨ : DifferentiableAt ℝ Ψ y)
    (heq : ∀ᶠ z in 𝓝 y, z ∈ unitThreeSphere → Φ z = Ψ z) :
    fderiv ℝ Φ y v = fderiv ℝ Ψ y v := by
  obtain ⟨hc, hc0, hcS⟩ := sphere_curve hy hv
  have hΦ0 : HasFDerivAt Φ (fderiv ℝ Φ y) (ν (y + (0 : ℝ) • v)) := by rw [hc0]; exact hΦ.hasFDerivAt
  have hΨ0 : HasFDerivAt Ψ (fderiv ℝ Ψ y) (ν (y + (0 : ℝ) • v)) := by rw [hc0]; exact hΨ.hasFDerivAt
  have h1 := HasFDerivAt.comp_hasDerivAt (l := Φ) (f := fun s : ℝ => ν (y + s • v)) (0 : ℝ) hΦ0 hc
  have h2 := HasFDerivAt.comp_hasDerivAt (l := Ψ) (f := fun s : ℝ => ν (y + s • v)) (0 : ℝ) hΨ0 hc
  have hcont : Tendsto (fun s : ℝ => ν (y + s • v)) (𝓝 0) (𝓝 y) := by
    have := hc.continuousAt; rw [ContinuousAt, hc0] at this; exact this
  have hev : (Φ ∘ fun s : ℝ => ν (y + s • v)) =ᶠ[𝓝 0] (Ψ ∘ fun s : ℝ => ν (y + s • v)) := by
    filter_upwards [hcont.eventually heq] with s hs
    exact hs (hcS s)
  exact (h1.congr_of_eventuallyEq hev.symm).unique h2

/-- The contact condition transfers between maps agreeing on the sphere near `y`. -/
lemma isContactAt_congr {Φ Ψ : Phase → Phase} {y : Phase} (hy : y ∈ unitThreeSphere)
    (hΦ : DifferentiableAt ℝ Φ y) (hΨ : DifferentiableAt ℝ Ψ y)
    (heq : ∀ᶠ z in 𝓝 y, z ∈ unitThreeSphere → Φ z = Ψ z) (h : IsContactAt Ψ y) :
    IsContactAt Φ y := by
  obtain ⟨a, ha, hc⟩ := h
  refine ⟨a, ha, fun v hv => ?_⟩
  have hy' : Φ y = Ψ y := heq.self_of_nhds hy
  rw [fderiv_tangent_congr hy hv hΦ hΨ heq, hy']
  exact hc v hv

/-- Tangential derivative of `Ψ ∘ ν` at a sphere point. -/
lemma fderiv_comp_ν {Ψ : Phase → Phase} {y v : Phase} (hy : y ∈ unitThreeSphere)
    (hv : phaseDot y v = 0) (hΨ : DifferentiableAt ℝ Ψ y) :
    fderiv ℝ (fun z => Ψ (ν z)) y v = fderiv ℝ Ψ y v := by
  have hn : nrm y ≠ 0 := by rw [(mem_sphere_iff y).1 hy]; norm_num
  have hνd : DifferentiableAt ℝ ν y := (ν_contDiffAt hn).differentiableAt (by simp)
  have hΨ' : DifferentiableAt ℝ Ψ (ν y) := by rw [ν_of_sphere hy]; exact hΨ
  have hcomp : DifferentiableAt ℝ (fun z => Ψ (ν z)) y := hΨ'.comp y hνd
  refine fderiv_tangent_congr hy hv hcomp hΨ ?_
  filter_upwards with z hz
  rw [ν_of_sphere hz]

lemma isContactAt_comp_ν {Ψ : Phase → Phase} {y : Phase} (hy : y ∈ unitThreeSphere)
    (hΨ : DifferentiableAt ℝ Ψ y) (h : IsContactAt Ψ y) : IsContactAt (fun z => Ψ (ν z)) y := by
  obtain ⟨a, ha, hc⟩ := h
  refine ⟨a, ha, fun v hv => ?_⟩
  rw [fderiv_comp_ν hy hv hΨ]
  show phaseRadialContact (Ψ (ν y)) _ = _
  rw [ν_of_sphere hy]
  exact hc v hv

end

end TopLevel

end

section
-- from Scratch/SE2.lean

/-!
# Sphere extension, part 2: the two hemispheres

`Cap σ = {y ∈ S³ | 0 < σ y₃}` is connected; if a homeomorphism `Ψ` of the sphere agrees with a
homeomorphism `Φ` near `S0`, then `Ψ (Cap σ) ⊆ Φ (Cap σ)`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff

namespace TopLevel

open SphereFlow

noncomputable section

/-- The open hemisphere on the side `σ` of `S0`. -/
def Cap (σ : ℝ) : Set Phase := {y | y ∈ unitThreeSphere ∧ 0 < σ * y 3}

lemma Cap_eq_image {σ : ℝ} : Cap σ = ν '' {y | 0 < σ * y 3} := by
  ext y; constructor
  · rintro ⟨hy, h3⟩; exact ⟨y, h3, ν_of_sphere hy⟩
  · rintro ⟨x, hx, rfl⟩
    have hn : nrm x ≠ 0 := by
      intro h; have := nrm_eq_zero h; rw [this] at hx; simp at hx
    refine ⟨ν_mem hn, ?_⟩
    have hpos : 0 < (Real.sqrt (nrm x))⁻¹ :=
      inv_pos.2 (Real.sqrt_pos.2 (lt_of_le_of_ne (nrm_nonneg x) (Ne.symm hn)))
    show 0 < σ * ((Real.sqrt (nrm x))⁻¹ * x 3)
    have : σ * ((Real.sqrt (nrm x))⁻¹ * x 3) = (Real.sqrt (nrm x))⁻¹ * (σ * x 3) := by ring
    rw [this]; exact mul_pos hpos hx

lemma Cap_isPreconnected (σ : ℝ) : IsPreconnected (Cap σ) := by
  rw [Cap_eq_image]
  have hconv : Convex ℝ {y : Phase | 0 < σ * y 3} := by
    intro a ha b hb s t hs ht hst
    show 0 < σ * (s • a + t • b) 3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have ha' : 0 < σ * a 3 := ha
    have hb' : 0 < σ * b 3 := hb
    rcases hs.lt_or_eq with hs | hs
    · nlinarith [mul_nonneg ht hb'.le]
    · subst hs; simp at hst; subst hst; simpa using hb'
  refine hconv.isPreconnected.image _ fun y hy => ?_
  have hn : nrm y ≠ 0 := by
    intro h; have := nrm_eq_zero h; rw [this] at hy; simp at hy
  exact (ν_contDiffAt hn).continuousAt.continuousWithinAt

lemma sphere_continuousOn {F : Phase → Phase} (h : ∀ y ∈ unitThreeSphere, ContDiffAt ℝ ∞ F y) :
    ContinuousOn F unitThreeSphere := fun y hy => (h y hy).continuousAt.continuousWithinAt

/-- A point of `Cap σ` inside any neighbourhood of `S0`. -/
lemma exists_Cap_mem {σ : ℝ} (hσ : σ ≠ 0) {U : Set Phase} (hU : IsOpen U) (hS : S0 ⊆ U) :
    ∃ y ∈ Cap σ, y ∈ U := by
  set p : Phase := ![0, 1, 0, 0]
  have hp : p ∈ S0 := ⟨by simp [p, nrm, phaseDot], by simp [p]⟩
  set e : Phase := ![0, 0, 0, σ]
  have hc : HasDerivAt (fun s : ℝ => ν (p + s • e)) e 0 :=
    ν_line hp.1 (by simp [p, e, phaseDot])
  have hcont : Tendsto (fun s : ℝ => ν (p + s • e)) (𝓝 0) (𝓝 p) := by
    have := hc.continuousAt
    rw [ContinuousAt, show ν (p + (0 : ℝ) • e) = p by simp [ν_of_sphere (S0_sphere hp)]] at this
    exact this
  have hU' : ∀ᶠ s in 𝓝[>] (0 : ℝ), ν (p + s • e) ∈ U ∧ s ∈ Ioi (0 : ℝ) :=
    ((hcont.eventually (hU.mem_nhds (hS hp))).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  obtain ⟨s, hsU, hs⟩ := hU'.exists
  have hs' : (0 : ℝ) < s := hs
  have hnpos : 0 < nrm (p + s • e) := by
    simp only [nrm, phaseDot, p, e]; simp; nlinarith [sq_nonneg (s * σ)]
  refine ⟨_, ⟨ν_mem hnpos.ne', ?_⟩, hsU⟩
  have hpos : 0 < (Real.sqrt (nrm (p + s • e)))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hnpos)
  show 0 < σ * ((Real.sqrt (nrm (p + s • e)))⁻¹ * (p + s • e) 3)
  have h3 : (p + s • e) 3 = s * σ := by simp [p, e]
  rw [h3]
  have : σ * ((Real.sqrt (nrm (p + s • e)))⁻¹ * (s * σ)) =
      (Real.sqrt (nrm (p + s • e)))⁻¹ * s * σ ^ 2 := by ring
  rw [this]
  exact mul_pos (mul_pos hpos hs') (lt_of_le_of_ne (sq_nonneg σ) (Ne.symm (pow_ne_zero 2 hσ)))

end

end TopLevel

end

section
-- from Scratch/SE3.lean

/-!
# Sphere extension, part 3: contactomorphisms agreeing near `S0` respect the hemispheres
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff

namespace TopLevel

open SphereFlow

noncomputable section

variable (Φ : EquivariantSphereDiffeomorphism) (Ψ : SphereContacto)

lemma S0_of_sphere {w : Phase} (hw : w ∈ unitThreeSphere) (h3 : w 3 = 0) : w ∈ S0 :=
  ⟨(mem_sphere_iff w).1 hw, h3⟩

/-- **`Ψ` maps each hemisphere into the corresponding `Φ`-hemisphere.** -/
theorem image_Cap_subset {U' : Set Phase} (hU' : IsOpen U') (hS : S0 ⊆ U')
    (heq : ∀ y ∈ U' ∩ unitThreeSphere, Ψ.toFun y = Φ.toFun y) {σ : ℝ} (hσ : σ ≠ 0) :
    Ψ.toFun '' Cap σ ⊆ Φ.toFun '' Cap σ := by
  have hcont := sphere_continuousOn Φ.inv_smooth
  obtain ⟨u, hu, hueq⟩ := continuousOn_iff'.1 hcont {y : Phase | 0 < σ * y 3}
    (isOpen_lt continuous_const (continuous_const.mul (continuous_apply 3)))
  obtain ⟨v, hv, hveq⟩ := continuousOn_iff'.1 hcont {y : Phase | σ * y 3 < 0}
    (isOpen_lt (continuous_const.mul (continuous_apply 3)) continuous_const)
  have hmemu : ∀ z, z ∈ u ∩ unitThreeSphere ↔ z ∈ unitThreeSphere ∧ 0 < σ * Φ.invFun z 3 := by
    intro z; rw [← hueq]; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hmemv : ∀ z, z ∈ v ∩ unitThreeSphere ↔ z ∈ unitThreeSphere ∧ σ * Φ.invFun z 3 < 0 := by
    intro z; rw [← hveq]; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  set S := Ψ.toFun '' Cap σ
  have hSpre : IsPreconnected S :=
    (Cap_isPreconnected σ).image _ ((sphere_continuousOn Ψ.smooth).mono fun y hy => hy.1)
  have hkey : ∀ z ∈ S, z ∈ unitThreeSphere ∧ σ * Φ.invFun z 3 ≠ 0 := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨Ψ.maps_sphere hy.1, fun h0 => ?_⟩
    have hz := Ψ.maps_sphere hy.1
    set w := Φ.invFun (Ψ.toFun y)
    have hw : w ∈ unitThreeSphere := Φ.inv_maps_sphere hz
    have hw3 : w 3 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h hσ
      · exact h
    have hwS := S0_of_sphere hw hw3
    have h1 : Ψ.toFun w = Ψ.toFun y := by
      rw [heq w ⟨hS hwS, hw⟩, Φ.right_inv _ hz]
    have h2 : w = y := by rw [← Ψ.left_inv w hw, h1, Ψ.left_inv y hy.1]
    have := hy.2; rw [← h2, hw3, mul_zero] at this; exact lt_irrefl 0 this
  have hsub : S ⊆ u ∪ v := by
    intro z hz
    obtain ⟨hzS, hne⟩ := hkey z hz
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr ((hmemv z).2 ⟨hzS, h⟩).1
    · exact Or.inl ((hmemu z).2 ⟨hzS, h⟩).1
  have hdisj : S ∩ (u ∩ v) = ∅ := by
    ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hz hzu hzv
    have hzS := (hkey z hz).1
    have h1 := ((hmemu z).1 ⟨hzu, hzS⟩).2
    have h2 := ((hmemv z).1 ⟨hzv, hzS⟩).2
    linarith
  obtain ⟨y₀, hy₀, hy₀U⟩ := exists_Cap_mem hσ hU' hS
  have hz₀ : Ψ.toFun y₀ ∈ u := by
    have he := heq y₀ ⟨hy₀U, hy₀.1⟩
    have hzS := Ψ.maps_sphere hy₀.1
    refine ((hmemu _).2 ⟨hzS, ?_⟩).1
    rw [he, Φ.left_inv y₀ hy₀.1]; exact hy₀.2
  rcases isPreconnected_iff_subset_of_disjoint.1 hSpre u v hu hv hsub hdisj with h | h
  · intro z hz
    have hzS := (hkey z hz).1
    have hpos := ((hmemu z).1 ⟨h hz, hzS⟩).2
    exact ⟨Φ.invFun z, ⟨Φ.inv_maps_sphere hzS, hpos⟩, Φ.right_inv z hzS⟩
  · exfalso
    have hmem : Ψ.toFun y₀ ∈ S := ⟨y₀, hy₀, rfl⟩
    have : Ψ.toFun y₀ ∈ S ∩ (u ∩ v) := ⟨hmem, hz₀, h hmem⟩
    rw [hdisj] at this; exact this

end

end TopLevel

end

section
-- from Scratch/SE4.lean

/-!
# Sphere extension, part 4: gluing

From an equivariant diffeomorphism `Φ` and a contactomorphism `Ψ` agreeing with it near `S0`,
`F = Ψ` on `y₃ ≥ 0` and `F = -Ψ(-·)` on `y₃ < 0` (precomposed with the radial projection `ν`) is an
equivariant contactomorphism agreeing with `Φ` on `S0`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff

namespace TopLevel

open SphereFlow

noncomputable section

lemma lam_neg_left' (y v : Phase) : phaseRadialContact (-y) v = -phaseRadialContact y v := by
  simp only [phaseRadialContact, phaseSymplecticForm, Pi.neg_apply]; ring

lemma isContactAt_of_eventuallyEq {F G : Phase → Phase} {y : Phase} (h : F =ᶠ[𝓝 y] G)
    (hG : IsContactAt G y) : IsContactAt F y := by
  obtain ⟨a, ha, hc⟩ := hG
  exact ⟨a, ha, fun v hv => by rw [h.eq_of_nhds, h.fderiv_eq]; exact hc v hv⟩

lemma nrm_ne_of_sphere {y : Phase} (hy : y ∈ unitThreeSphere) : nrm y ≠ 0 := by
  rw [(mem_sphere_iff y).1 hy]; norm_num

lemma ν_three (z : Phase) : ν z 3 = (Real.sqrt (nrm z))⁻¹ * z 3 := rfl

lemma ν_three_pos {z : Phase} (h : 0 < z 3) : 0 < ν z 3 := by
  have hn : nrm z ≠ 0 := by intro h0; rw [nrm_eq_zero h0] at h; simp at h
  rw [ν_three]
  exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (lt_of_le_of_ne (nrm_nonneg z) (Ne.symm hn)))) h

lemma ν_three_neg {z : Phase} (h : z 3 < 0) : ν z 3 < 0 := by
  have h' : 0 < (-z) 3 := by simp; linarith
  have := ν_three_pos h'
  rw [ν_neg] at this; simpa using this

/-- Eventually `ν z` stays in an open set containing the sphere point `y`, and on the sphere. -/
lemma ev_ν {y : Phase} (hy : y ∈ unitThreeSphere) {W : Set Phase} (hW : IsOpen W) (hyW : y ∈ W) :
    ∀ᶠ z in 𝓝 y, ν z ∈ W ∧ ν z ∈ unitThreeSphere := by
  have hn := nrm_ne_of_sphere hy
  have hc : ContinuousAt ν y := (ν_contDiffAt hn).continuousAt
  have hc' : ContinuousAt nrm y := nrm_contDiff.continuous.continuousAt
  have h1 : ∀ᶠ z in 𝓝 y, ν z ∈ W := hc.eventually (by rw [ν_of_sphere hy]; exact hW.mem_nhds hyW)
  have h2 : ∀ᶠ z in 𝓝 y, nrm z ≠ 0 := hc'.eventually (isOpen_ne.mem_nhds hn)
  filter_upwards [h1, h2] with z hz1 hz2
  exact ⟨hz1, ν_mem hz2⟩

/-- Gluing data. -/
structure GlueData where
  Φ : EquivariantSphereDiffeomorphism
  Ψ : SphereContacto
  U : Set Phase
  hU : IsOpen U
  hS : S0 ⊆ U
  heq : ∀ y ∈ U ∩ unitThreeSphere, Ψ.toFun y = Φ.toFun y

namespace GlueData

variable (G : GlueData)

/-- The symmetric part of the agreement neighbourhood. -/
def U2 : Set Phase := G.U ∩ (fun y => -y) ⁻¹' G.U

lemma U2_open : IsOpen G.U2 := G.hU.inter (G.hU.preimage continuous_neg)

lemma S0_U2 {y : Phase} (hy : y ∈ S0) : y ∈ G.U2 := ⟨G.hS hy, G.hS (S0_neg hy)⟩

lemma neg_U2 {y : Phase} (hy : y ∈ G.U2) : -y ∈ G.U2 := ⟨hy.2, by simpa using hy.1⟩

lemma eqΦ {y : Phase} (hy : y ∈ unitThreeSphere) (hyU : y ∈ G.U2) : G.Ψ.toFun y = G.Φ.toFun y :=
  G.heq y ⟨hyU.1, hy⟩

lemma neg_sphere' {y : Phase} (hy : y ∈ unitThreeSphere) : -y ∈ unitThreeSphere := by
  rw [mem_sphere_iff] at *; rw [nrm_neg]; exact hy

lemma Φinv_neg {z : Phase} (hz : z ∈ unitThreeSphere) : G.Φ.invFun (-z) = -G.Φ.invFun z := by
  have hw := G.Φ.inv_maps_sphere hz
  have h1 : G.Φ.toFun (-G.Φ.invFun z) = -z := by rw [G.Φ.antipodal _ hw, G.Φ.right_inv z hz]
  rw [← h1, G.Φ.left_inv _ (neg_sphere' hw)]

lemma Ψ_neg_U2 {y : Phase} (hy : y ∈ unitThreeSphere) (hyU : y ∈ G.U2) :
    G.Ψ.toFun (-y) = -G.Ψ.toFun y := by
  rw [G.eqΦ (neg_sphere' hy) (G.neg_U2 hyU), G.eqΦ hy hyU, G.Φ.antipodal y hy]

/-- The glued map on the sphere. -/
def H (y : Phase) : Phase := if 0 ≤ y 3 then G.Ψ.toFun y else -G.Ψ.toFun (-y)

/-- The glued inverse on the sphere. -/
def H' (z : Phase) : Phase :=
  if 0 ≤ G.Φ.invFun z 3 then G.Ψ.invFun z else -G.Ψ.invFun (-z)

lemma H_eq {y : Phase} (hy : y ∈ unitThreeSphere) (h : 0 < y 3 ∨ y ∈ G.U2) :
    G.H y = G.Ψ.toFun y := by
  unfold H
  split_ifs with h3
  · rfl
  · rcases h with h | h
    · exact absurd h.le h3
    · rw [G.Ψ_neg_U2 hy h, neg_neg]

lemma H_eq_neg {y : Phase} (h : y 3 < 0) : G.H y = -G.Ψ.toFun (-y) := by
  unfold H; rw [if_neg (not_le.2 h)]

lemma cases_sphere {y : Phase} (hy : y ∈ unitThreeSphere) : (0 < y 3 ∨ y ∈ G.U2) ∨ y 3 < 0 := by
  rcases lt_trichotomy (y 3) 0 with h | h | h
  · exact Or.inr h
  · exact Or.inl (Or.inr (G.S0_U2 (S0_of_sphere hy h)))
  · exact Or.inl (Or.inl h)

/-- The glued map. -/
def F (y : Phase) : Phase := G.H (ν y)

/-- The glued inverse. -/
def Finv (z : Phase) : Phase := G.H' (ν z)

lemma F_ev_pos {y : Phase} (hy : y ∈ unitThreeSphere) (h : 0 < y 3 ∨ y ∈ G.U2) :
    G.F =ᶠ[𝓝 y] fun z => G.Ψ.toFun (ν z) := by
  rcases h with h | h
  · have hc : ContinuousAt (fun z : Phase => z 3) y := (continuous_apply 3).continuousAt
    filter_upwards [hc.eventually (lt_mem_nhds h),
      ev_ν hy isOpen_univ (mem_univ y)] with z hz hz2
    exact G.H_eq hz2.2 (Or.inl (ν_three_pos hz))
  · filter_upwards [ev_ν hy G.U2_open h] with z hz
    exact G.H_eq hz.2 (Or.inr hz.1)

lemma F_ev_neg {y : Phase} (hy : y ∈ unitThreeSphere) (h : y 3 < 0) :
    G.F =ᶠ[𝓝 y] fun z => -G.Ψ.toFun (-ν z) := by
  have hc : ContinuousAt (fun z : Phase => z 3) y := (continuous_apply 3).continuousAt
  filter_upwards [hc.eventually (gt_mem_nhds h)] with z hz
  exact G.H_eq_neg (ν_three_neg hz)

lemma F_sphere {y : Phase} (hy : y ∈ unitThreeSphere) : G.F y = G.H y := by
  rw [F, ν_of_sphere hy]

lemma Ψν_smooth {y : Phase} (hy : y ∈ unitThreeSphere) :
    ContDiffAt ℝ ∞ (fun z => G.Ψ.toFun (ν z)) y := by
  have hΨ : ContDiffAt ℝ ∞ G.Ψ.toFun (ν y) := by rw [ν_of_sphere hy]; exact G.Ψ.smooth y hy
  exact hΨ.comp y (ν_contDiffAt (nrm_ne_of_sphere hy))

/-- `z ↦ -Ψ(-z)`. -/
def Ψn (z : Phase) : Phase := -G.Ψ.toFun (-z)

lemma Ψn_smooth {y : Phase} (hy : y ∈ unitThreeSphere) : ContDiffAt ℝ ∞ G.Ψn y := by
  have h := (G.Ψ.smooth _ (neg_sphere' hy)).comp y (contDiff_neg.contDiffAt (x := y))
  exact h.neg

lemma Ψn_hasFDerivAt {y : Phase} (hy : y ∈ unitThreeSphere) :
    HasFDerivAt G.Ψn (-((fderiv ℝ G.Ψ.toFun (-y)).comp (-ContinuousLinearMap.id ℝ Phase))) y := by
  have hΨ := ((G.Ψ.smooth _ (neg_sphere' hy)).differentiableAt (by simp)).hasFDerivAt
  have hneg : HasFDerivAt (fun z : Phase => -z) (-ContinuousLinearMap.id ℝ Phase) y :=
    (hasFDerivAt_id y).neg
  have hΨ' : HasFDerivAt G.Ψ.toFun (fderiv ℝ G.Ψ.toFun (-y)) ((fun z : Phase => -z) y) := hΨ
  exact (hΨ'.comp y hneg).neg

lemma Ψn_contact {y : Phase} (hy : y ∈ unitThreeSphere) : IsContactAt G.Ψn y := by
  obtain ⟨a, ha, hc⟩ := G.Ψ.contact _ (neg_sphere' hy)
  refine ⟨a, ha, fun v hv => ?_⟩
  rw [(G.Ψn_hasFDerivAt hy).fderiv]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_neg, neg_neg]
  have hv' : phaseDot (-y) v = 0 := by simp [phaseDot] at hv ⊢; linarith
  rw [Ψn, lam_neg_left', hc v hv', lam_neg_left']; ring

lemma Ψnν_smooth {y : Phase} (hy : y ∈ unitThreeSphere) :
    ContDiffAt ℝ ∞ (fun z => -G.Ψ.toFun (-ν z)) y := by
  have hΨ : ContDiffAt ℝ ∞ G.Ψn (ν y) := by rw [ν_of_sphere hy]; exact G.Ψn_smooth hy
  exact hΨ.comp y (ν_contDiffAt (nrm_ne_of_sphere hy))

lemma F_smooth {y : Phase} (hy : y ∈ unitThreeSphere) : ContDiffAt ℝ ∞ G.F y := by
  rcases G.cases_sphere hy with h | h
  · exact (G.Ψν_smooth hy).congr_of_eventuallyEq (G.F_ev_pos hy h)
  · exact (G.Ψnν_smooth hy).congr_of_eventuallyEq (G.F_ev_neg hy h)

lemma F_contact {y : Phase} (hy : y ∈ unitThreeSphere) : IsContactAt G.F y := by
  rcases G.cases_sphere hy with h | h
  · refine isContactAt_of_eventuallyEq (G.F_ev_pos hy h) ?_
    exact isContactAt_comp_ν hy ((G.Ψ.smooth y hy).differentiableAt (by simp)) (G.Ψ.contact y hy)
  · refine isContactAt_of_eventuallyEq (G.F_ev_neg hy h) ?_
    exact isContactAt_comp_ν (Ψ := G.Ψn) hy ((G.Ψn_smooth hy).differentiableAt (by simp))
      (G.Ψn_contact hy)

lemma H_sphere {y : Phase} (hy : y ∈ unitThreeSphere) : G.H y ∈ unitThreeSphere := by
  unfold H; split_ifs
  · exact G.Ψ.maps_sphere hy
  · exact neg_sphere' (G.Ψ.maps_sphere (neg_sphere' hy))

lemma H'_sphere {z : Phase} (hz : z ∈ unitThreeSphere) : G.H' z ∈ unitThreeSphere := by
  unfold H'; split_ifs
  · exact G.Ψ.inv_maps_sphere hz
  · exact neg_sphere' (G.Ψ.inv_maps_sphere (neg_sphere' hz))

end GlueData

end

end TopLevel

end

section
-- from Scratch/SE5.lean

/-!
# Sphere extension, part 5: the glued map is an equivariant contactomorphism
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff

namespace TopLevel

open SphereFlow

noncomputable section

namespace GlueData

variable (G : GlueData)

lemma sgn_pos {y : Phase} (hy : y ∈ unitThreeSphere) (h : 0 < y 3) :
    0 < G.Φ.invFun (G.Ψ.toFun y) 3 := by
  obtain ⟨w, hw, hwe⟩ := image_Cap_subset G.Φ G.Ψ G.hU G.hS G.heq one_ne_zero
    (show G.Ψ.toFun y ∈ G.Ψ.toFun '' Cap 1 from ⟨y, ⟨hy, by simpa using h⟩, rfl⟩)
  rw [← hwe, G.Φ.left_inv w hw.1]; simpa using hw.2

lemma sgn_neg {y : Phase} (hy : y ∈ unitThreeSphere) (h : y 3 < 0) :
    G.Φ.invFun (G.Ψ.toFun y) 3 < 0 := by
  obtain ⟨w, hw, hwe⟩ := image_Cap_subset G.Φ G.Ψ G.hU G.hS G.heq (by norm_num : (-1 : ℝ) ≠ 0)
    (show G.Ψ.toFun y ∈ G.Ψ.toFun '' Cap (-1) from ⟨y, ⟨hy, by linarith⟩, rfl⟩)
  rw [← hwe, G.Φ.left_inv w hw.1]; have := hw.2; linarith

lemma sgn_zero {y : Phase} (hy : y ∈ unitThreeSphere) (h : y 3 = 0) :
    G.Φ.invFun (G.Ψ.toFun y) = y := by
  rw [G.eqΦ hy (G.S0_U2 (S0_of_sphere hy h)), G.Φ.left_inv y hy]

lemma left_inv' {y : Phase} (hy : y ∈ unitThreeSphere) : G.Finv (G.F y) = y := by
  rw [G.F_sphere hy, Finv, ν_of_sphere (G.H_sphere hy)]
  rcases lt_trichotomy (y 3) 0 with h | h | h
  · rw [G.H_eq_neg h]
    have hny : -y ∈ unitThreeSphere := GlueData.neg_sphere' hy
    have hs := G.sgn_pos hny (by simp; linarith)
    have hz := G.Ψ.maps_sphere hny
    unfold H'
    rw [G.Φinv_neg hz, if_neg (by simp; linarith), neg_neg, G.Ψ.left_inv _ hny, neg_neg]
  · have hH : G.H y = G.Ψ.toFun y := G.H_eq hy (Or.inr (G.S0_U2 (S0_of_sphere hy h)))
    unfold H'
    rw [hH, G.sgn_zero hy h, if_pos (le_of_eq h.symm), G.Ψ.left_inv y hy]
  · rw [G.H_eq hy (Or.inl h)]
    unfold H'
    rw [if_pos (G.sgn_pos hy h).le, G.Ψ.left_inv y hy]

lemma right_inv' {z : Phase} (hz : z ∈ unitThreeSphere) : G.F (G.Finv z) = z := by
  rw [Finv, ν_of_sphere hz, G.F_sphere (G.H'_sphere hz)]
  unfold H'
  split_ifs with h
  · set y := G.Ψ.invFun z
    have hy : y ∈ unitThreeSphere := G.Ψ.inv_maps_sphere hz
    have hΨy : G.Ψ.toFun y = z := G.Ψ.right_inv z hz
    have h3 : 0 ≤ y 3 := by
      by_contra hc
      have := G.sgn_neg hy (not_le.1 hc)
      rw [hΨy] at this; linarith
    unfold H; rw [if_pos h3, hΨy]
  · set w := G.Ψ.invFun (-z)
    have hnz := GlueData.neg_sphere' hz
    have hw : w ∈ unitThreeSphere := G.Ψ.inv_maps_sphere hnz
    have hΨw : G.Ψ.toFun w = -z := G.Ψ.right_inv _ hnz
    have hpos : 0 < G.Φ.invFun (G.Ψ.toFun w) 3 := by
      rw [hΨw, G.Φinv_neg hz]; simp; linarith
    have h3 : 0 < w 3 := by
      rcases lt_trichotomy (w 3) 0 with h' | h' | h'
      · have := G.sgn_neg hw h'; linarith
      · have := G.sgn_zero hw h'; rw [this, h'] at hpos; exact absurd hpos (lt_irrefl 0)
      · exact h'
    rw [G.H_eq_neg (show (-w) 3 < 0 by simp; linarith), neg_neg, hΨw, neg_neg]

lemma Finv_smooth {z : Phase} (hz : z ∈ unitThreeSphere) : ContDiffAt ℝ ∞ G.Finv z := by
  have hn := nrm_ne_of_sphere hz
  have hνc : ContinuousAt ν z := (ν_contDiffAt hn).continuousAt
  have hΦc : ContinuousAt (fun z' => G.Φ.invFun (ν z')) z := by
    have : ContinuousAt G.Φ.invFun (ν z) := by
      rw [ν_of_sphere hz]; exact (G.Φ.inv_smooth z hz).continuousAt
    exact this.comp hνc
  have hS := ev_ν hz isOpen_univ (mem_univ z)
  rcases lt_trichotomy (G.Φ.invFun z 3) 0 with h | h | h
  · -- the lower branch
    have hc3 : ContinuousAt (fun z' => G.Φ.invFun (ν z') 3) z := (continuous_apply 3).continuousAt.comp hΦc
    have hev : G.Finv =ᶠ[𝓝 z] fun z' => -G.Ψ.invFun (-ν z') := by
      filter_upwards [hc3.eventually (gt_mem_nhds (show G.Φ.invFun (ν z) 3 < 0 by rw [ν_of_sphere hz]; exact h))] with z' hz'
      rw [Finv, H', if_neg (not_le.2 hz')]
    have hsm : ContDiffAt ℝ ∞ (fun z' => -G.Ψ.invFun (-ν z')) z := by
      have h1 : ContDiffAt ℝ ∞ (fun u => -G.Ψ.invFun (-u)) (ν z) := by
        rw [ν_of_sphere hz]
        exact ((G.Ψ.inv_smooth _ (GlueData.neg_sphere' hz)).comp z
          (contDiff_neg.contDiffAt (x := z))).neg
      exact h1.comp z (ν_contDiffAt hn)
    exact hsm.congr_of_eventuallyEq hev
  · -- the seam: `Finv = Φ⁻¹` nearby
    have hw : G.Φ.invFun z ∈ G.U2 := G.S0_U2 (S0_of_sphere (G.Φ.inv_maps_sphere hz) h)
    have hev : G.Finv =ᶠ[𝓝 z] fun z' => G.Φ.invFun (ν z') := by
      filter_upwards [hΦc.eventually (G.U2_open.mem_nhds (show G.Φ.invFun (ν z) ∈ G.U2 by rw [ν_of_sphere hz]; exact hw)), hS]
        with z' hz' hz2
      set u := ν z'
      have hu := hz2.2
      set w' := G.Φ.invFun u
      have hw' : w' ∈ unitThreeSphere := G.Φ.inv_maps_sphere hu
      have h1 : G.Ψ.toFun w' = u := by rw [G.eqΦ hw' hz', G.Φ.right_inv u hu]
      have h2 : G.Ψ.invFun u = w' := by rw [← h1, G.Ψ.left_inv w' hw']
      have h3 : G.Ψ.invFun (-u) = -w' := by
        rw [← h1, ← G.Ψ_neg_U2 hw' hz', G.Ψ.left_inv _ (GlueData.neg_sphere' hw')]
      show G.H' u = w'
      unfold H'; split_ifs
      · exact h2
      · rw [h3, neg_neg]
    have hsm : ContDiffAt ℝ ∞ (fun z' => G.Φ.invFun (ν z')) z := by
      have h1 : ContDiffAt ℝ ∞ G.Φ.invFun (ν z) := by rw [ν_of_sphere hz]; exact G.Φ.inv_smooth z hz
      exact h1.comp z (ν_contDiffAt hn)
    exact hsm.congr_of_eventuallyEq hev
  · -- the upper branch
    have hc3 : ContinuousAt (fun z' => G.Φ.invFun (ν z') 3) z := (continuous_apply 3).continuousAt.comp hΦc
    have hev : G.Finv =ᶠ[𝓝 z] fun z' => G.Ψ.invFun (ν z') := by
      filter_upwards [hc3.eventually (lt_mem_nhds (show 0 < G.Φ.invFun (ν z) 3 by rw [ν_of_sphere hz]; exact h))] with z' hz'
      rw [Finv, H', if_pos hz'.le]
    have hsm : ContDiffAt ℝ ∞ (fun z' => G.Ψ.invFun (ν z')) z := by
      have h1 : ContDiffAt ℝ ∞ G.Ψ.invFun (ν z) := by rw [ν_of_sphere hz]; exact G.Ψ.inv_smooth z hz
      exact h1.comp z (ν_contDiffAt hn)
    exact hsm.congr_of_eventuallyEq hev

lemma F_antipodal {y : Phase} (hy : y ∈ unitThreeSphere) : G.F (-y) = -G.F y := by
  have hny := GlueData.neg_sphere' hy
  rw [G.F_sphere hy, G.F_sphere hny]
  rcases lt_trichotomy (y 3) 0 with h | h | h
  · rw [G.H_eq_neg h, G.H_eq hny (Or.inl (by simp; linarith)), neg_neg]
  · have hU := G.S0_U2 (S0_of_sphere hy h)
    rw [G.H_eq hy (Or.inr hU), G.H_eq hny (Or.inr (G.neg_U2 hU)), G.Ψ_neg_U2 hy hU]
  · rw [G.H_eq hy (Or.inl h), G.H_eq_neg (show (-y) 3 < 0 by simp; linarith), neg_neg]

/-- **The glued equivariant contactomorphism.** -/
def esc : EquivariantSphereContactomorphism where
  toFun := G.F
  invFun := G.Finv
  smooth _ hy := G.F_smooth hy
  inv_smooth _ hz := G.Finv_smooth hz
  maps_sphere _ hy := by rw [G.F_sphere hy]; exact G.H_sphere hy
  inv_maps_sphere _ hz := by rw [Finv, ν_of_sphere hz]; exact G.H'_sphere hz
  left_inv _ hy := G.left_inv' hy
  right_inv _ hz := G.right_inv' hz
  antipodal _ hy := G.F_antipodal hy
  contact _ hy := G.F_contact hy

lemma esc_S0 {y : Phase} (hy : y ∈ S0) : G.esc.toFun y = G.Φ.toFun y := by
  show G.F y = _
  have hyS := S0_sphere hy
  rw [G.F_sphere hyS, G.H_eq hyS (Or.inr (G.S0_U2 hy)), G.eqΦ hyS (G.S0_U2 hy)]

end GlueData

end

end TopLevel

end

section
-- adapters to the child theorems
open scoped ContDiff
open Set
namespace TopLevel
open SphereFlow
theorem germ_of_admissible {f N : Phase → Phase} (hA : Admissible f N) :
    ∃ Ψ : Phase → Phase, ∃ V : Set Phase, IsOpen V ∧ f₀ '' S0 ⊆ V ∧ (∀ y ∈ V, -y ∈ V) ∧
      (∀ x ∈ S0, Ψ (f₀ x) = f x) ∧
      ∀ y ∈ V ∩ unitThreeSphere, ContDiffAt ℝ ∞ Ψ y ∧ Ψ y ∈ unitThreeSphere ∧
        Ψ (-y) = -Ψ y ∧ ∃ a : ℝ, 0 < a ∧ ∀ v : Phase, phaseDot y v = 0 →
          phaseRadialContact (Ψ y) (fderiv ℝ Ψ y v) = a * phaseRadialContact y v := by
  obtain ⟨Ψ, V, hV, hS, hsymm, hf, hp⟩ := admissible_sphere_germ f N hA
  exact ⟨Ψ, V, hV, by rintro _ ⟨x, hx, rfl⟩; exact hS hx, hsymm, hf, hp⟩
end TopLevel
namespace Conj
theorem conjugateConstruction : TopLevel.ConjugateConstruction :=
  fun h K D => conjugateSphere_of_noPeriodic h K D
end Conj
end

section
-- from Scratch/SE6.lean

/-!
# Sphere extension, part 6: assembly

`SphereExtension ⇐ TopExtension ∧ EliashbergRel`, and the target theorem from
`TopExtension`, `EliashbergRel` and the platform's Bennequin theorem (through `Bridge.tight`), with
the conjugate construction proven (`Conj.conjugateConstruction`).
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff

namespace TopLevel

open SphereFlow

noncomputable section

/-- **`SphereExtension` from the two classical inputs.** -/
theorem sphereExtension_of (htop : TopExtension) (hel : EliashbergRel) : SphereExtension := by
  intro f N hA
  obtain ⟨Ψ0, V, hV, hSV, hsymm, hΨf, hprops⟩ := germ_of_admissible hA
  have hS0V : S0 ⊆ V := fun x hx => hSV ⟨x, hx, rfl⟩
  have hinj : InjOn Ψ0 S0 := fun x hx x' hx' h => by
    have e1 := hΨf x hx
    have e2 := hΨf x' hx'
    simp only [f₀, id] at e1 e2
    rw [e1, e2] at h
    exact hA.surf.inj hx hx' h
  have hprops' : ∀ y ∈ V ∩ unitThreeSphere, ContDiffAt ℝ ∞ Ψ0 y ∧ Ψ0 y ∈ unitThreeSphere ∧
      Ψ0 (-y) = -Ψ0 y ∧ IsContactAt Ψ0 y := fun y hy => by
    obtain ⟨h1, h2, h3, h4⟩ := hprops y hy
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨Φ, U, hU, hSU, hΦ⟩ := htop Ψ0 V hV hS0V hsymm hprops' hinj
  have hcont : ∀ y ∈ (U ∩ V) ∩ unitThreeSphere, IsContactAt Φ.toFun y := by
    rintro y ⟨⟨hyU, hyV⟩, hyS⟩
    refine isContactAt_congr hyS ((Φ.smooth y hyS).differentiableAt (by simp))
      ((hprops' y ⟨hyV, hyS⟩).1.differentiableAt (by simp)) ?_ (hprops' y ⟨hyV, hyS⟩).2.2.2
    filter_upwards [hU.mem_nhds hyU] with z hz hzS
    exact hΦ z ⟨hz, hzS⟩
  obtain ⟨Ψ, U', hU', hSU', hΨΦ⟩ :=
    hel Φ (U ∩ V) (hU.inter hV) (fun x hx => ⟨hSU hx, hS0V hx⟩) hcont
  let G : GlueData := ⟨Φ, Ψ, U', hU', hSU', hΨΦ⟩
  refine ⟨G.esc, fun x hx => ?_⟩
  rw [G.esc_S0 hx]
  show Φ.toFun x = f x
  have e1 := hΨf x hx
  simp only [f₀, id] at e1
  rw [hΦ x ⟨hSU hx, S0_sphere hx⟩, e1]

/-- **The target theorem**, from Alexander/Smale (`TopExtension`), Eliashberg (`EliashbergRel`)
and Bennequin (the platform theorem `FiniteEnergyPlane.charField_eq_zero_of_periodic`, used by
`Bridge.tight`). -/
theorem target_of (htop : TopExtension) (hel : EliashbergRel) (K L : Set Phase)
    (DK : PositiveEllipticRationalDisk K) (DL : PositiveEllipticRationalDisk L) :
    ∃ F : EquivariantSphereContactomorphism, F.toFun '' K = L :=
  target_conditional (sphereExtension_of htop hel) Bridge.tight Conj.conjugateConstruction K L DK DL

end

end TopLevel

end

end BirkhoffGlobalSection

open BirkhoffGlobalSection in
theorem solution (K L : Set Phase) (DK : PositiveEllipticRationalDisk K)
    (DL : PositiveEllipticRationalDisk L) :
    ∃ F : EquivariantSphereContactomorphism, F.toFun '' K = L :=
  TopLevel.target_of equivariant_contact_germ_extends_to_diffeomorphism
    contactomorphism_rel_equator K L DK DL
