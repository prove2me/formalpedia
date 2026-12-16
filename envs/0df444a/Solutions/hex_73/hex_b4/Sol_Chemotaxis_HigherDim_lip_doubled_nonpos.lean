-- Prove2me | solution 1 for Chemotaxis.HigherDim.lip_doubled_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:06:57.449789+00:00
-- url     : https://prove2.me/submissions/d073fc1e-e59a-4b03-9f3c-bfcaed1b0e21

import Definitions.hex_22.hex_30.Def_Chemotaxis_HigherDim_DomainGeometry
import Mathlib
import Theorems.hex_af.hex_3a.Thm_Chemotaxis_HigherDim_lip_laplacian_sub_le_of_doubled_max

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology Laplacian
namespace Chemotaxis.HigherDim
open Laplacian InnerProductSpace
open scoped ContDiff
/-- A smooth defining function is twice continuously differentiable at each point. -/
lemma contDiffAt_two_of_smooth {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ContDiff ℝ ∞ φ) (x : EuclideanSpace ℝ (Fin n)) : ContDiffAt ℝ 2 φ x :=
  (contDiff_infty.1 h 2).contDiffAt
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology
open Laplacian InnerProductSpace
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim
/-- The Lipschitz doubling penalty is symmetric in its two arguments. -/
lemma lipPen_comm {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (A lam D : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    lipPen φ A lam D x y = lipPen φ A lam D y x := by
  rw [lipPen, lipPen, norm_sub_rev, add_comm (φ x)]
/-- The penalty is continuous, including on the diagonal. -/
lemma continuous_lipPen {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Continuous φ) (A lam D : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      lipPen φ A lam D p.1 p.2) := by
  unfold lipPen lipModulus
  fun_prop
/-- Bounds for the quadratic modulus and its first derivative on the relevant interval. -/
lemma lipModulus_bounds {D r : ℝ} (hD : 0 < D) (hr : 0 ≤ r) (hrD : r ≤ D) :
    (3 / 4 : ℝ) * r ≤ lipModulus D r ∧ lipModulus D r ≤ r ∧
      0 ≤ 1 - r / (2 * D) ∧ 1 - r / (2 * D) ≤ 1 := by
  have hq0 : 0 ≤ r ^ 2 / (4 * D) := div_nonneg (sq_nonneg r) (by positivity)
  have hq : r ^ 2 / (4 * D) ≤ r / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * D)).2
    nlinarith [mul_nonneg hr (sub_nonneg.2 hrD)]
  have ht0 : 0 ≤ r / (2 * D) := div_nonneg hr (by positivity)
  have ht : r / (2 * D) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * D)).2
    nlinarith
  dsimp [lipModulus]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology
open Laplacian InnerProductSpace
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim
/-- The outward derivative bracket for the quadratic modulus is positive
once its exponential weight dominates the quadratic boundary error. -/
lemma lipModulus_boundary_bracket_pos {D r lam κ H p q : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hrD : r ≤ D)
    (hlam : 0 ≤ lam) (hH : 0 ≤ H) (hκ : κ ≤ q)
    (hlarge : 2 * H < lam * κ) (hp : -(H * r ^ 2) ≤ p) :
    0 < (1 - r / (2 * D)) * (p / r) + lam * lipModulus D r * q := by
  obtain ⟨hlo, _, hd0, hd1⟩ := lipModulus_bounds hD hr.le hrD
  have hω0 : 0 ≤ lipModulus D r := by
    nlinarith
  have hhalf : r / 2 ≤ lipModulus D r := by
    linarith
  have hpdiv : -(H * r) ≤ p / r := by
    apply (le_div_iff₀ hr).2
    nlinarith
  have hscale : -(H * r) ≤ (1 - r / (2 * D)) * (-(H * r)) := by
    have h := mul_le_mul_of_nonneg_right hd1 (mul_nonneg hH hr.le)
    nlinarith
  have hfirst : -(H * r) ≤ (1 - r / (2 * D)) * (p / r) :=
    hscale.trans (mul_le_mul_of_nonneg_left hpdiv hd0)
  have hlamκ : 0 < lam * κ := by
    linarith
  have hκq : lam * κ ≤ lam * q :=
    mul_le_mul_of_nonneg_left hκ hlam
  have hsecond : H * r < lam * lipModulus D r * q := by
    calc
      H * r < (lam * κ) * (r / 2) := by
        have h := mul_lt_mul_of_pos_right hlarge hr
        nlinarith
      _ ≤ (lam * κ) * lipModulus D r :=
        mul_le_mul_of_nonneg_left hhalf hlamκ.le
      _ ≤ (lam * q) * lipModulus D r :=
        mul_le_mul_of_nonneg_right hκq hω0
      _ = lam * lipModulus D r * q := by ring
  linarith
/-- At a boundary point the quadratic doubling penalty has a strictly
positive derivative in the outward gradient direction. -/
theorem lipPen_deriv_pos {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} {A lam κ H D : ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hxy : x ≠ y)
    (hD : 0 < D) (hrD : ‖x - y‖ ≤ D)
    (hA : 0 < A) (hlam : 0 ≤ lam) (hH : 0 ≤ H)
    (hκ : κ ≤ ‖gradient φ x‖ ^ 2)
    (hlarge : 2 * H < lam * κ)
    (hquad : -(H * ‖x - y‖ ^ 2) ≤ fderiv ℝ φ x (x - y)) :
    ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      HasFDerivAt (fun z => lipPen φ A lam D z y) L x ∧
        0 < L (gradient φ x) := by
  set r : ℝ := ‖x - y‖ with hrdef
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set g := gradient φ x with hg
  have hgg : fderiv ℝ φ x g = ‖g‖ ^ 2 := by
    rw [hg, fderiv_gradient_self]
  set p := fderiv ℝ φ x (x - y) with hp
  have hin : inner ℝ (x - y) g = p := by
    rw [real_inner_comm, hg, gradient, InnerProductSpace.toDual_symm_apply]
  obtain ⟨Lsq, hsq, hLsq⟩ :
      ∃ Lsq : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
        HasFDerivAt
          (fun z : EuclideanSpace ℝ (Fin n) => ‖z - y‖ ^ 2) Lsq x ∧
          Lsq g = 2 * p := by
    refine ⟨_, ((hasFDerivAt_id x).sub_const y).norm_sq, ?_⟩
    rw [← hin]
    simp [-map_sub]
  have hnorm : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) => ‖z - y‖)
      ((1 / (2 * r)) • Lsq) x := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using
      hsq.sqrt (pow_pos hr 2).ne'
  have hmod : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) => lipModulus D ‖z - y‖)
      (((1 / (2 * r)) • Lsq) - ((4 * D)⁻¹ • Lsq)) x := by
    simpa only [lipModulus, div_eq_mul_inv] using
      hnorm.fun_sub (hsq.mul_const ((4 * D)⁻¹))
  set E := Real.exp (lam * (φ x + φ y)) with hEdef
  have hE : HasFDerivAt
      (fun z => Real.exp (lam * (φ z + φ y)))
      (E • (lam • fderiv ℝ φ x)) x :=
    ((hφ.hasFDerivAt.add_const (φ y)).const_mul lam).exp
  have hbracket :
      0 < (1 - r / (2 * D)) * (p / r) +
        lam * lipModulus D r * ‖g‖ ^ 2 :=
    lipModulus_boundary_bracket_pos hD hr hrD hlam hH hκ hlarge hquad
  have hvalue :
      lipModulus D r * (E * (lam * ‖g‖ ^ 2)) +
          E * ((1 / (2 * r)) * (2 * p) - (4 * D)⁻¹ * (2 * p)) =
        E * ((1 - r / (2 * D)) * (p / r) +
          lam * lipModulus D r * ‖g‖ ^ 2) := by
    field_simp [hr.ne', hD.ne']
    ring
  refine ⟨A •
    (lipModulus D r • (E • (lam • fderiv ℝ φ x)) +
      E • (((1 / (2 * r)) • Lsq) - ((4 * D)⁻¹ • Lsq))), ?_, ?_⟩
  · simpa only [lipPen] using (hmod.fun_mul hE).const_mul A
  · change 0 < (A •
      (lipModulus D r • (E • (lam • fderiv ℝ φ x)) +
        E • (((1 / (2 * r)) • Lsq) - ((4 * D)⁻¹ • Lsq)))) g
    simp only [_root_.smul_apply, _root_.add_apply,
        _root_.sub_apply, smul_eq_mul, hgg, hLsq]
    rw [hvalue]
    exact mul_pos hA (mul_pos (Real.exp_pos _) hbracket)
/-- A Neumann function minus the quadratic doubling penalty cannot attain
a one-variable maximum at a boundary point separated from the frozen point. -/
lemma no_boundary_lip_max {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 2 f (closure Ω))
    (hN : NeumannBC Ω φ f)
    {σ A lam κ H D : ℝ}
    (hD : 0 < D) (hA : 0 < A) (hlam : 0 ≤ lam) (hH : 0 ≤ H)
    (hlarge : 2 * H < lam * κ)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure Ω) (hxy : x ≠ y) (hrD : ‖x - y‖ ≤ D)
    (hκ : x ∉ Ω → κ ≤ ‖gradient φ x‖ ^ 2)
    (hquad : x ∉ Ω →
      -(H * ‖x - y‖ ^ 2) ≤ fderiv ℝ φ x (x - y))
    (hmax : ∀ z ∈ closure Ω,
      σ * f z - lipPen φ A lam D z y ≤
        σ * f x - lipPen φ A lam D x y) :
    x ∈ Ω := by
  by_contra hin
  obtain ⟨L, hL, hLpos⟩ :=
    lipPen_deriv_pos ((hΩ.smooth.differentiable (by simp)) x)
      hxy hD hrD hA hlam hH (hκ hin) hlarge (hquad hin)
  have hU : HasFDerivWithinAt f
      (fderivWithin ℝ f (closure Ω) x) (closure Ω) x :=
    ((hf x hx).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have hG : HasFDerivWithinAt
      (fun z => lipPen φ A lam D z y - σ * f z)
      (L - σ • fderivWithin ℝ f (closure Ω) x) (closure Ω) x :=
    hL.hasFDerivWithinAt.fun_sub (hU.const_mul σ)
  have hb := boundary_deriv_nonpos hΩ hx hin hG
    (fun z hz => by linarith [hmax z hz])
  have hfr : x ∈ frontier Ω := by
    rw [hΩ.isOpen.frontier_eq]
    exact ⟨hx, hin⟩
  rw [_root_.sub_apply, _root_.smul_apply, hN x hfr, smul_zero,
      sub_zero] at hb
  linarith
end Chemotaxis.HigherDim
end

open MeasureTheory Set Filter Topology
open Laplacian InnerProductSpace
open scoped ContDiff BigOperators
open Chemotaxis
open Chemotaxis.HigherDim

theorem solution {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {μ F : ℝ} (hμ : 0 < μ) (hF0 : 0 ≤ F)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiffOn ℝ 2 w (closure Ω))
    (hbc : NeumannBC Ω φ w)
    (hF : ∀ x ∈ Ω, |μ * w x - Δ w x| ≤ F)
    (hsup : ∀ x ∈ closure Ω, |w x| ≤ F / μ)
    {A lam κ G H D δ E₀ : ℝ}
    (hA : 0 < A) (hlam : 0 ≤ lam) (hH : 0 ≤ H)
    (hD : 0 < D) (hδ : 0 < δ) (hlarge : 2 * H < lam * κ)
    (hκb : ∀ x ∈ closure Ω, x ∉ Ω → κ ≤ ‖gradient φ x‖ ^ 2)
    (hGb : ∀ x ∈ closure Ω, ‖fderiv ℝ φ x‖ ≤ G)
    (hHb : ∀ x ∈ closure Ω, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ H)
    (hquad : ∀ x ∈ closure Ω, x ∉ Ω → ∀ y ∈ closure Ω,
      -(H * ‖x - y‖ ^ 2) ≤ fderiv ℝ φ x (x - y))
    (hgrad : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ H * ‖x - y‖)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D)
    (hweight : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      E₀ ≤ Real.exp (lam * (φ x + φ y)))
    (hfar : 2 * F / μ ≤ A * E₀ * (δ / 2))
    (hforce : 4 * F ≤ A * E₀ / D)
    (hsmall : ∀ r : ℝ, r < δ →
      -2 / D + (((4 + 2 * (n : ℝ)) * lam * H +
        4 * (n : ℝ) * lam ^ 2 * G ^ 2) * r) ≤ -1 / D) :
    ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      w x - w y ≤ lipPen φ A lam D x y := by
  classical
  intro x₀ hx₀ y₀ hy₀
  by_contra hbad
  let Ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p => w p.1 - w p.2 - lipPen φ A lam D p.1 p.2
  have hcont₁ : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => w p.1)
      (closure Ω ×ˢ closure Ω) :=
    hw.continuousOn.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hcont₂ : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => w p.2)
      (closure Ω ×ˢ closure Ω) :=
    hw.continuousOn.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hcont : ContinuousOn Ψ (closure Ω ×ˢ closure Ω) :=
    (hcont₁.sub hcont₂).sub (continuous_lipPen hΩ.smooth.continuous A lam D).continuousOn
  have hcl : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  obtain ⟨⟨x, y⟩, hpair, hmax⟩ :=
    (hcl.prod hcl).exists_isMaxOn ⟨(x₀, y₀), hx₀, hy₀⟩ hcont
  have hx : x ∈ closure Ω := hpair.1
  have hy : y ∈ closure Ω := hpair.2
  have hpositive : 0 < w x - w y - lipPen φ A lam D x y := by
    have h := hmax (show (x₀, y₀) ∈ closure Ω ×ˢ closure Ω from ⟨hx₀, hy₀⟩)
    change w x₀ - w y₀ - lipPen φ A lam D x₀ y₀ ≤
      w x - w y - lipPen φ A lam D x y at h
    linarith
  have hxy : x ≠ y := by
    intro h
    subst y
    simp [lipPen, lipModulus] at hpositive
  let r : ℝ := ‖x - y‖
  let E : ℝ := Real.exp (lam * (φ x + φ y))
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hrD : r ≤ D := hdiam x hx y hy
  obtain ⟨hωlow, hωupper, hslope0, hslope1⟩ :=
    lipModulus_bounds hD hr.le hrD
  have hω0 : 0 ≤ lipModulus D r := by nlinarith
  have hE : 0 < E := Real.exp_pos _
  have hElo : E₀ ≤ E := hweight x hx y hy
  have hpen_eq : lipPen φ A lam D x y = (A * E) * lipModulus D r := by
    dsimp [lipPen, E, r]
    ring
  have hpen0 : 0 ≤ lipPen φ A lam D x y := by
    rw [hpen_eq]
    exact mul_nonneg (mul_nonneg hA.le hE.le) hω0
  have hdiff : 0 < w x - w y := by linarith
  have hrδ : r < δ := by
    by_contra hnot
    have hδr : δ ≤ r := le_of_not_gt hnot
    have hδω : δ / 2 ≤ lipModulus D r := by linarith
    have hAE : A * E₀ ≤ A * E := mul_le_mul_of_nonneg_left hElo hA.le
    have hplow : A * E₀ * (δ / 2) ≤ lipPen φ A lam D x y := by
      rw [hpen_eq]
      exact mul_le_mul hAE hδω (by positivity) (mul_nonneg hA.le hE.le)
    have hdiffupper : w x - w y ≤ 2 * F / μ := by
      have hx' := (abs_le.1 (hsup x hx)).2
      have hy' := (abs_le.1 (hsup y hy)).1
      have htwo : 2 * F / μ = F / μ + F / μ := by ring
      rw [htwo]
      linarith
    have h := hfar.trans hplow
    linarith
  have hxΩ : x ∈ Ω := by
    apply no_boundary_lip_max (σ := 1) hΩ hw hbc hD hA hlam hH hlarge
      hx hxy hrD (hκb x hx) (fun hin => hquad x hx hin y hy)
    intro z hz
    have h := hmax (show (z, y) ∈ closure Ω ×ˢ closure Ω from ⟨hz, hy⟩)
    change w z - w y - lipPen φ A lam D z y ≤
      w x - w y - lipPen φ A lam D x y at h
    simp only [one_mul]
    linarith
  have hyΩ : y ∈ Ω := by
    apply no_boundary_lip_max (σ := -1) hΩ hw hbc hD hA hlam hH hlarge
      hy hxy.symm (hdiam y hy x hx) (hκb y hy) (fun hin => hquad y hy hin x hx)
    intro z hz
    have h := hmax (show (x, z) ∈ closure Ω ×ˢ closure Ω from ⟨hx, hz⟩)
    change w x - w z - lipPen φ A lam D x z ≤
      w x - w y - lipPen φ A lam D x y at h
    rw [lipPen_comm φ A lam D x z, lipPen_comm φ A lam D x y] at h
    simp only [neg_one_mul]
    linarith
  have hxnhds : closure Ω ∈ 𝓝 x :=
    mem_of_superset (hΩ.isOpen.mem_nhds hxΩ) subset_closure
  have hynhds : closure Ω ∈ 𝓝 y :=
    mem_of_superset (hΩ.isOpen.mem_nhds hyΩ) subset_closure
  have hlocal : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
      in 𝓝 (x, y), w p.1 - w p.2 - lipPen φ A lam D p.1 p.2 ≤
        w x - w y - lipPen φ A lam D x y := by
    filter_upwards [prod_mem_nhds hxnhds hynhds] with p hp
    exact hmax hp
  have htrace := lip_laplacian_sub_le_of_doubled_max
    (hw.contDiffAt hxnhds) (hw.contDiffAt hynhds)
    (contDiffAt_two_of_smooth hΩ.smooth x) (contDiffAt_two_of_smooth hΩ.smooth y)
    hD hrD hxy hA.le hlam (hGb x hx) (hGb y hy) (hHb x hx) (hHb y hy)
    (hgrad x hx y hy) hlocal
  have hnegative : Δ w x - Δ w y ≤ -(A * E / D) := by
    calc
      _ ≤ A * E * (-2 / D +
          (((4 + 2 * (n : ℝ)) * lam * H + 4 * (n : ℝ) * lam ^ 2 * G ^ 2) * r)) :=
        htrace
      _ ≤ A * E * (-1 / D) :=
        mul_le_mul_of_nonneg_left (hsmall r hrδ) (mul_nonneg hA.le hE.le)
      _ = -(A * E / D) := by ring
  have hforcing : 4 * F ≤ A * E / D :=
    hforce.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hElo hA.le) hD.le)
  have hfx := (abs_le.1 (hF x hxΩ)).2
  have hfy := (abs_le.1 (hF y hyΩ)).1
  have hμdiff := mul_pos hμ hdiff
  nlinarith only [hnegative, hforcing, hfx, hfy, hμdiff, hF0]
