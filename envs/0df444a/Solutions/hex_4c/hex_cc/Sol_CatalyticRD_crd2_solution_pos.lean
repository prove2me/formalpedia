-- Prove2me | solution 1 for CatalyticRD.crd2_solution_pos
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-01T14:06:33.519015+00:00
-- url     : https://prove2.me/submissions/e821e96b-1355-4372-94a3-2d1aa53bb556

import Mathlib
import Definitions.hex_da.hex_97.Def_CatalyticRD_Setup

open MeasureTheory Set Filter Topology

namespace CRDPosProof

open Laplacian InnerProductSpace
open scoped ContDiff

/-- One-dimensional second-derivative test at a local minimum (ported from the
interval-domain maximum principle of the Shen formalization). -/
lemma deriv_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x₀ : ℝ} (hmin : IsLocalMin f x₀)
    (hc : ContinuousAt f x₀) : 0 ≤ deriv (deriv f) x₀ := by
  by_contra hneg'
  have hneg : deriv (deriv f) x₀ < 0 := lt_of_not_ge hneg'
  have hd0 : deriv f x₀ = 0 := hmin.deriv_eq_zero
  have hmax : IsLocalMax f x₀ := isLocalMax_of_deriv_deriv_neg hneg hd0 hc
  have hconst : f =ᶠ[𝓝 x₀] (fun _ => f x₀) :=
    eventuallyEq_of_isMinFilter_of_isMaxFilter hmin hmax
  have hderiv_const : deriv f =ᶠ[𝓝 x₀] deriv (fun _ : ℝ => f x₀) := hconst.deriv
  have hderiv_zero : deriv f =ᶠ[𝓝 x₀] (fun _ : ℝ => (0 : ℝ)) := by
    refine hderiv_const.trans ?_
    filter_upwards with x using deriv_const x _
  have : deriv (deriv f) x₀ = deriv (fun _ : ℝ => (0 : ℝ)) x₀ := hderiv_zero.deriv_eq
  rw [this, deriv_const] at hneg
  exact lt_irrefl 0 hneg

/-- n-dimensional second-derivative test: the Laplacian is nonnegative at a local minimum. -/
lemma laplacian_nonneg_of_isLocalMin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x) :
    0 ≤ Δ f x := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_nonneg fun i _ => ?_
  set v := (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))) i
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  set h : ℝ → ℝ := fun s => f (x + s • v) with hh
  have hpath : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hcont : Continuous (fun s : ℝ => x + s • v) := by fun_prop
  have hminh : IsLocalMin h 0 := by
    have h0 : IsLocalMin f ((fun s : ℝ => x + s • v) 0) := by
      simp only [zero_smul, add_zero]; exact hmin
    exact IsLocalMin.comp_continuous (g := fun s : ℝ => x + s • v) h0 hcont.continuousAt
  have hch : ContinuousAt h 0 := by
    have h0 : ContinuousAt f ((fun s : ℝ => x + s • v) 0) := by
      simp only [zero_smul, add_zero]; exact hf.continuousAt
    exact ContinuousAt.comp (g := f) (f := fun s : ℝ => x + s • v) h0 hcont.continuousAt
  have key := deriv_deriv_nonneg_of_isLocalMin hminh hch
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hev' : deriv h =ᶠ[𝓝 (0 : ℝ)] fun s => fderiv ℝ f (x + s • v) v := by
    have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
      simpa using hcont.tendsto 0
    filter_upwards [ht.eventually hev] with s hs
    exact (hs.hasFDerivAt.comp_hasDerivAt s (hpath s)).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v) v)
      (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    have hfd' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x)
        ((fun s : ℝ => x + s • v) 0) := by simpa using hfd.hasFDerivAt
    have hc := hfd'.comp_hasDerivAt (0 : ℝ) (hpath 0)
    simpa using hc.clm_apply (hasDerivAt_const (0 : ℝ) v)
  rw [hev'.deriv_eq, h2.deriv] at key
  exact key

/-- A function with a left-sided minimum at `t₀ > 0` has nonpositive derivative there. -/
lemma deriv_nonpos_of_left_min {f : ℝ → ℝ} {t₀ f' : ℝ} (ht₀ : 0 < t₀)
    (hf : HasDerivAt f f' t₀) (hmin : ∀ t ∈ Icc 0 t₀, f t₀ ≤ f t) : f' ≤ 0 := by
  have hseg : segment ℝ t₀ 0 ⊆ Icc 0 t₀ :=
    (convex_Icc 0 t₀).segment_subset (right_mem_Icc.2 ht₀.le) (left_mem_Icc.2 ht₀.le)
  have htan := sub_mem_posTangentConeAt_of_segment_subset hseg
  have hm : IsLocalMinOn f (Icc 0 t₀) t₀ := (isMinOn_iff.2 hmin).localize
  have := hm.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt htan
  simp at this
  nlinarith


/-- The comparison function `V = e^{K s} u(s,y) + ε φ(y)`. -/
noncomputable def Vf {n : ℕ} (K ε : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (K * s) * u s y + ε * φ y

section Geometry

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}

lemma phi_nonpos (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closure Ω) : φ y ≤ 0 := by
  have hcl : IsClosed {x | φ x ≤ 0} := isClosed_le hΩ.smooth.continuous continuous_const
  have hsub : Ω ⊆ {x | φ x ≤ 0} := by
    intro x hx
    rw [hΩ.eq_sublevel] at hx
    exact le_of_lt (show φ x < 0 from hx)
  exact closure_minimal hsub hcl hy

lemma phi_eq_zero (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ closure Ω) (hx₀' : x₀ ∉ Ω) : φ x₀ = 0 := by
  have h1 := phi_nonpos hΩ hx₀
  have h2 : ¬ φ x₀ < 0 := by
    intro h
    apply hx₀'
    rw [hΩ.eq_sublevel]
    exact h
  linarith [not_lt.1 h2]

lemma fderiv_gradient_self (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ φ x₀ (gradient φ x₀) = ‖gradient φ x₀‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => rw [gradient]
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

lemma inward_cone (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ closure Ω) (hx₀' : x₀ ∉ Ω) :
    -(gradient φ x₀) ∈ posTangentConeAt (closure Ω) x₀ := by
  set v := gradient φ x₀ with hvdef
  have hφ0 := phi_eq_zero hΩ hx₀ hx₀'
  have hv : v ≠ 0 := hΩ.gradient_ne_zero x₀ hφ0
  have hdiff : DifferentiableAt ℝ φ x₀ := hΩ.smooth.differentiable (by simp) x₀
  have hψ : HasDerivAt (fun t : ℝ => φ (x₀ + t • (-v))) (fderiv ℝ φ x₀ (-v)) 0 := by
    have hpath : HasDerivAt (fun t : ℝ => x₀ + t • (-v)) (-v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-v)).const_add x₀
    have hd' : HasFDerivAt φ (fderiv ℝ φ x₀) ((fun t : ℝ => x₀ + t • (-v)) 0) := by
      simp only [zero_smul, add_zero]
      exact hdiff.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℝ) hpath
  have hval : fderiv ℝ φ x₀ (-v) = -‖v‖ ^ 2 := by
    rw [map_neg, hvdef, fderiv_gradient_self]
  have hneg : fderiv ℝ φ x₀ (-v) < 0 := by
    rw [hval]
    have := norm_pos_iff.2 hv
    nlinarith
  have hslope := hψ.tendsto_slope_zero_right
  have hev := hslope (Iio_mem_nhds hneg)
  apply mem_posTangentConeAt_of_frequently_mem
  apply Eventually.frequently
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
  simp only [Set.mem_preimage, Set.mem_Iio, zero_add, zero_smul, add_zero, hφ0, sub_zero,
    smul_eq_mul] at ht
  have htpos' : (0 : ℝ) < t := htpos
  apply subset_closure
  rw [hΩ.eq_sublevel]
  show φ (x₀ + t • -v) < 0
  by_contra h
  push_neg at h
  have := mul_nonneg (inv_nonneg.2 htpos'.le) h
  linarith

lemma boundary_deriv_nonpos (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure Ω) (hx₀' : x₀ ∉ Ω)
    (hg : HasFDerivWithinAt g L (closure Ω) x₀) (hmin : ∀ y ∈ closure Ω, g x₀ ≤ g y) :
    L (gradient φ x₀) ≤ 0 := by
  have hm : IsLocalMinOn g (closure Ω) x₀ := (isMinOn_iff.2 hmin).localize
  have := hm.hasFDerivWithinAt_nonneg hg (inward_cone hΩ hx₀ hx₀')
  rw [map_neg] at this
  linarith

end Geometry

lemma contDiffAt_two_of_smooth {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ContDiff ℝ ∞ φ) (x : EuclideanSpace ℝ (Fin n)) : ContDiffAt ℝ 2 φ x :=
  (contDiff_infty.1 h 2).contDiffAt

/-- The single-component contradiction at a first touching point. -/
lemma component_contra {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : CatalyticRD.IsC12 Ω u) (hbc : ∀ t > 0, CatalyticRD.NeumannBC Ω φ (u t))
    {d K ε m2 C t₀ R : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ht₀ : 0 < t₀) (hx₀ : x₀ ∈ closure Ω) (hε : 0 < ε) (hd : 0 < d)
    (hmin : ∀ s ∈ Icc 0 t₀, ∀ y ∈ closure Ω, m2 ≤ Real.exp (K * s) * u s y + ε * φ y)
    (heq : Real.exp (K * t₀) * u t₀ x₀ + ε * φ x₀ = m2)
    (hpde : x₀ ∈ Ω → deriv (fun s => u s x₀) t₀ = d * Δ (u t₀) x₀ + R)
    (hR : x₀ ∈ Ω → m2 ≤ Real.exp (K * t₀) * (R + K * u t₀ x₀))
    (hC : Δ φ x₀ ≤ C) (hsmall : d * ε * C < m2) : False := by
  set e := Real.exp (K * t₀) with he
  have he0 : 0 < e := Real.exp_pos _
  have hcd : ContDiffOn ℝ 2 (u t₀) (closure Ω) := hu.contDiffOn_space t₀ ht₀
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => e * u t₀ y + ε * φ y with hg
  have hgmin : ∀ y ∈ closure Ω, g x₀ ≤ g y := by
    intro y hy
    have := hmin t₀ ⟨ht₀.le, le_rfl⟩ y hy
    simp only [g]
    linarith
  by_cases hin : x₀ ∈ Ω
  · have hnhds : closure Ω ∈ 𝓝 x₀ := mem_of_superset (hΩ.isOpen.mem_nhds hin) subset_closure
    have hcu : ContDiffAt ℝ 2 (u t₀) x₀ := hcd.contDiffAt hnhds
    have hcφ : ContDiffAt ℝ 2 φ x₀ := contDiffAt_two_of_smooth hΩ.smooth x₀
    have hloc : IsLocalMin g x₀ := by
      filter_upwards [hnhds] with y hy using hgmin y hy
    have hgeq : g = (e • u t₀) + (ε • φ) := by
      funext y
      simp [g, smul_eq_mul]
    have hgcd : ContDiffAt ℝ 2 g x₀ := by
      rw [hgeq]
      exact (hcu.const_smul e).add (hcφ.const_smul ε)
    have hlap := laplacian_nonneg_of_isLocalMin hgcd hloc
    have hlap' : Δ g x₀ = e * Δ (u t₀) x₀ + ε * Δ φ x₀ := by
      rw [hgeq, ContDiffAt.laplacian_add (f₁ := e • u t₀) (f₂ := ε • φ) (hcu.const_smul e)
        (hcφ.const_smul ε), laplacian_smul e hcu,
        laplacian_smul ε hcφ]
      simp [smul_eq_mul]
    have hdt : HasDerivAt (fun s => Real.exp (K * s) * u s x₀ + ε * φ x₀)
        (Real.exp (K * t₀) * K * u t₀ x₀ + Real.exp (K * t₀) * deriv (fun s => u s x₀) t₀)
        t₀ := by
      have h1 : HasDerivAt (fun s => Real.exp (K * s)) (Real.exp (K * t₀) * K) t₀ := by
        have := ((hasDerivAt_id t₀).const_mul K).exp
        simpa using this
      have h2 : HasDerivAt (fun s => u s x₀) (deriv (fun s => u s x₀) t₀) t₀ :=
        (hu.differentiableAt_time x₀ hx₀ t₀ ht₀).hasDerivAt
      exact (h1.mul h2).add_const (ε * φ x₀)
    have htime := deriv_nonpos_of_left_min ht₀ hdt (by
      intro s hs
      have := hmin s hs x₀ hx₀
      linarith [heq])
    rw [hpde hin] at htime
    have hR' := hR hin
    have h3 : 0 ≤ e * Δ (u t₀) x₀ + ε * Δ φ x₀ := hlap' ▸ hlap
    have h4 : d * (-(ε * Δ φ x₀)) ≤ d * (e * Δ (u t₀) x₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    have h5 : d * ε * Δ φ x₀ ≤ d * ε * C :=
      mul_le_mul_of_nonneg_left hC (by positivity)
    try rw [← he] at htime
    nlinarith
  · have hU : HasFDerivWithinAt (u t₀) (fderivWithin ℝ (u t₀) (closure Ω) x₀) (closure Ω) x₀ :=
      ((hcd x₀ hx₀).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    have hΦ : HasFDerivWithinAt φ (fderiv ℝ φ x₀) (closure Ω) x₀ :=
      (hΩ.smooth.differentiable (by simp) x₀).hasFDerivAt.hasFDerivWithinAt
    have hG : HasFDerivWithinAt g
        (e • fderivWithin ℝ (u t₀) (closure Ω) x₀ + ε • fderiv ℝ φ x₀) (closure Ω) x₀ :=
      (hU.const_mul e).add (hΦ.const_mul ε)
    have hb := boundary_deriv_nonpos hΩ hx₀ hin hG hgmin
    have hfr : x₀ ∈ frontier Ω := by
      rw [hΩ.isOpen.frontier_eq]
      exact ⟨hx₀, hin⟩
    have hN := hbc t₀ ht₀ x₀ hfr
    have hv : gradient φ x₀ ≠ 0 := hΩ.gradient_ne_zero x₀ (phi_eq_zero hΩ hx₀ hin)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hN,
      fderiv_gradient_self] at hb
    have := mul_pos hε (pow_pos (norm_pos_iff.2 hv) 2)
    linarith

lemma limit_le {f : ℝ → ℝ} {t₀ m2 : ℝ} (ht₀ : 0 < t₀) (hf : ContinuousAt f t₀)
    (h : ∀ s, 0 ≤ s → s < t₀ → m2 ≤ f s) : m2 ≤ f t₀ := by
  refine ge_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t₀))) ?_
  filter_upwards [Ioo_mem_nhdsLT ht₀] with s hs
  exact h s hs.1.le hs.2

lemma Vf_continuousOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : CatalyticRD.IsC12 Ω w) (hφ : Continuous φ) (K ε : ℝ) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => Vf K ε φ w p.1 p.2)
      (Ici 0 ×ˢ closure Ω) := by
  unfold Vf
  have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => Real.exp (K * p.1))
      (Ici 0 ×ˢ closure Ω) := by fun_prop
  have h3 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => ε * φ p.2)
      (Ici 0 ×ˢ closure Ω) := by fun_prop
  exact (h1.mul hw.continuousOn).add h3

lemma Vf_continuousAt {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : CatalyticRD.IsC12 Ω w) (hφ : Continuous φ) (K ε : ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closure Ω) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => Vf K ε φ w s y) t := by
  have h := (Vf_continuousOn hw hφ K ε).comp (continuousOn_id.prodMk continuousOn_const)
    (fun s (hs : s ∈ Ici (0 : ℝ)) => (⟨hs, hy⟩ : (s, y) ∈ Ici 0 ×ˢ closure Ω))
  exact h.continuousAt (Ici_mem_nhds ht)

lemma pos_of_Vf {K ε m2 s w p : ℝ} (hε : 0 < ε) (hp : p ≤ 0) (hm2 : 0 < m2)
    (h : m2 ≤ Real.exp (K * s) * w + ε * p) : m2 ≤ Real.exp (K * s) * w ∧ 0 < w := by
  have he := Real.exp_pos (K * s)
  have h1 : ε * p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le hp
  refine ⟨by linarith, ?_⟩
  by_contra hw
  push_neg at hw
  have := mul_nonpos_of_nonneg_of_nonpos he.le hw
  linarith

end CRDPosProof

open CRDPosProof Laplacian InnerProductSpace in
theorem solution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) (hvol : volume Ω = 1)
    (d₁ d₂ d₃ : ℝ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (a₀ b₀ c₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ha₀ : CatalyticRD.IsAdmissibleDatum Ω φ a₀) (hb₀ : CatalyticRD.IsAdmissibleDatum Ω φ b₀)
    (hc₀ : CatalyticRD.IsAdmissibleDatum Ω φ c₀)
    (a b c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hsol : CatalyticRD.IsClassicalSolution Ω φ d₁ d₂ d₃ a₀ b₀ c₀ a b c) :
    ∀ t ≥ 0, ∀ x ∈ closure Ω, 0 < a t x ∧ 0 < b t x ∧ 0 < c t x := by
  intro T hT x hx
  have hφc : Continuous φ := hΩ.smooth.continuous
  have hcl : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  set S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc 0 T ×ˢ closure Ω with hSdef
  have hS : IsCompact S := isCompact_Icc.prod hcl
  have hSsub : S ⊆ Ici 0 ×ˢ closure Ω := prod_mono Icc_subset_Ici_self subset_rfl
  obtain ⟨Ka, hKa⟩ := hS.exists_bound_of_continuousOn (hsol.reg_a.continuousOn.mono hSsub)
  obtain ⟨Kb, hKb⟩ := hS.exists_bound_of_continuousOn (hsol.reg_b.continuousOn.mono hSsub)
  obtain ⟨Kc, hKc⟩ := hS.exists_bound_of_continuousOn (hsol.reg_c.continuousOn.mono hSsub)
  set K := |Ka| + |Kb| + |Kc| + 1 with hK
  have hbnd : ∀ s ∈ Icc 0 T, ∀ y ∈ closure Ω,
      |a s y| ≤ |Ka| ∧ |b s y| ≤ |Kb| ∧ |c s y| ≤ |Kc| := by
    intro s hs y hy
    have h1 := hKa (s, y) ⟨hs, hy⟩
    have h2 := hKb (s, y) ⟨hs, hy⟩
    have h3 := hKc (s, y) ⟨hs, hy⟩
    simp only [Real.norm_eq_abs] at h1 h2 h3
    exact ⟨h1.trans (le_abs_self _), h2.trans (le_abs_self _), h3.trans (le_abs_self _)⟩
  obtain ⟨xa, hxa, hxamin⟩ := hcl.exists_isMinOn ⟨x, hx⟩ ha₀.contDiffOn.continuousOn
  obtain ⟨xb, hxb, hxbmin⟩ := hcl.exists_isMinOn ⟨x, hx⟩ hb₀.contDiffOn.continuousOn
  obtain ⟨xc, hxc, hxcmin⟩ := hcl.exists_isMinOn ⟨x, hx⟩ hc₀.contDiffOn.continuousOn
  set m := min (a₀ xa) (min (b₀ xb) (c₀ xc)) with hmdef
  have hm : 0 < m := lt_min (ha₀.pos xa hxa) (lt_min (hb₀.pos xb hxb) (hc₀.pos xc hxc))
  have hma : ∀ y ∈ closure Ω, m ≤ a₀ y := fun y hy =>
    (min_le_left _ _).trans (hxamin hy)
  have hmb : ∀ y ∈ closure Ω, m ≤ b₀ y := fun y hy =>
    ((min_le_right _ _).trans (min_le_left _ _)).trans (hxbmin hy)
  have hmc : ∀ y ∈ closure Ω, m ≤ c₀ y := fun y hy =>
    ((min_le_right _ _).trans (min_le_right _ _)).trans (hxcmin hy)
  obtain ⟨Φ, hΦ⟩ := hcl.exists_bound_of_continuousOn hφc.continuousOn
  have hlapcont : Continuous (Δ φ) := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have h2 : Continuous (iteratedFDeriv ℝ 2 φ) :=
      (contDiff_infty.1 hΩ.smooth 2).continuous_iteratedFDeriv'
    fun_prop
  obtain ⟨C, hC⟩ := hcl.exists_bound_of_continuousOn hlapcont.continuousOn
  set D := d₁ + d₂ + d₃ with hD
  have hDpos : 0 < D := by positivity
  set ε := m / (4 * (|Φ| + D * |C| + 1)) with hεdef
  have hden : 0 < 4 * (|Φ| + D * |C| + 1) := by positivity
  have hε : 0 < ε := div_pos hm hden
  have hεeq : ε * (|Φ| + D * |C| + 1) = m / 4 := by
    rw [hεdef]; field_simp
  have hεΦ : ε * |Φ| ≤ m / 4 := by
    have : 0 ≤ ε * (D * |C| + 1) := by positivity
    have e1 : ε * (|Φ| + D * |C| + 1) = ε * |Φ| + ε * (D * |C| + 1) := by ring
    linarith
  have hεC : D * ε * |C| ≤ m / 4 := by
    have : 0 ≤ ε * (|Φ| + 1) := by positivity
    have e1 : ε * (|Φ| + D * |C| + 1) = D * ε * |C| + ε * (|Φ| + 1) := by ring
    linarith
  set m2 := m / 2 with hm2def
  have hm2 : 0 < m2 := by positivity
  set q : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p =>
    min (Vf K ε φ a p.1 p.2) (min (Vf K ε φ b p.1 p.2) (Vf K ε φ c p.1 p.2)) with hqdef
  have hqcont : ContinuousOn q S :=
    ((Vf_continuousOn hsol.reg_a hφc K ε).inf'
      ((Vf_continuousOn hsol.reg_b hφc K ε).inf' (Vf_continuousOn hsol.reg_c hφc K ε))).mono
      hSsub
  -- initial values
  have hinit : ∀ y ∈ closure Ω, m2 < q (0, y) := by
    intro y hy
    have hφy : -|Φ| ≤ φ y := by
      have := hΦ y hy
      rw [Real.norm_eq_abs] at this
      linarith [neg_abs_le (φ y), le_abs_self Φ]
    have hεφ : -(m / 4) ≤ ε * φ y := by
      have := mul_le_mul_of_nonneg_left hφy hε.le
      linarith
    simp only [q, Vf, mul_zero, Real.exp_zero, one_mul, lt_min_iff]
    rw [hsol.init_a y hy, hsol.init_b y hy, hsol.init_c y hy]
    refine ⟨?_, ?_, ?_⟩
    · linarith [hma y hy]
    · linarith [hmb y hy]
    · linarith [hmc y hy]
  have key : ∀ p ∈ S, m2 < q p := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨p, hpS, hpq⟩ := hcon
    have hPc : IsCompact (S ∩ q ⁻¹' Iic m2) :=
      hS.of_isClosed_subset (hqcont.preimage_isClosed_of_isClosed hS.isClosed isClosed_Iic)
        inter_subset_left
    obtain ⟨p₀, hp₀, hp₀min⟩ :=
      hPc.exists_isMinOn ⟨p, hpS, hpq⟩ continuousOn_fst
    obtain ⟨⟨ht₀S, hx₀⟩, hq₀⟩ := hp₀
    set t₀ := p₀.1 with ht₀def
    set x₀ := p₀.2 with hx₀def
    have hq₀' : q (t₀, x₀) ≤ m2 := hq₀
    have hbefore : ∀ s ∈ Icc 0 T, s < t₀ → ∀ y ∈ closure Ω, m2 < q (s, y) := by
      intro s hs hst y hy
      by_contra h
      push_neg at h
      have := hp₀min (⟨⟨hs, hy⟩, h⟩ : (s, y) ∈ S ∩ q ⁻¹' Iic m2)
      simp only [mem_setOf_eq] at this
      linarith
    have ht₀pos : 0 < t₀ := by
      rcases (ht₀S.1).lt_or_eq with h | h
      · exact h
      · exfalso
        have := hinit x₀ hx₀
        rw [h] at this
        linarith
    have ht₀T : t₀ ≤ T := ht₀S.2
    have hle : ∀ s ∈ Icc 0 t₀, ∀ y ∈ closure Ω,
        m2 ≤ Vf K ε φ a s y ∧ m2 ≤ Vf K ε φ b s y ∧ m2 ≤ Vf K ε φ c s y := by
      intro s hs y hy
      have hlt : ∀ s', 0 ≤ s' → s' < t₀ →
          m2 < Vf K ε φ a s' y ∧ m2 < Vf K ε φ b s' y ∧ m2 < Vf K ε φ c s' y := by
        intro s' hs' hst
        have := hbefore s' ⟨hs', hst.le.trans ht₀T⟩ hst y hy
        simp only [q, lt_min_iff] at this
        exact this
      rcases hs.2.lt_or_eq with h | h
      · have := hlt s hs.1 h
        exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩
      · rw [h]
        refine ⟨?_, ?_, ?_⟩
        · exact limit_le (f := fun s => Vf K ε φ a s y) ht₀pos
            (Vf_continuousAt hsol.reg_a hφc K ε hy ht₀pos)
            (fun s' h1 h2 => (hlt s' h1 h2).1.le)
        · exact limit_le (f := fun s => Vf K ε φ b s y) ht₀pos
            (Vf_continuousAt hsol.reg_b hφc K ε hy ht₀pos)
            (fun s' h1 h2 => (hlt s' h1 h2).2.1.le)
        · exact limit_le (f := fun s => Vf K ε φ c s y) ht₀pos
            (Vf_continuousAt hsol.reg_c hφc K ε hy ht₀pos)
            (fun s' h1 h2 => (hlt s' h1 h2).2.2.le)
    -- values at the touching point
    have hφx₀ := phi_nonpos hΩ hx₀
    obtain ⟨hVa, hVb, hVc⟩ := hle t₀ ⟨ht₀pos.le, le_rfl⟩ x₀ hx₀
    obtain ⟨hea, hapos⟩ := pos_of_Vf hε hφx₀ hm2 hVa
    obtain ⟨heb, hbpos⟩ := pos_of_Vf hε hφx₀ hm2 hVb
    obtain ⟨hec, hcpos⟩ := pos_of_Vf hε hφx₀ hm2 hVc
    obtain ⟨hba, hbb, hbc⟩ := hbnd t₀ ⟨ht₀pos.le, ht₀T⟩ x₀ hx₀
    have hexp := Real.exp_pos (K * t₀)
    have hCx : Δ φ x₀ ≤ |C| := by
      have := hC x₀ hx₀
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_abs_self _))
    have hsm : ∀ d, 0 < d → d ≤ D → d * ε * |C| < m2 := by
      intro d hd hdD
      have h0 : 0 ≤ ε * |C| := by positivity
      have h1 := mul_le_mul_of_nonneg_right hdD h0
      have e1 : d * ε * |C| = d * (ε * |C|) := by ring
      have e2 : D * ε * |C| = D * (ε * |C|) := by ring
      linarith
    have hmins : ∀ s ∈ Icc 0 t₀, ∀ y ∈ closure Ω,
        m2 ≤ Real.exp (K * s) * a s y + ε * φ y ∧ m2 ≤ Real.exp (K * s) * b s y + ε * φ y ∧
          m2 ≤ Real.exp (K * s) * c s y + ε * φ y := hle
    have hab := abs_le.1 hba
    have hbb' := abs_le.1 hbb
    have hcb := abs_le.1 hbc
    simp only [q, min_le_iff] at hq₀'
    rcases hq₀' with h | h | h
    · refine component_contra hΩ hsol.reg_a hsol.bc_a (d := d₁) (K := K) (ε := ε) (m2 := m2)
        (C := |C|) (R := b t₀ x₀ * (c t₀ x₀ - a t₀ x₀)) ht₀pos hx₀ hε hd₁
        (fun s hs y hy => (hmins s hs y hy).1) (le_antisymm h hVa) ?_ ?_ hCx
        (hsm d₁ hd₁ (by linarith))
      · intro hin
        have := hsol.eq_a t₀ ht₀pos x₀ hin
        linarith
      · intro _
        have hKb' : 1 ≤ K - b t₀ x₀ := by
          rw [hK]; linarith [abs_nonneg Ka, abs_nonneg Kc]
        have h1 : 0 ≤ Real.exp (K * t₀) * b t₀ x₀ * c t₀ x₀ := by positivity
        have h2 : Real.exp (K * t₀) * a t₀ x₀ * 1 ≤
            Real.exp (K * t₀) * a t₀ x₀ * (K - b t₀ x₀) :=
          mul_le_mul_of_nonneg_left hKb' (by positivity)
        have hid : Real.exp (K * t₀) * (b t₀ x₀ * (c t₀ x₀ - a t₀ x₀) + K * a t₀ x₀) =
            Real.exp (K * t₀) * b t₀ x₀ * c t₀ x₀ +
              Real.exp (K * t₀) * a t₀ x₀ * (K - b t₀ x₀) := by ring
        rw [hid]
        linarith
    · refine component_contra hΩ hsol.reg_b hsol.bc_b (d := d₂) (K := K) (ε := ε) (m2 := m2)
        (C := |C|) (R := b t₀ x₀ * (c t₀ x₀ - a t₀ x₀)) ht₀pos hx₀ hε hd₂
        (fun s hs y hy => (hmins s hs y hy).2.1) (le_antisymm h hVb) ?_ ?_ hCx
        (hsm d₂ hd₂ (by linarith))
      · intro hin
        have := hsol.eq_b t₀ ht₀pos x₀ hin
        linarith
      · intro _
        have hK' : 1 ≤ c t₀ x₀ - a t₀ x₀ + K := by
          rw [hK]; linarith [abs_nonneg Kb, abs_nonneg Kc]
        have h2 : Real.exp (K * t₀) * b t₀ x₀ * 1 ≤
            Real.exp (K * t₀) * b t₀ x₀ * (c t₀ x₀ - a t₀ x₀ + K) :=
          mul_le_mul_of_nonneg_left hK' (by positivity)
        have hid : Real.exp (K * t₀) * (b t₀ x₀ * (c t₀ x₀ - a t₀ x₀) + K * b t₀ x₀) =
            Real.exp (K * t₀) * b t₀ x₀ * (c t₀ x₀ - a t₀ x₀ + K) := by ring
        rw [hid]
        linarith
    · refine component_contra hΩ hsol.reg_c hsol.bc_c (d := d₃) (K := K) (ε := ε) (m2 := m2)
        (C := |C|) (R := -(b t₀ x₀ * (c t₀ x₀ - a t₀ x₀))) ht₀pos hx₀ hε hd₃
        (fun s hs y hy => (hmins s hs y hy).2.2) (le_antisymm h hVc) ?_ ?_ hCx
        (hsm d₃ hd₃ (by linarith))
      · intro hin
        have := hsol.eq_c t₀ ht₀pos x₀ hin
        linarith
      · intro _
        have hKb' : 1 ≤ K - b t₀ x₀ := by
          rw [hK]; linarith [abs_nonneg Ka, abs_nonneg Kc]
        have h1 : 0 ≤ Real.exp (K * t₀) * a t₀ x₀ * b t₀ x₀ := by positivity
        have h2 : Real.exp (K * t₀) * c t₀ x₀ * 1 ≤
            Real.exp (K * t₀) * c t₀ x₀ * (K - b t₀ x₀) :=
          mul_le_mul_of_nonneg_left hKb' (by positivity)
        have hid : Real.exp (K * t₀) * (-(b t₀ x₀ * (c t₀ x₀ - a t₀ x₀)) + K * c t₀ x₀) =
            Real.exp (K * t₀) * a t₀ x₀ * b t₀ x₀ +
              Real.exp (K * t₀) * c t₀ x₀ * (K - b t₀ x₀) := by ring
        rw [hid]
        linarith
  have hfin := key (T, x) ⟨⟨hT, le_rfl⟩, hx⟩
  simp only [q, lt_min_iff, Vf] at hfin
  have hφx := phi_nonpos hΩ hx
  obtain ⟨h1, h2, h3⟩ := hfin
  exact ⟨(pos_of_Vf hε hφx hm2 h1.le).2, (pos_of_Vf hε hφx hm2 h2.le).2,
    (pos_of_Vf hε hφx hm2 h3.le).2⟩
