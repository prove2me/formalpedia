-- Prove2me | solution 1 for EinsteinFieldEquations.stress_energy_divergence_free_chart
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-05T17:18:44.200899+00:00
-- url     : https://prove2.me/submissions/283836fd-4348-446c-bff1-46193e183fd0

import Definitions.hex_7a.hex_1a.Def_efe_chart_curvature


open scoped Matrix

namespace EinsteinFieldEquations

/-- The coordinate derivative is the derivative of the single-variable slice
`s ↦ f (Function.update x μ s)` at `x μ`. -/
lemma coordDeriv_eq_deriv_update {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordDeriv μ f x = deriv (fun s : ℝ => f (Function.update x μ s)) (x μ) := by
  have hupd : ∀ s : ℝ,
      Function.update x μ s = x + (s - x μ) • (Pi.single μ (1 : ℝ) : Fin n → ℝ) := by
    intro s
    ext k
    by_cases hk : k = μ <;> simp [Function.update, hk]
  rw [coordDeriv, lineDeriv]
  simp only [hupd]
  simpa using (deriv_comp_sub_const
    (fun t : ℝ => f (x + t • (Pi.single μ (1 : ℝ) : Fin n → ℝ))) (x μ) (x μ)).symm

/-- If the coordinate slice `s ↦ f (Function.update x μ s)` has derivative `d` at `x μ`, then
`coordDeriv μ f x = d`. -/
lemma coordDeriv_of_hasDerivAt {n : ℕ} (μ : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {d : ℝ}
    (h : HasDerivAt (fun s => f (Function.update x μ s)) d (x μ)) :
    coordDeriv μ f x = d := by
  rw [coordDeriv_eq_deriv_update, h.deriv]

/-- If the coordinate slice `s ↦ f (Function.update x μ s)` is constant, then `coordDeriv μ f x`
vanishes. -/
lemma coordDeriv_const_slice {n : ℕ} (μ : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (c : ℝ)
    (h : ∀ s, f (Function.update x μ s) = c) :
    coordDeriv μ f x = 0 := by
  rw [coordDeriv_eq_deriv_update, funext h]
  simp

/-- The coordinate partial derivative of a constant field vanishes. -/
lemma coordDeriv_const {n : ℕ} (μ : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    coordDeriv μ (fun _ => c) x = 0 := by
  rw [coordDeriv_eq_deriv_update]
  simp

/-- `coordDeriv` depends only on the pointwise values of the field. -/
lemma coordDeriv_congr {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (h : ∀ y, f y = g y) : coordDeriv μ f x = coordDeriv μ g x := by
  rw [coordDeriv_eq_deriv_update, coordDeriv_eq_deriv_update]
  exact congrArg (fun F => deriv F (x μ)) (funext fun s => h _)

/-- `coordDeriv` along `μ` equals the ordinary derivative of the slice, once the
slice is rewritten to a single-variable function `g`. -/
lemma coordDeriv_eq_of_slice_eq {n : ℕ} {μ : Fin n} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {g : ℝ → ℝ} (h : (fun s => f (Function.update x μ s)) = g) :
    coordDeriv μ f x = deriv g (x μ) := by
  rw [coordDeriv_eq_deriv_update, h]

/-- Agreement of partial derivatives for locally equal functions on a neighborhood of `x`. -/
lemma coordDeriv_congr_nhds {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hfg : f =ᶠ[nhds x] g) : coordDeriv μ f x = coordDeriv μ g x :=
  hfg.lineDeriv_eq

/-- Partial derivative along axis `μ` equals directional Fréchet derivative along
`Pi.single μ 1`. -/
lemma coordDeriv_eq_fderiv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {μ : Fin n}
    (hf : DifferentiableAt ℝ f x) :
    coordDeriv μ f x = fderiv ℝ f x (Pi.single μ 1) :=
  hf.lineDeriv_eq_fderiv

/-- Schwarz symmetry of mixed second coordinate partial derivatives for `ContDiffAt ℝ 2`
fields. -/
lemma coordDeriv_comm {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ ν : Fin n)
    (hf : ContDiffAt ℝ 2 f x) :
    coordDeriv μ (coordDeriv ν f) x = coordDeriv ν (coordDeriv μ f) x := by
  have hf_nhds : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hcongr1 : coordDeriv ν f =ᶠ[nhds x] fun y => fderiv ℝ f y (Pi.single ν 1) :=
    hf_nhds.mono fun y hy => (hy.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have hcongr2 : coordDeriv μ f =ᶠ[nhds x] fun y => fderiv ℝ f y (Pi.single μ 1) :=
    hf_nhds.mono fun y hy => (hy.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have hdf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdiff1 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single ν 1)) x :=
    hdf'.clm_apply (differentiableAt_const _)
  have hdiff2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single μ 1)) x :=
    hdf'.clm_apply (differentiableAt_const _)
  change lineDeriv ℝ (coordDeriv ν f) x (Pi.single μ 1) =
    lineDeriv ℝ (coordDeriv μ f) x (Pi.single ν 1)
  rw [hcongr1.lineDeriv_eq, hcongr2.lineDeriv_eq,
    hdiff1.lineDeriv_eq_fderiv, hdiff2.lineDeriv_eq_fderiv]
  have hcl1 : fderiv ℝ (fun y => fderiv ℝ f y (Pi.single ν 1)) x (Pi.single μ 1)
      = fderiv ℝ (fderiv ℝ f) x (Pi.single μ 1) (Pi.single ν 1) := by
    rw [(hdf'.hasFDerivAt.clm_apply (hasFDerivAt_const _ x)).fderiv]
    simp
  have hcl2 : fderiv ℝ (fun y => fderiv ℝ f y (Pi.single μ 1)) x (Pi.single ν 1)
      = fderiv ℝ (fderiv ℝ f) x (Pi.single ν 1) (Pi.single μ 1) := by
    rw [(hdf'.hasFDerivAt.clm_apply (hasFDerivAt_const _ x)).fderiv]
    simp
  rw [hcl1, hcl2]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- Linearity of `coordDeriv` under pointwise addition of differentiable coordinate slices. -/
lemma coordDeriv_add {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ (fun s => f (Function.update x μ s)) (x μ))
    (hg : DifferentiableAt ℝ (fun s => g (Function.update x μ s)) (x μ)) :
    coordDeriv μ (fun y => f y + g y) x = coordDeriv μ f x + coordDeriv μ g x := by
  simp only [coordDeriv_eq_deriv_update]
  exact deriv_add hf hg

/-- Linearity of `coordDeriv` under pointwise subtraction of differentiable coordinate slices. -/
lemma coordDeriv_sub {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ (fun s => f (Function.update x μ s)) (x μ))
    (hg : DifferentiableAt ℝ (fun s => g (Function.update x μ s)) (x μ)) :
    coordDeriv μ (fun y => f y - g y) x = coordDeriv μ f x - coordDeriv μ g x := by
  simp only [coordDeriv_eq_deriv_update]
  exact deriv_sub hf hg

/-- Linearity of `coordDeriv` under constant scalar multiplication. -/
lemma coordDeriv_const_mul {n : ℕ} (μ : Fin n) (c : ℝ) {f : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ) :
    coordDeriv μ (fun y => c * f y) x = c * coordDeriv μ f x := by
  simp only [coordDeriv_eq_deriv_update]
  exact deriv_const_mul_field c

/-- Linearity of `coordDeriv` over finite `Fin m` sums of differentiable slices. -/
lemma coordDeriv_sum {n m : ℕ} (μ : Fin n) (F : Fin m → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hF : ∀ k, DifferentiableAt ℝ (fun s => F k (Function.update x μ s)) (x μ)) :
    coordDeriv μ (fun y => ∑ k : Fin m, F k y) x = ∑ k : Fin m, coordDeriv μ (F k) x := by
  have hs : (fun s => ∑ k : Fin m, F k (Function.update x μ s))
      = ∑ k : Fin m, fun s => F k (Function.update x μ s) := by
    funext s; simp only [Finset.sum_apply]
  simp only [coordDeriv_eq_deriv_update, hs]
  exact deriv_sum fun k _ => hF k

/-- A `C³` scalar field has `C²` coordinate partial derivatives. -/
lemma contDiffAt_coordDeriv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (hf : ContDiffAt ℝ 3 f x) : ContDiffAt ℝ 2 (coordDeriv μ f) x := by
  have hf_nhds : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 f y :=
    (hf.of_le (by norm_num)).eventually (by simp)
  have hcongr : coordDeriv μ f =ᶠ[nhds x] fun y => fderiv ℝ f y (Pi.single μ 1) :=
    hf_nhds.mono fun y hy => (hy.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have hdf' : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (m := 2) (by norm_num)
  have hclm : ContDiffAt ℝ 2 (fun y => fderiv ℝ f y (Pi.single μ 1)) x :=
    hdf'.clm_apply contDiffAt_const
  exact hclm.congr_of_eventuallyEq hcongr

/-- A `C²` scalar field has differentiable coordinate partial derivatives. -/
lemma coordDeriv_differentiableAt {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fun y => coordDeriv μ f y) x := by
  have hf_nhds : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hcongr : coordDeriv μ f =ᶠ[nhds x] fun y => fderiv ℝ f y (Pi.single μ 1) :=
    hf_nhds.mono fun y hy => (hy.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have hdf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (hdf'.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hcongr

/-- The coordinate derivative of a negated field is the negation of its coordinate
derivative. -/
lemma coordDeriv_neg {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordDeriv μ (fun y => -f y) x = -coordDeriv μ f x := by
  rw [coordDeriv_eq_deriv_update, coordDeriv_eq_deriv_update]
  simp

/-- Leibniz rule for `coordDeriv` under pointwise multiplication of differentiable
slices. -/
lemma coordDeriv_mul {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ (fun s => f (Function.update x μ s)) (x μ))
    (hg : DifferentiableAt ℝ (fun s => g (Function.update x μ s)) (x μ)) :
    coordDeriv μ (fun y => f y * g y) x =
      coordDeriv μ f x * g x + f x * coordDeriv μ g x := by
  have hm := hf.hasDerivAt.fun_mul hg.hasDerivAt
  simpa [coordDeriv_eq_deriv_update, Function.update_eq_self] using hm.deriv

/-- Quotient rule for `coordDeriv` under pointwise division of differentiable slices. -/
lemma coordDeriv_div {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ (fun s => f (Function.update x μ s)) (x μ))
    (hg : DifferentiableAt ℝ (fun s => g (Function.update x μ s)) (x μ)) (hg0 : g x ≠ 0) :
    coordDeriv μ (fun y => f y / g y) x =
      (coordDeriv μ f x * g x - f x * coordDeriv μ g x) / g x ^ 2 := by
  have hg' : g (Function.update x μ (x μ)) ≠ 0 := by
    simpa [Function.update_eq_self] using hg0
  simp only [coordDeriv_eq_deriv_update]
  simpa [Function.update_eq_self] using (hf.hasDerivAt.fun_div hg.hasDerivAt hg').deriv

/-- A differentiable field on `ℝⁿ` admits `HasDerivAt` along each coordinate slice, with
derivative `coordDeriv`. -/
lemma hasDerivAt_update_slice {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s => f (Function.update x μ s)) (coordDeriv μ f x) (x μ) := by
  rw [coordDeriv_eq_deriv_update]
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x μ (x μ)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (x μ) (hasDerivAt_update x μ (x μ))).differentiableAt.hasDerivAt

/-- The derivative of the trigonometric slice `t ↦ sin² t`: `(sin² t)' = 2 sin t cos t`.
This is the identity a coordinate derivative needs when it runs along an angular
direction. -/
lemma hasDerivAt_sin_sq (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ :=
  ((hasDerivAt_pow 2 (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)).congr_deriv (by ring)

/-- A differentiable field on `ℝⁿ` has differentiable coordinate slices. -/
lemma slice_differentiableAt {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun s => f (Function.update x μ s)) (x μ) :=
  (hasDerivAt_update_slice μ hf).differentiableAt


open Topology Filter

lemma eventually_differentiableAt_of_contDiffAt_two {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  obtain ⟨u, hu, h'u⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.1 hu with ⟨v, vu, v_open, xv⟩
  filter_upwards [v_open.mem_nhds xv] with y hy
  exact ((h'u.mono vu y hy).contDiffAt (v_open.mem_nhds hy)).differentiableAt two_ne_zero

/-- The coordinate partial derivative of a `C²` field is `C¹` at `x`. -/
lemma contDiffAt_one_pd {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (ν : Fin n) :
    ContDiffAt ℝ 1 (coordDeriv ν f) x := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hclm : ContDiffAt ℝ 1 (fun y => fderiv ℝ f y (Pi.single ν 1)) x :=
    hfd.clm_apply contDiffAt_const
  have heq : coordDeriv ν f =ᶠ[𝓝 x] fun y => fderiv ℝ f y (Pi.single ν 1) := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt_two hf] with y hy
    exact coordDeriv_eq_fderiv (μ := ν) hy
  exact hclm.congr_of_eventuallyEq heq

/-! ## B. Covariant derivatives and divergence -/

/-! ## C. Metric compatibility and Riemann symmetries -/

/-- Component form of the second covariant derivative of a `(0, 2)` tensor:
`∇_l T_{ij} = ∂_l T_{ij} - Γ^a_{li} T_{aj} - Γ^a_{lj} T_{ia}`. -/
lemma covDeriv2_eq {n : ℕ} (g ginv T : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (l i j : Fin n) :
    covDeriv2 g ginv T x l i j =
      coordDeriv l (fun y => T y i j) x
        - ∑ a, christoffel g ginv x a l i * T x a j
        - ∑ a, christoffel g ginv x a l j * T x i a := rfl

/-- Component form of the second covariant derivative of a `(2, 0)` tensor. -/
lemma covDeriv2Up_eq {n : ℕ} (g ginv T : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (l i j : Fin n) :
    covDeriv2Up g ginv T x l i j =
      coordDeriv l (fun y => T y i j) x
        + ∑ a, christoffel g ginv x i l a * T x a j
        + ∑ a, christoffel g ginv x j l a * T x i a := rfl

/-- Component form of the covariant derivative of the Riemann tensor. -/
lemma covDerivRiemann_eq {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (l ρ σ μ ν : Fin n) :
    covDerivRiemann g ginv x l ρ σ μ ν =
      coordDeriv l (fun y => riemann g ginv y ρ σ μ ν) x
        + ∑ a, christoffel g ginv x ρ l a * riemann g ginv x a σ μ ν
        - ∑ a, christoffel g ginv x a l σ * riemann g ginv x ρ a μ ν
        - ∑ a, christoffel g ginv x a l μ * riemann g ginv x ρ σ a ν
        - ∑ a, christoffel g ginv x a l ν * riemann g ginv x ρ σ μ a :=
            rfl

/-- Component form of the covariant divergence of a `(0, 2)` tensor. -/
lemma covDiv2_eq {n : ℕ} (g ginv T : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (j : Fin n) :
    covDiv2 g ginv T x j = ∑ μ, ∑ ν, ginv x μ ν * covDeriv2 g ginv T x μ ν j := rfl

/-- The Christoffel symbols are symmetric in their lower two indices whenever
`g` is symmetric near `x`. -/
lemma christoffel_symm {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (hgSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (k i j : Fin n) :
    christoffel g ginv x k i j = christoffel g
        ginv x k j i := by
  simp only [christoffel]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have hsym : coordDeriv l (fun y => g y i j) x =
      coordDeriv l (fun y => g y j i) x :=
    coordDeriv_congr_nhds l x (hgSymm.mono fun y hy => hy i j)
  rw [hsym]
  ring

/-- **General metric compatibility**: `∇_l g_{ij} = 0` in arbitrary dimension
`n`, requiring only local symmetry of `g` and the inverse relation at `x`. -/
lemma metric_compat {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (hgSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hInv : ∀ m j, ∑ a, ginv x a m * g x a j = if m = j then 1 else 0)
    (l i j : Fin n) :
    covDeriv2 g ginv g x l i j = 0 := by
  have hsum : ∀ p q : Fin n,
      (∑ a, christoffel g ginv x a l p * g x a q) =
        (1 / 2) * (coordDeriv l (fun y => g y p q) x
          + coordDeriv p (fun y => g y l q) x
          - coordDeriv q (fun y => g y l p) x) := by
    intro p q
    simp only [christoffel, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      ∑ m, ∑ a, (1 / 2) * (ginv x a m *
          (coordDeriv l (fun y => g y p m) x
            + coordDeriv p (fun y => g y l m) x
            - coordDeriv m (fun y => g y l p) x)) * g x a q
          = ∑ m, (1 / 2) * (coordDeriv l (fun y => g y p m) x
            + coordDeriv p (fun y => g y l m) x
              - coordDeriv m (fun y => g y l p) x) * (∑ a, ginv x a m
                * g x a q) := by
            apply Finset.sum_congr rfl
            intro m _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            ring
      _ = ∑ m, (1 / 2) * (coordDeriv l (fun y => g y p m) x
        + coordDeriv p (fun y => g y l m) x
            - coordDeriv m (fun y => g y l p) x) *
            (if m = q then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro m _
            rw [hInv m q]
      _ = (1 / 2) * (coordDeriv l (fun y => g y p q) x
        + coordDeriv p (fun y => g y l q) x
            - coordDeriv q (fun y => g y l p) x) := by
            simp
  have h1 := hsum i j
  have h2 : (∑ a, christoffel g ginv x a l j * g x i a) =
      (1 / 2) * (coordDeriv l (fun y => g y j i) x
        + coordDeriv j (fun y => g y l i) x
        - coordDeriv i (fun y => g y l j) x) := by
    have hg0 : ∀ a b, g x a b = g x b a := hgSymm.self_of_nhds
    have hrewrite : (∑ a, christoffel g ginv x a l j * g x i a) =
        ∑ a, christoffel g ginv x a l j * g x a i := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hg0 i a]
    rw [hrewrite, hsum j i]
  have hpd_sym : coordDeriv l (fun y => g y j i) x =
      coordDeriv l (fun y => g y i j) x :=
    coordDeriv_congr_nhds l x (hgSymm.mono fun y hy => hy j i)
  rw [covDeriv2]
  rw [h1, h2, hpd_sym]
  ring

/-- The coordinate derivative of the metric, in component form: metric compatibility
`∇_l g_{kj} = 0` solved for `∂_l g_{kj}` gives
`∂_l g_{kj} = ∑_a Γ^a_{lk} g_{aj} + ∑_a Γ^a_{lj} g_{ka}`. -/
lemma coordDeriv_g_eq {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (hgSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hInv : ∀ m j, ∑ a, ginv x a m * g x a j = if m = j then 1 else 0)
    (l k j : Fin n) :
    coordDeriv l (fun y => g y k j) x =
      (∑ a, christoffel g ginv x a l k * g x a j)
        + ∑ a, christoffel g ginv x a l j * g x k a := by
  have h := metric_compat g ginv hgSymm hInv l k j
  rw [covDeriv2_eq] at h
  linarith

/-- Neighborhood form of `coordDeriv_g_eq`: on a neighborhood of `x`, the
    coordinate
derivative of the metric equals the Christoffel component expression. -/
lemma coordDeriv_g_eq_nhds {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin
    n → ℝ}
    (hgSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hInv : ∀ᶠ y in 𝓝 x, ∀ m j, ∑ a, ginv y a m * g y a j = if m = j then 1 else 0)
    (a b c : Fin n) :
    (fun y => coordDeriv c (fun z => g z a b) y) =ᶠ[𝓝 x]
      fun y => (∑ β, christoffel g ginv y β c a * g y β b)
        + ∑ β, christoffel g ginv y β c b * g y a β := by
  have hS : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ∀ i j, g z i j = g z j i :=
    eventually_eventually_nhds.mpr hgSymm
  filter_upwards [hS, hInv] with y hyS hyInv
  have h := metric_compat g ginv hyS hyInv c a b
  rw [covDeriv2_eq] at h
  linarith

/-- The coordinate derivative of the inverse metric: differentiating `g * ginv = 1`
and solving for `∂ ginv` gives `∂_l ginv^{ib} = -∑_{j,k} ginv^{ik} (∂_l g_{kj}) ginv^{jb}`. -/
private lemma coordDeriv_ginv_eq {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    {x : Fin n → ℝ}
    (hInvL : ∀ᶠ y in 𝓝 x, ∀ i j, ∑ k, ginv y i k * g y k j = if i = j then 1 else 0)
    (hInvR : ∀ i j, ∑ k, g x i k * ginv x k j = if i = j then 1 else 0)
    (hgD : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hginvD : ∀ i j, DifferentiableAt ℝ (fun y => ginv y i j) x)
    (l i b : Fin n) :
    coordDeriv l (fun y => ginv y i b) x =
      -∑ j, ∑ k, ginv x i k * coordDeriv l (fun y => g y k j) x
        * ginv x j b := by
  have hdiff : ∀ j, ∑ k, (coordDeriv l (fun y => ginv y i k) x * g x k j
      + ginv x i k * coordDeriv l (fun y => g y k j) x) = 0 := by
    intro j
    have hconst : coordDeriv l (fun y => ∑ k, ginv y i k * g y k j) x = 0 := by
      rw [coordDeriv_congr_nhds l x (hInvL.mono fun y hy => hy i j)]
      exact coordDeriv_const l _ x
    rw [coordDeriv_sum l (fun k y => ginv y i k * g y k j) x
      (fun k => slice_differentiableAt l ((hginvD i k).mul (hgD k j)))] at hconst
    rw [← hconst]
    apply Finset.sum_congr rfl
    intro k _
    exact (coordDeriv_mul l x (slice_differentiableAt l (hginvD i k))
      (slice_differentiableAt l (hgD k j))).symm
  have h1 : coordDeriv l (fun y => ginv y i b) x =
      ∑ k, coordDeriv l (fun y => ginv y i k) x * (∑ j, g x k j
        * ginv x j b) := by
    simp [hInvR]
  rw [h1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep : ∀ j, (∑ k, coordDeriv l (fun y => ginv y i k) x * (g x k j
    * ginv x j b)) =
      -(∑ k, ginv x i k *
        coordDeriv l (fun y => g y k j) x * ginv x j b) := by
    intro j
    have hd := hdiff j
    have hmul : (∑ k, (coordDeriv l (fun y => ginv y i k) x * g x k j
        + ginv x i k * coordDeriv l (fun y => g y k j) x) * ginv x j b)
          = 0 := by
      rw [← Finset.sum_mul, hd, zero_mul]
    have hsplit : (∑ k, (coordDeriv l (fun y => ginv y i k) x * g x k j
        + ginv x i k * coordDeriv l (fun y => g y k j) x) * ginv x j b) =
        (∑ k, coordDeriv l (fun y => ginv y i k) x * (g x k j * ginv x j b))
          + ∑ k, ginv x i k * coordDeriv l (fun y => g y k j) x
            * ginv x j b := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    linarith
  simp_rw [hstep, Finset.sum_neg_distrib]

/-- **Inverse metric compatibility**: `∇_l g^{ij} = 0`. -/
lemma inv_metric_compat {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (hgSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hInvL : ∀ᶠ y in 𝓝 x, ∀ i j, ∑ k, ginv y i k * g y k j = if i = j then 1 else 0)
    (hInvR : ∀ i j, ∑ k, g x i k * ginv x k j = if i = j then 1 else 0)
    (hginvSymm : ∀ i j, ginv x i j = ginv x j i)
    (hgD : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hginvD : ∀ i j, DifferentiableAt ℝ (fun y => ginv y i j) x)
    (l i b : Fin n) :
    covDeriv2Up g ginv ginv x l i b = 0 := by
  have hInvAt : ∀ m j, ∑ a, ginv x a m * g x a j = if m = j then 1 else 0 := by
    intro m j
    have h0 := hInvL.self_of_nhds m j
    simpa [hginvSymm] using h0
  have hpd_ginv : coordDeriv l (fun y => ginv y i b) x =
      -∑ j, ∑ k, ginv x i k * coordDeriv l (fun y => g y k j) x
        * ginv x j b := coordDeriv_ginv_eq g ginv hInvL hInvR hgD hginvD l i b
  have hmc : ∀ k j, coordDeriv l (fun y => g y k j) x =
      (∑ a, christoffel g ginv x a l k * g x a j)
        + ∑ a, christoffel g ginv x a l j * g x k a :=
    coordDeriv_g_eq g ginv hgSymm hInvAt l
  have hterm1 : (∑ j, ∑ k, ginv x i k * (∑ a, christoffel g ginv x a l k
      * g x a j) * ginv x j b) =
      ∑ k, christoffel g ginv x b l k * ginv x i k := by
    calc
      ∑ j, ∑ k, ginv x i k * (∑ a, christoffel g ginv x a l k * g x a j)
          * ginv x j b
          = ∑ k, ∑ a, ginv x i k * christoffel g ginv x a l k *
              (∑ j, g x a j * ginv x j b) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro k _
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = ∑ k, christoffel g ginv x b l k * ginv x i k := by
            apply Finset.sum_congr rfl
            intro k _
            simp_rw [hInvR]
            simp [mul_comm]
  have hterm2 : (∑ j, ∑ k, ginv x i k * (∑ a, christoffel g ginv x a l j
      * g x k a) * ginv x j b) =
      ∑ j, christoffel g ginv x i l j * ginv x j b := by
    calc
      ∑ j, ∑ k, ginv x i k * (∑ a, christoffel g ginv x a l j * g x k a)
          * ginv x j b
          = ∑ j, ∑ a, christoffel g ginv x a l j * ginv x j b *
              (∑ k, ginv x i k * g x k a) := by
            apply Finset.sum_congr rfl
            intro j _
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro k _
            ring
      _ = ∑ j, christoffel g ginv x i l j * ginv x j b := by
            apply Finset.sum_congr rfl
            intro j _
            simp_rw [hInvL.self_of_nhds]
            simp
  rw [covDeriv2Up_eq, hpd_ginv]
  have hsplit : (∑ j, ∑ k, ginv x i k * coordDeriv l (fun y => g y k j) x
    * ginv x j b) =
      (∑ j, ∑ k, ginv x i k * (∑ a, christoffel g ginv x a l k * g x a j)
          * ginv x j b)
        + ∑ j, ∑ k, ginv x i k * (∑ a, christoffel g ginv x a l j * g x k
            a) * ginv x j b := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hmc k j]
    ring
  rw [hsplit, hterm1, hterm2]
  ring

/-- The component projection of `riemann`:
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ}
  + ∑_l (Γ^ρ_{μl} Γ^l_{νσ} - Γ^ρ_{νl} Γ^l_{μσ})`.
Every curvature lemma states its goal through this projection instead of unfolding `riemann`. -/
lemma riemann_apply {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) :
    riemann g ginv x ρ σ μ ν =
      coordDeriv μ (fun y => christoffel g ginv y ρ ν
          σ) x
        - coordDeriv ν (fun y => christoffel g ginv y
            ρ μ σ) x
        + ∑ l, (christoffel g ginv x ρ μ l *
            christoffel g ginv x l ν σ
          - christoffel g ginv x ρ ν l *
              christoffel g ginv x l μ σ) := rfl

/-- Antisymmetry of the Riemann tensor in its last two indices. -/
lemma riemann_skew_last {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) :
    riemann g ginv x ρ σ μ ν = -riemann g ginv x ρ σ ν μ := by
  rw [riemann_apply, riemann_apply]
  have hsum : (∑ l, (christoffel g ginv x ρ μ l *
      christoffel g ginv x l ν σ
      - christoffel g ginv x ρ ν l *
          christoffel g ginv x l μ σ)) =
      -(∑ l, (christoffel g ginv x ρ ν l *
          christoffel g ginv x l μ σ
        - christoffel g ginv x ρ μ l *
            christoffel g ginv x l ν σ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hsum]
  ring

/-- The second coordinate derivative of the metric, in component form: differentiating
`∂_q g_{ασ} = ∑_β Γ^β_{qα} g_{βσ} + ∑_β Γ^β_{qσ} g_{αβ}` once more and applying the
product rule gives `∂_p ∂_q g_{ασ}` as a sum of derivative-of-Christoffel and
Christoffel-squared terms. -/
lemma coordDeriv_coordDeriv_g {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x :
    Fin n → ℝ}
    (hgSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hInv : ∀ᶠ y in 𝓝 x, ∀ m j, ∑ a, ginv y a m * g y a j = if m = j then 1 else 0)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x)
    (hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => christoffel g ginv y k i
        j) x)
    (α σ p q : Fin n) :
    coordDeriv p (coordDeriv q (fun z => g z α σ)) x =
      (∑ β, coordDeriv p (fun y => christoffel g ginv
          y β q α) x * g x β σ)
        + (∑ β, coordDeriv p (fun y => christoffel g
            ginv y β q σ) x * g x α β)
        + (∑ β, ∑ γ, christoffel g ginv x β q α *
            christoffel g ginv x γ p β * g x γ σ)
        + (∑ β, ∑ γ, christoffel g ginv x β q α *
            christoffel g ginv x γ p σ * g x β γ)
        + (∑ β, ∑ γ, christoffel g ginv x β q σ *
            christoffel g ginv x γ p α * g x γ β)
        + (∑ β, ∑ γ, christoffel g ginv x β q σ *
            christoffel g ginv x γ p β * g x α γ) := by
  have hgD : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x :=
    fun i j => (hgC2 i j).differentiableAt two_ne_zero
  have hmc_nhds := coordDeriv_g_eq_nhds g ginv hgSymm hInv
  rw [coordDeriv_congr_nhds p x (hmc_nhds α σ q)]
  have h1 : DifferentiableAt ℝ (fun y => ∑ β, christoffel g ginv y β q α
      * g y β σ) x :=
    DifferentiableAt.fun_sum fun β _ => (hΓD β q α).mul (hgD β σ)
  have h2 : DifferentiableAt ℝ (fun y => ∑ β, christoffel g ginv y β q σ
      * g y α β) x :=
    DifferentiableAt.fun_sum fun β _ => (hΓD β q σ).mul (hgD α β)
  rw [coordDeriv_add p x (slice_differentiableAt p h1) (slice_differentiableAt
      p h2),
    coordDeriv_sum p (fun β y => christoffel g ginv y
        β q α * g y β σ) x
      (fun β => slice_differentiableAt p ((hΓD β q α).fun_mul (hgD β σ))),
    coordDeriv_sum p (fun β y => christoffel g ginv y
        β q σ * g y α β) x
      (fun β => slice_differentiableAt p ((hΓD β q σ).fun_mul (hgD α β)))]
  have hm1 : ∀ β, coordDeriv p (fun y => christoffel
      g ginv y β q α
    * g y β σ) x =
      coordDeriv p (fun y => christoffel g ginv y β q
          α) x * g x β σ +
        christoffel g ginv x β q α *
          ((∑ γ, christoffel g ginv x γ p β * g x γ σ) +
            ∑ γ, christoffel g ginv x γ p σ * g x β γ) := by
    intro β
    have hβ : coordDeriv p (fun y => g y β σ) x =
        (∑ γ, christoffel g ginv x γ p β * g x γ σ) +
          ∑ γ, christoffel g ginv x γ p σ * g x β γ := (hmc_nhds β σ
              p).self_of_nhds
    rw [coordDeriv_mul p x (slice_differentiableAt p (hΓD β q α))
      (slice_differentiableAt p (hgD β σ)), hβ]
  have hm2 : ∀ β, coordDeriv p (fun y => christoffel
      g ginv y β q σ
    * g y α β) x =
      coordDeriv p (fun y => christoffel g ginv y β q
          σ) x * g x α β +
        christoffel g ginv x β q σ *
          ((∑ γ, christoffel g ginv x γ p α * g x γ β) +
            ∑ γ, christoffel g ginv x γ p β * g x α γ) := by
    intro β
    have hβ : coordDeriv p (fun y => g y α β) x =
        (∑ γ, christoffel g ginv x γ p α * g x γ β) +
          ∑ γ, christoffel g ginv x γ p β * g x α γ := (hmc_nhds α β
              p).self_of_nhds
    rw [coordDeriv_mul p x (slice_differentiableAt p (hΓD β q σ))
      (slice_differentiableAt p (hgD α β)), hβ]
  simp_rw [hm1, hm2, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  simp_rw [mul_assoc]
  ring

/-- **Skew-symmetry of the lowered Riemann tensor in its first pair**:
`R_{ασμν} + R_{σαμν} = 0`, derived from `∂_μ ∂_ν g_{ασ} = ∂_ν ∂_μ g_{ασ}` and
metric compatibility.  See arXiv:gr-qc/9712019, p. 72. [ref: Carroll1997, p. 72] -/
lemma riemann_lower_skew_first {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    {x : Fin n → ℝ}
    (hgSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hInv : ∀ᶠ y in 𝓝 x, ∀ m j, ∑ a, ginv y a m * g y a j = if m = j then 1 else 0)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x)
    (hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => christoffel g ginv y k i
        j) x)
    (α σ μ ν : Fin n) :
    (∑ β, g x α β * riemann g ginv x β σ μ ν) +
      (∑ β, g x σ β * riemann g ginv x β α μ ν) = 0 := by
  have hcomm : coordDeriv μ (coordDeriv ν (fun z => g z α
    σ)) x - coordDeriv ν (coordDeriv μ (fun z => g z α σ)) x
    = 0 := by
    rw [coordDeriv_comm μ ν (hgC2 α σ)]
    ring
  have hg0 : ∀ a b, g x a b = g x b a := hgSymm.self_of_nhds
  have hcross1 :
      (∑ β, ∑ γ, christoffel g ginv x β ν α *
          christoffel g ginv x γ μ σ * g x β γ) =
      (∑ β, ∑ γ, christoffel g ginv x β μ σ *
          christoffel g ginv x γ ν α * g x γ β) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    apply Finset.sum_congr rfl
    intro γ _
    rw [hg0 γ β]
    ring
  have hcross2 :
      (∑ β, ∑ γ, christoffel g ginv x β ν σ *
          christoffel g ginv x γ μ α * g x γ β) =
      (∑ β, ∑ γ, christoffel g ginv x β μ α *
          christoffel g ginv x γ ν σ * g x β γ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    apply Finset.sum_congr rfl
    intro γ _
    ring
  have hswap1 :
      (∑ β, ∑ γ, christoffel g ginv x β ν α *
          christoffel g ginv x γ μ β * g x γ σ) =
      (∑ β, g x σ β * ∑ γ, christoffel g ginv x β μ γ *
          christoffel g ginv x γ ν α) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    rw [hg0 σ β]
    ring
  have hswap2 :
      (∑ β, ∑ γ, christoffel g ginv x β μ α *
          christoffel g ginv x γ ν β * g x γ σ) =
      (∑ β, g x σ β * ∑ γ, christoffel g ginv x β ν γ *
          christoffel g ginv x γ μ α) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    rw [hg0 σ β]
    ring
  have hswap3 :
      (∑ β, ∑ γ, christoffel g ginv x β ν σ *
          christoffel g ginv x γ μ β * g x α γ) =
      (∑ β, g x α β * ∑ γ, christoffel g ginv x β μ γ *
          christoffel g ginv x γ ν σ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    ring
  have hswap4 :
      (∑ β, ∑ γ, christoffel g ginv x β μ σ *
          christoffel g ginv x γ ν β * g x α γ) =
      (∑ β, g x α β * ∑ γ, christoffel g ginv x β ν γ *
          christoffel g ginv x γ μ σ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    ring
  rw [coordDeriv_coordDeriv_g g ginv hgSymm hInv hgC2 hΓD α σ μ ν,
    coordDeriv_coordDeriv_g g ginv hgSymm hInv hgC2 hΓD α σ ν μ,
    hcross1, hcross2, hswap1, hswap2, hswap3, hswap4] at hcomm
  have htarget :
      (∑ β, g x α β * riemann g ginv x β σ μ ν) +
        (∑ β, g x σ β * riemann g ginv x β α μ ν) =
      (∑ β, coordDeriv μ (fun y => christoffel g ginv
          y β ν α) x * g x β σ)
        + (∑ β, coordDeriv μ (fun y => christoffel g
            ginv y β ν σ) x * g x α β)
        + (∑ β, g x σ β * ∑ γ, christoffel g ginv x β μ γ *
            christoffel g ginv x γ ν α)
        + (∑ β, g x α β * ∑ γ, christoffel g ginv x β μ γ *
            christoffel g ginv x γ ν σ)
        - (∑ β, coordDeriv ν (fun y => christoffel g
            ginv y β μ α) x * g x β σ)
        - (∑ β, coordDeriv ν (fun y => christoffel g
            ginv y β μ σ) x * g x α β)
        - (∑ β, g x σ β * ∑ γ, christoffel g ginv x β ν γ *
            christoffel g ginv x γ μ α)
        - (∑ β, g x α β * ∑ γ, christoffel g ginv x β ν γ *
            christoffel g ginv x γ μ σ) := by
    simp only [riemann, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
    have hs1 : ∀ (f : Fin n → ℝ), (∑ β, g x σ β * f β) = ∑ β, f β * g x β σ := by
      intro f
      apply Finset.sum_congr rfl
      intro β _
      rw [hg0 σ β]
      ring
    have ha1 : ∀ (f : Fin n → ℝ), (∑ β, g x α β * f β) = ∑ β, f β * g x α β := by
      intro f
      apply Finset.sum_congr rfl
      intro β _
      ring
    simp_rw [hs1, ha1, ← Finset.mul_sum]
    ring
  rw [htarget]
  linarith

/-- **Pair symmetry from the algebraic Bianchi identity** (MTW four-Bianchi
argument): antisymmetry in both pairs plus
`R_{ijkl} + R_{iklj} + R_{iljk} = 0` implies `R_{ijkl} = R_{klij}`.
See arXiv:gr-qc/9712019, p. 73. [ref: Carroll1997, p. 73] -/
lemma pair_symm_of_skew_bianchi {n : ℕ}
    {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hskew_first : ∀ i j k l, R i j k l = -R j i k l)
    (hskew_last : ∀ i j k l, R i j k l = -R i j l k)
    (hbianchi : ∀ i j k l, R i j k l + R i k l j + R i l j k = 0)
    (i j k l : Fin n) : R i j k l = R k l i j := by
  have hcycle : R i j k l = 2 * R k l i j - R i j k l := by
    calc
      R i j k l = -R i j l k := hskew_last i j k l
      _ = R j i l k := by rw [hskew_first i j l k]; ring
      _ = -R j l k i - R j k i l := by
            have h := hbianchi j i l k
            linarith
      _ = R l j k i + R k j i l := by
            rw [hskew_first j l k i, hskew_first j k i l]
            ring
      _ = (-R l k i j - R l i j k) + (-R k i l j - R k l j i) := by
            have h1 := hbianchi l j k i
            have h2 := hbianchi k j i l
            linarith
      _ = 2 * R k l i j + R i l j k + R i k l j := by
            rw [hskew_first l k i j, hskew_first l i j k,
              hskew_first k i l j, hskew_last k l j i]
            ring
      _ = 2 * R k l i j - R i j k l := by
            have h := hbianchi i l j k
            linarith
  linarith

/-- **Algebraic first Bianchi identity for the coordinate Riemann tensor**:
`R^ρ_{σμν} + R^ρ_{μνσ} + R^ρ_{νσμ} = 0`, using symmetry of the Christoffel
symbols in a neighborhood.  See arXiv:gr-qc/9712019, p. 73.
[ref: Carroll1997, p. 73] -/
lemma riemann_bianchi {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ)
    (hΓ : ∀ᶠ y in 𝓝 x, ∀ k i j, christoffel g ginv y k i j =
      christoffel g ginv y k j i)
    (ρ σ μ ν : Fin n) :
    riemann g ginv x ρ σ μ ν + riemann g ginv x ρ μ ν σ
      + riemann g ginv x ρ ν σ μ = 0 := by
  have hd : ∀ a k i j,
      coordDeriv a (fun y => christoffel g ginv y k i
          j) x =
        coordDeriv a (fun y => christoffel g ginv y k
            j i) x := by
    intro a k i j
    exact coordDeriv_congr_nhds a x (hΓ.mono fun y hy => hy k i j)
  simp only [riemann]
  rw [hd ν ρ μ σ, hd σ ρ ν μ, hd μ ρ σ ν]
  have hxΓ := hΓ.self_of_nhds
  simp_rw [hxΓ]
  set S1 : ℝ := ∑ l, (christoffel g ginv x ρ μ l *
    christoffel g ginv x l σ ν -
    christoffel g ginv x ρ ν l * christoffel g
        ginv x l σ μ) with hS1
  set S2 : ℝ := ∑ l, (christoffel g ginv x ρ ν l *
    christoffel g ginv x l σ μ -
    christoffel g ginv x ρ σ l * christoffel g
        ginv x l μ ν) with hS2
  set S3 : ℝ := ∑ l, (christoffel g ginv x ρ σ l *
    christoffel g ginv x l μ ν -
    christoffel g ginv x ρ μ l * christoffel g
        ginv x l σ ν) with hS3
  have hsum : S1 + S2 + S3 = 0 := by
    rw [hS1, hS2, hS3]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro l _
    ring
  linear_combination hsum

/-- **Lowered first Bianchi identity**: `R_{ασμν} + R_{αμνσ} + R_{ανσμ} = 0`.
See arXiv:gr-qc/9712019, p. 73. [ref: Carroll1997, p. 73] -/
lemma riemann_lower_bianchi {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ)
    (hΓ : ∀ᶠ y in 𝓝 x, ∀ k i j, christoffel g ginv y k i j =
      christoffel g ginv y k j i)
    (α σ μ ν : Fin n) :
    (∑ β, g x α β * riemann g ginv x β σ μ ν)
      + (∑ β, g x α β * riemann g ginv x β μ ν σ)
      + (∑ β, g x α β * riemann g ginv x β ν σ μ) = 0 := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro β _
  have h := riemann_bianchi g ginv x hΓ β σ μ ν
  linear_combination (g x α β) * h

/-- **Pair symmetry of the lowered Riemann tensor**:
`R_{ασμν} = R_{μνασ}`.  See arXiv:gr-qc/9712019, p. 73.
[ref: Carroll1997, p. 73] -/
lemma riemann_lower_pair_symm {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    {x : Fin n → ℝ}
    (hgSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hInv : ∀ᶠ y in 𝓝 x, ∀ m j, ∑ a, ginv y a m * g y a j = if m = j then 1 else 0)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x)
    (hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => christoffel g ginv y k i
        j) x)
    (hΓ : ∀ᶠ y in 𝓝 x, ∀ k i j, christoffel g ginv y k i j =
      christoffel g ginv y k j i)
    (α σ μ ν : Fin n) :
    (∑ β, g x α β * riemann g ginv x β σ μ ν) =
      (∑ β, g x μ β * riemann g ginv x β ν α σ) := by
  let R : Fin n → Fin n → Fin n → Fin n → ℝ :=
    fun i j k l => ∑ β, g x i β * riemann g ginv x β j k l
  change R α σ μ ν = R μ ν α σ
  refine pair_symm_of_skew_bianchi ?_ ?_ ?_ α σ μ ν
  · intro i j k l
    have h := riemann_lower_skew_first g ginv hgSymm hInv hgC2 hΓD i j k l
    simp only [R]
    linarith
  · intro i j k l
    simp only [R]
    calc
      (∑ β, g x i β * riemann g ginv x β j k l)
          = ∑ β, g x i β * (-riemann g ginv x β j l k) := by
            apply Finset.sum_congr rfl
            intro β _
            rw [riemann_skew_last]
      _ = -∑ β, g x i β * riemann g ginv x β j l k := by
            simp_rw [mul_neg, Finset.sum_neg_distrib]
  · intro i j k l
    exact riemann_lower_bianchi g ginv x hΓ i j k l

/-! ## D. General Second Bianchi Identity -/

/-- Algebraic core of the second Bianchi identity in arbitrary dimension `n`,
parameterised by `(Γ, dΓ, ddΓ)` with `Γ^k_{ij} = Γ^k_{ji}` and
`ddΓ_{ab} = ddΓ_{ba}`. -/
lemma second_bianchi_of {n : ℕ}
    (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    (ddΓ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (hdd : ∀ a b k i j, ddΓ a b k i j = ddΓ b a k i j)
    (l ρ σ μ ν : Fin n) :
    let R : Fin n → Fin n → Fin n → Fin n → ℝ := fun r s m p =>
      dΓ m r p s - dΓ p r m s + ∑ c, (Γ r m c * Γ c p s - Γ r p c * Γ c m s)
    let dR : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ := fun a r s m p =>
      ddΓ a m r p s - ddΓ a p r m s
        + ∑ c, (dΓ a r m c * Γ c p s + Γ r m c * dΓ a c p s
              - dΓ a r p c * Γ c m s - Γ r p c * dΓ a c m s)
    let covR : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ := fun a r s m p =>
      dR a r s m p
        + ∑ k, Γ r a k * R k s m p
        - ∑ k, Γ k a s * R r k m p
        - ∑ k, Γ k a m * R r s k p
        - ∑ k, Γ k a p * R r s m k
    covR l ρ σ μ ν + covR μ ρ σ ν l + covR ν ρ σ l μ = 0 := by
  intro R dR covR
  have hRskew : ∀ r s m p, R r s m p = -R r s p m := by
    intro r s m p
    simp only [R]
    have hs : (∑ c, (Γ r m c * Γ c p s - Γ r p c * Γ c m s)) =
        -(∑ c, (Γ r p c * Γ c m s - Γ r m c * Γ c p s)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro c _
      ring
    rw [hs]
    ring
  have htors :
      (-(∑ k, Γ k l μ * R ρ σ k ν) - ∑ k, Γ k l ν * R ρ σ μ k) +
      (-(∑ k, Γ k μ ν * R ρ σ k l) - ∑ k, Γ k μ l * R ρ σ ν k) +
      (-(∑ k, Γ k ν l * R ρ σ k μ) - ∑ k, Γ k ν μ * R ρ σ l k) = 0 := by
    have h1 : ∀ a b c : Fin n,
        ∑ k, Γ k b a * R ρ σ c k = -(∑ k, Γ k a b * R ρ σ k c) := by
      intro a b c
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [hΓ k b a, hRskew ρ σ c k]
      ring
    rw [h1 l μ ν, h1 μ ν l, h1 ν l μ]
    ring
  have hdd_sum :
      (ddΓ l μ ρ ν σ - ddΓ l ν ρ μ σ) +
      (ddΓ μ ν ρ l σ - ddΓ μ l ρ ν σ) +
      (ddΓ ν l ρ μ σ - ddΓ ν μ ρ l σ) = 0 := by
    rw [hdd μ l ρ ν σ, hdd ν μ ρ l σ, hdd l ν ρ μ σ]
    ring
  have hcubic_pair : ∀ a b c : Fin n,
      (∑ k, Γ ρ a k * ∑ m, Γ k b m * Γ m c σ) =
      (∑ k, Γ k c σ * ∑ m, Γ ρ a m * Γ m b k) := by
    intro a b c
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro m _
    ring
  simp only [covR]
  have hcore :
      (dR l ρ σ μ ν + ∑ k, Γ ρ l k * R k σ μ ν - ∑ k, Γ k l σ * R ρ k μ ν) +
      (dR μ ρ σ ν l + ∑ k, Γ ρ μ k * R k σ ν l - ∑ k, Γ k μ σ * R ρ k ν l) +
      (dR ν ρ σ l μ + ∑ k, Γ ρ ν k * R k σ l μ - ∑ k, Γ k ν σ * R ρ k l μ) = 0 := by
    simp only [dR, R, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hcubic_pair l μ ν, hcubic_pair l ν μ,
        hcubic_pair μ ν l, hcubic_pair μ l ν,
        hcubic_pair ν l μ, hcubic_pair ν μ l]
    have hlin :
        ((∑ c, dΓ l ρ μ c * Γ c ν σ) + (∑ c, Γ ρ μ c * dΓ l c ν σ)
          - (∑ c, dΓ l ρ ν c * Γ c μ σ) - (∑ c, Γ ρ ν c * dΓ l c μ σ)
          + (∑ k, Γ ρ l k * dΓ μ k ν σ) - (∑ k, Γ ρ l k * dΓ ν k μ σ)
          - (∑ k, Γ k l σ * dΓ μ ρ ν k) + (∑ k, Γ k l σ * dΓ ν ρ μ k)) +
        ((∑ c, dΓ μ ρ ν c * Γ c l σ) + (∑ c, Γ ρ ν c * dΓ μ c l σ)
          - (∑ c, dΓ μ ρ l c * Γ c ν σ) - (∑ c, Γ ρ l c * dΓ μ c ν σ)
          + (∑ k, Γ ρ μ k * dΓ ν k l σ) - (∑ k, Γ ρ μ k * dΓ l k ν σ)
          - (∑ k, Γ k μ σ * dΓ ν ρ l k) + (∑ k, Γ k μ σ * dΓ l ρ ν k)) +
        ((∑ c, dΓ ν ρ l c * Γ c μ σ) + (∑ c, Γ ρ l c * dΓ ν c μ σ)
          - (∑ c, dΓ ν ρ μ c * Γ c l σ) - (∑ c, Γ ρ μ c * dΓ ν c l σ)
          + (∑ k, Γ ρ ν k * dΓ l k μ σ) - (∑ k, Γ ρ ν k * dΓ μ k l σ)
          - (∑ k, Γ k ν σ * dΓ l ρ μ k) + (∑ k, Γ k ν σ * dΓ μ ρ l k)) = 0 := by
      have hm : ∀ (f g : Fin n → ℝ), (∑ k, f k * g k) = ∑ k, g k * f k := by
        intro f g
        apply Finset.sum_congr rfl
        intro k _
        ring
      simp_rw [hm (fun k => Γ k l σ), hm (fun k => Γ k μ σ), hm (fun k => Γ k ν σ)]
      ring
    linarith
  linarith

/-- The coordinate derivative of the Riemann tensor, in component form: differentiating
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + ∑_c (Γ^ρ_{μc} Γ^c_{νσ} - Γ^ρ_{νc} Γ^c_{μσ})`
with the product rule. -/
lemma coordDeriv_riemann {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n
    → ℝ}
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => christoffel g ginv y k i j)
        x)
    (a r s m p : Fin n) :
    coordDeriv a (fun y => riemann g ginv y r s m p) x =
      coordDeriv a (fun y => coordDeriv m (fun z =>
        christoffel g ginv z r p s) y) x
        - coordDeriv a (fun y => coordDeriv p (fun z =>
          christoffel g ginv z r m s) y) x
        + ∑ c, (coordDeriv a (fun y => christoffel g
            ginv y r m c) x
          * christoffel g ginv x c p s
              + christoffel g ginv x r m c
                * coordDeriv a (fun y => christoffel
                    g ginv y c p s) x
              - coordDeriv a (fun y => christoffel g
                  ginv y r p c) x
                * christoffel g ginv x c m s
              - christoffel g ginv x r p c
                * coordDeriv a (fun y => christoffel
                    g ginv y c m s) x) := by
  have hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => christoffel g ginv y k
      i j) x :=
    fun k i j => (hΓC2 k i j).differentiableAt two_ne_zero
  have hdΓD : ∀ a k i j,
      DifferentiableAt ℝ (fun y => coordDeriv a (fun z =>
          christoffel g ginv z k
        i j) y) x :=
    fun a k i j => (contDiffAt_one_pd (hΓC2 k i j) a).differentiableAt one_ne_zero
  simp only [riemann_apply]
  have hsub : DifferentiableAt ℝ (fun y =>
      coordDeriv m (fun z => christoffel g ginv z r p
          s) y
        - coordDeriv p (fun z => christoffel g ginv z
            r m s) y) x :=
    (hdΓD m r p s).sub (hdΓD p r m s)
  have hsum : DifferentiableAt ℝ (fun y =>
      ∑ c, (christoffel g ginv y r m c *
          christoffel g ginv y c p s
        - christoffel g ginv y r p c *
            christoffel g ginv y c m s)) x :=
    DifferentiableAt.fun_sum fun c _ =>
      ((hΓD r m c).mul (hΓD c p s)).sub ((hΓD r p c).mul (hΓD c m s))
  rw [coordDeriv_add a x (slice_differentiableAt a hsub)
      (slice_differentiableAt a hsum),
    coordDeriv_sub a x (slice_differentiableAt a (hdΓD m r p s))
      (slice_differentiableAt a (hdΓD p r m s)),
    coordDeriv_sum a
      (fun c y => christoffel g ginv y r m c *
          christoffel g ginv y c p s
        - christoffel g ginv y r p c *
            christoffel g ginv y c m s) x
      (fun c => slice_differentiableAt a
        (((hΓD r m c).fun_mul (hΓD c p s)).fun_sub
          ((hΓD r p c).fun_mul (hΓD c m s))))]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [coordDeriv_sub a x
      (slice_differentiableAt a ((hΓD r m c).fun_mul (hΓD c p s)))
      (slice_differentiableAt a ((hΓD r p c).fun_mul (hΓD c m s))),
    coordDeriv_mul a x (slice_differentiableAt a (hΓD r m c))
      (slice_differentiableAt a (hΓD c p s)),
    coordDeriv_mul a x (slice_differentiableAt a (hΓD r p c))
      (slice_differentiableAt a (hΓD c m s))]
  ring

/-- **General Second Bianchi Identity** in arbitrary coordinates and arbitrary
dimension `n`: `∇_l R^ρ_{σμν} + ∇_μ R^ρ_{σνl} + ∇_ν R^ρ_{σlμ} = 0`. -/
lemma second_bianchi {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (hgSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => christoffel g ginv y k i j)
        x)
    (l ρ σ μ ν : Fin n) :
    covDerivRiemann g ginv x l ρ σ μ ν
      + covDerivRiemann g ginv x μ ρ σ ν l
      + covDerivRiemann g ginv x ν ρ σ l μ = 0 := by
  have hpdR : ∀ a r s m p : Fin n,
      coordDeriv a (fun y => riemann g ginv y r s m p) x =
        coordDeriv a (fun y => coordDeriv m (fun z =>
          christoffel g ginv z r p s) y) x
        - coordDeriv a (fun y => coordDeriv p (fun z =>
          christoffel g ginv z r m s) y) x
        + ∑ c, (coordDeriv a (fun y => christoffel g
            ginv y r m c) x
          * christoffel g ginv x c p s
              + christoffel g ginv x r m c
                * coordDeriv a (fun y => christoffel
                    g ginv y c p s) x
              - coordDeriv a (fun y => christoffel g
                  ginv y r p c) x
                * christoffel g ginv x c m s
              - christoffel g ginv x r p c
                * coordDeriv a (fun y => christoffel
                    g ginv y c m s) x) :=
    coordDeriv_riemann g ginv hΓC2
  have halg := second_bianchi_of
    (fun k i j => christoffel g ginv x k i j)
    (fun a k i j => coordDeriv a (fun y =>
        christoffel g ginv y k i j) x)
    (fun a b k i j => coordDeriv a (fun y => coordDeriv b
      (fun z => christoffel g ginv z k i j) y) x)
    (fun k i j => christoffel_symm g ginv hgSymm k i j)
    (fun a b k i j => coordDeriv_comm a b (hΓC2 k i j))
    l ρ σ μ ν
  rw [covDerivRiemann, covDerivRiemann, covDerivRiemann]
  rw [hpdR, hpdR, hpdR]
  simpa only [riemann] using halg


/-! ## A. The contracted identity -/

/-- Differentiability of `riemann` from `C²` Christoffel symbols. -/
lemma differentiableAt_riemann {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => christoffel g ginv y k i j)
        x)
    (ρ σ μ ν : Fin n) :
    DifferentiableAt ℝ (fun y => riemann g ginv y ρ σ μ ν) x := by
  have hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => christoffel g ginv y k
      i j) x :=
    fun k i j => (hΓC2 k i j).differentiableAt two_ne_zero
  have hdΓD : ∀ a k i j,
      DifferentiableAt ℝ (fun y => coordDeriv a (fun z =>
          christoffel g ginv z k
        i j) y) x :=
    fun a k i j => (contDiffAt_one_pd (hΓC2 k i j) a).differentiableAt one_ne_zero
  unfold riemann
  exact ((hdΓD μ ρ ν σ).sub (hdΓD ν ρ μ σ)).add
    (DifferentiableAt.fun_sum fun l _ =>
      ((hΓD ρ μ l).mul (hΓD l ν σ)).sub ((hΓD ρ ν l).mul (hΓD l μ σ)))

/-- Differentiability of `ricciTensor` from `C²` Christoffel symbols. -/
lemma differentiableAt_ricciOf {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => christoffel g ginv y k i j)
        x)
    (σ ν : Fin n) :
    DifferentiableAt ℝ (fun y => ricciTensor g ginv y σ ν) x := by
  unfold ricciTensor
  exact DifferentiableAt.fun_sum fun ρ _ => differentiableAt_riemann g ginv hΓC2 ρ σ ρ ν

/-- Differentiability of `ricciScalar` from `C²` Christoffel symbols and
differentiable `ginv`. -/
lemma differentiableAt_scalarOf {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (hginvD : ∀ i j, DifferentiableAt ℝ (fun y => ginv y i j) x)
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => christoffel g ginv y k i j)
        x) :
    DifferentiableAt ℝ (ricciScalar g ginv) x := by
  unfold ricciScalar
  exact DifferentiableAt.fun_sum fun σ _ =>
    DifferentiableAt.fun_sum fun ν _ =>
      (hginvD σ ν).mul (differentiableAt_ricciOf g ginv hΓC2 σ ν)

/-- Contracting `ρ = μ` in `covDerivRiemann` yields `covDeriv2` of the Ricci tensor. -/
lemma sum_covDerivRiemann_ricci {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => christoffel g ginv y k i j)
        x)
    (m σ l : Fin n) :
    (∑ r, covDerivRiemann g ginv x m r σ r l) =
      covDeriv2 g ginv (ricciTensor g ginv) x m σ l := by
  simp only [covDerivRiemann, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hpd : (∑ r, coordDeriv m (fun y => riemann g ginv y r σ r l) x) =
      coordDeriv m (fun y => ricciTensor g ginv y σ l) x :=
    (coordDeriv_sum m (fun r y => riemann g ginv y r σ r l) x
      (fun r => slice_differentiableAt m
        (differentiableAt_riemann g ginv hΓC2 r σ r l))).symm
  have hcancel :
      (∑ r, ∑ a, christoffel g ginv x r m a * riemann g ginv x a σ r l) =
      (∑ r, ∑ a, christoffel g ginv x a m r *
        riemann g ginv x r σ a l) := by
    rw [Finset.sum_comm]
  have hsig :
      (∑ r, ∑ a, christoffel g ginv x a m σ * riemann g ginv x r a r l) =
      (∑ a, christoffel g ginv x a m σ * ricciTensor g ginv x a l) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.mul_sum]
    rfl
  have hl :
      (∑ r, ∑ a, christoffel g ginv x a m l * riemann g ginv x r σ r a) =
      (∑ a, christoffel g ginv x a m l * ricciTensor g ginv x σ a) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.mul_sum]
    rfl
  unfold covDeriv2
  rw [hpd, hcancel, hsig, hl]
  ring

/-- The coordinate derivative of the inverse metric in terms of the metric
derivative: `∂_a g^{ij} = -Γ^i_{ac} g^{cj} - Γ^j_{ac} g^{ic}`. -/
lemma coordDeriv_ginv {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (hgSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hInvL : ∀ᶠ y in 𝓝 x, ∀ i j, ∑ k, ginv y i k * g y k j = if i = j then 1 else 0)
    (hInvR : ∀ i j, ∑ k, g x i k * ginv x k j = if i = j then 1 else 0)
    (hginvSymm : ∀ i j, ginv x i j = ginv x j i)
    (hgD : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hginvD : ∀ i j, DifferentiableAt ℝ (fun y => ginv y i j) x)
    (a i j : Fin n) :
    coordDeriv a (fun y => ginv y i j) x =
      -(∑ c, christoffel g ginv x i a c * ginv x c j)
        - ∑ c, christoffel g ginv x j a c * ginv x i c := by
  have h := inv_metric_compat g ginv hgSymm hInvL hInvR hginvSymm hgD hginvD a i j
  unfold covDeriv2Up at h
  linarith

/-- The three contracted second Bianchi terms, with the inverse metric folded in,
sum to zero. -/
lemma sum_covDerivRiemann_second_bianchi {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (hgSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => christoffel g ginv y k i j)
        x)
    (l : Fin n) :
    (∑ m, ∑ σ, ginv x m σ * ∑ r, covDerivRiemann g ginv x m r σ r l)
    + (∑ m, ∑ σ, ginv x m σ * ∑ r, covDerivRiemann g ginv x r r σ l m)
    + (∑ m, ∑ σ, ginv x m σ * ∑ r, covDerivRiemann g ginv x l r σ m r) = 0 := by
  have hpt : ∀ m σ r : Fin n,
      covDerivRiemann g ginv x m r σ r l
        + covDerivRiemann g ginv x r r σ l m
        + covDerivRiemann g ginv x l r σ m r = 0 :=
    fun m σ r => second_bianchi g ginv hgSymm hΓC2 m r σ r l
  calc
    (∑ m, ∑ σ, ginv x m σ * ∑ r, covDerivRiemann g ginv x m r σ r l)
      + (∑ m, ∑ σ, ginv x m σ * ∑ r, covDerivRiemann g ginv x r r σ l m)
      + (∑ m, ∑ σ, ginv x m σ * ∑ r, covDerivRiemann g ginv x l r σ m r)
        = ∑ m, ∑ σ, ginv x m σ * ∑ r,
            (covDerivRiemann g ginv x m r σ r l
              + covDerivRiemann g ginv x r r σ l m
              + covDerivRiemann g ginv x l r σ m r) := by
          simp_rw [← Finset.sum_add_distrib, ← mul_add, ← Finset.sum_add_distrib]
    _ = 0 := by
          apply Finset.sum_eq_zero
          intro m _
          apply Finset.sum_eq_zero
          intro σ _
          rw [Finset.sum_eq_zero (fun r _ => hpt m σ r), mul_zero]

/-- Contracting the first second-Bianchi term with the inverse metric gives the
covariant divergence of the Ricci tensor. -/
lemma sum_ginv_covDerivRiemann_ricci {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => christoffel g ginv y k i j)
        x)
    (l : Fin n) :
    (∑ m, ∑ σ, ginv x m σ * ∑ r, covDerivRiemann g ginv x m r σ r l) =
    covDiv2 g ginv (ricciTensor g ginv) x l := by
  unfold covDiv2
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro σ _
  rw [sum_covDerivRiemann_ricci g ginv hΓC2 m σ l]

/-- Contracting the third second-Bianchi term gives minus the coordinate derivative
of the Ricci scalar. -/
lemma sum_ginv_covDerivRiemann_scalar {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (hginvSymm : ∀ᶠ y in 𝓝 x, ∀ i j, ginv y i j = ginv y j i)
    (hginvD : ∀ i j, DifferentiableAt ℝ (fun y => ginv y i j) x)
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => christoffel g ginv y k i j)
        x)
    (hInvUp : ∀ a i j, coordDeriv a (fun y => ginv y i j) x =
      -(∑ c, christoffel g ginv x i a c * ginv x c j)
        - ∑ c, christoffel g ginv x j a c * ginv x i c)
    (l : Fin n) :
    (∑ m, ∑ σ, ginv x m σ * ∑ r, covDerivRiemann g ginv x l r σ m r) =
    -coordDeriv l (ricciScalar g ginv) x := by
  have hRicD : ∀ σ ν,
      DifferentiableAt ℝ (fun y => ricciTensor g ginv y σ ν) x :=
    fun σ ν => differentiableAt_ricciOf g ginv hΓC2 σ ν
  have hpdS : coordDeriv l (ricciScalar g ginv) x =
      ∑ m, ∑ σ, (coordDeriv l (fun y => ginv y m σ) x
        * ricciTensor g ginv x m σ
        + ginv x m σ
          * coordDeriv l (fun y => ricciTensor g ginv y m σ)
          x) := by
    unfold ricciScalar
    rw [coordDeriv_sum l
      (fun m y => ∑ σ, ginv y m σ * ricciTensor g ginv y m σ) x
      (fun m => slice_differentiableAt l
        (DifferentiableAt.fun_sum fun σ _ => (hginvD m σ).fun_mul (hRicD m σ)))]
    apply Finset.sum_congr rfl
    intro m _
    rw [coordDeriv_sum l
      (fun σ y => ginv y m σ * ricciTensor g ginv y m σ) x
      (fun σ => slice_differentiableAt l ((hginvD m σ).fun_mul (hRicD m σ)))]
    apply Finset.sum_congr rfl
    intro σ _
    exact coordDeriv_mul l x (slice_differentiableAt l (hginvD m σ))
      (slice_differentiableAt l (hRicD m σ))
  have hric_neg : ∀ m σ,
      (∑ r, covDerivRiemann g ginv x l r σ m r) =
        -covDeriv2 g ginv (ricciTensor g ginv) x l σ m := by
    intro m σ
    have hskew_cov : ∀ r, covDerivRiemann g ginv x l r σ m r =
        -covDerivRiemann g ginv x l r σ r m := by
      intro r
      have hpd_skew : coordDeriv l (fun y => riemann g ginv y r σ m r) x =
          -coordDeriv l (fun y => riemann g ginv y r σ r m) x := by
        rw [coordDeriv_congr l x (fun y => riemann_skew_last g ginv y r σ m r),
          coordDeriv_neg]
      unfold covDerivRiemann
      rw [hpd_skew]
      have h1 : ∀ a, riemann g ginv x a σ m r = -riemann g ginv x a σ r m :=
        fun a => riemann_skew_last g ginv x a σ m r
      have h2 : ∀ a, riemann g ginv x r a m r = -riemann g ginv x r a r m :=
        fun a => riemann_skew_last g ginv x r a m r
      have h3 : ∀ a, riemann g ginv x r σ a r = -riemann g ginv x r σ r a :=
        fun a => riemann_skew_last g ginv x r σ a r
      have h4 : ∀ a, riemann g ginv x r σ m a = -riemann g ginv x r σ a m :=
        fun a => riemann_skew_last g ginv x r σ m a
      simp_rw [h1, h2, h3, h4, mul_neg, Finset.sum_neg_distrib]
      ring
    simp_rw [hskew_cov, Finset.sum_neg_distrib, sum_covDerivRiemann_ricci g ginv hΓC2 l σ m]
  simp_rw [hric_neg, mul_neg, Finset.sum_neg_distrib]
  rw [hpdS]
  congr 1
  have hginv0 : ∀ a b, ginv x a b = ginv x b a := hginvSymm.self_of_nhds
  have hmain :
      (∑ m, ∑ σ, ginv x m σ * covDeriv2 g ginv (ricciTensor g ginv) x l σ m) =
      (∑ m, ∑ σ, (coordDeriv l (fun y => ginv y m σ) x
        * ricciTensor g ginv x σ m
        + ginv x m σ
          * coordDeriv l (fun y => ricciTensor g ginv y σ m)
          x)) := by
    simp only [covDeriv2, mul_sub, Finset.sum_sub_distrib, hInvUp]
    have hA :
        (∑ m, ∑ σ, ginv x m σ * ∑ a, christoffel g ginv x a l σ
          * ricciTensor g ginv x a m) =
        (∑ m, ∑ σ, (∑ c, christoffel g ginv x σ l c * ginv x m c)
          * ricciTensor g ginv x σ m) := by
      apply Finset.sum_congr rfl
      intro m _
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro c _
      ring
    have hB :
        (∑ m, ∑ σ, ginv x m σ * ∑ a, christoffel g ginv x a l m
          * ricciTensor g ginv x σ a) =
        (∑ m, ∑ σ, (∑ c, christoffel g ginv x m l c * ginv x c σ)
          * ricciTensor g ginv x σ m) := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro c _
      rw [hginv0 c σ]
      ring
    have hsplit :
        (∑ m, ∑ σ, ((-(∑ c, christoffel g ginv x m l c * ginv x c σ)
          - ∑ c, christoffel g ginv x σ l c * ginv x m c)
            * ricciTensor g ginv x σ m
          + ginv x m σ
            * coordDeriv l (fun y => ricciTensor g ginv y σ
            m) x)) =
        (∑ m, ∑ σ, ginv x m σ
          * coordDeriv l (fun y => ricciTensor g ginv y σ m)
          x)
          - (∑ m, ∑ σ, (∑ c, christoffel g ginv x σ l c * ginv x m c)
            * ricciTensor g ginv x σ m)
          - (∑ m, ∑ σ, (∑ c, christoffel g ginv x m l c * ginv x c σ)
            * ricciTensor g ginv x σ m) := by
      simp_rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro σ _
      ring
    rw [hsplit, ← hA, ← hB]
  rw [hmain]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro σ _
  have hpd_g_sym : coordDeriv l (fun y => ginv y σ m) x =
      coordDeriv l (fun y => ginv y m σ) x :=
    coordDeriv_congr_nhds l x (hginvSymm.mono fun y hy => hy σ m)
  rw [hpd_g_sym, hginv0 σ m]

/-- A double contraction of the Riemann tensor with the inverse metric is the Ricci
contraction with one inverse metric, near `x`. -/
lemma sum_ginv_riemann_ricci {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (hgSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hginvSymm : ∀ᶠ y in 𝓝 x, ∀ i j, ginv y i j = ginv y j i)
    (hInvL : ∀ᶠ y in 𝓝 x, ∀ i j, ∑ k, ginv y i k * g y k j = if i = j then 1 else 0)
    (hInvR : ∀ᶠ y in 𝓝 x, ∀ i j, ∑ k, g y i k * ginv y k j = if i = j then 1 else 0)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x)
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => christoffel g ginv y k i j)
        x) :
    ∀ r a : Fin n,
    (fun y => ∑ m, ∑ σ, ginv y m σ * riemann g ginv y r σ a m) =ᶠ[𝓝 x]
    fun y => ∑ m, ginv y r m * ricciTensor g ginv y m a := by
  intro r a
  have hS : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ∀ i j, g z i j = g z j i :=
    eventually_eventually_nhds.mpr hgSymm
  have hI : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ∀ m j,
      ∑ k, ginv z k m * g z k j = if m = j then 1 else 0 := by
    have h0 : ∀ᶠ y in 𝓝 x, ∀ m j, ∑ k, ginv y k m * g y k j = if m = j then 1 else 0 := by
      filter_upwards [hginvSymm, hInvL] with y hyS hyL m j
      simpa [hyS] using hyL m j
    exact eventually_eventually_nhds.mpr h0
  have hC2_ev : ∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) y := by
    have hall : ∀ i j : Fin n, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (fun z => g z i j) y := by
      intro i j
      obtain ⟨u, hu, h'u⟩ := (hgC2 i j).contDiffOn (m := 2) le_rfl (by simp)
      rcases mem_nhds_iff.1 hu with ⟨v, vu, v_open, xv⟩
      filter_upwards [v_open.mem_nhds xv] with y hy
      exact (h'u.mono vu y hy).contDiffAt (v_open.mem_nhds hy)
    exact eventually_all.mpr fun i => eventually_all.mpr fun j => hall i j
  have hΓD_ev : ∀ᶠ y in 𝓝 x, ∀ k i j,
      DifferentiableAt ℝ (fun z => christoffel g ginv z k i j) y :=
    eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_differentiableAt_of_contDiffAt_two (hΓC2 k i j)
  filter_upwards [hS, hI, hInvL, hInvR, hginvSymm, hC2_ev, hΓD_ev] with
    y hyS hyI hyL _hyR _hyGS hyC2 hyΓD
  have hskew1 : ∀ α σ m,
      (∑ β, g y α β * riemann g ginv y β σ a m) =
      -(∑ β, g y σ β * riemann g ginv y β α a m) := by
    intro α σ m
    have h := riemann_lower_skew_first g ginv hyS hyI hyC2 hyΓD α σ a m
    linarith
  calc
    ∑ m, ∑ σ, ginv y m σ * riemann g ginv y r σ a m
        = ∑ m, ∑ σ, ginv y m σ *
            ∑ β, (if r = β then 1 else 0) * riemann g ginv y β σ a m := by
          simp
    _ = ∑ m, ∑ σ, ginv y m σ *
            ∑ α, ginv y r α * (∑ β, g y α β * riemann g ginv y β σ a m) := by
          apply Finset.sum_congr rfl
          intro m _
          apply Finset.sum_congr rfl
          intro σ _
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro β _
          have hfac : (∑ α, ginv y r α * (g y α β * riemann g ginv y β σ a m)) =
              (∑ α, ginv y r α * g y α β) * riemann g ginv y β σ a m := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro α _
            ring
          rw [hfac, hyL r β]
    _ = ∑ m, ∑ σ, ginv y m σ *
            ∑ α, ginv y r α * (-(∑ β, g y σ β * riemann g ginv y β α a m)) := by
          apply Finset.sum_congr rfl
          intro m _
          apply Finset.sum_congr rfl
          intro σ _
          congr 1
          apply Finset.sum_congr rfl
          intro α _
          rw [hskew1 α σ m]
    _ = ∑ α, ginv y r α * ∑ m, (-riemann g ginv y m α a m) := by
          have h1 :
              (∑ m, ∑ σ, ginv y m σ *
                ∑ α, ginv y r α * (-(∑ β, g y σ β * riemann g ginv y β α a m))) =
              ∑ α, ginv y r α * ∑ m, ∑ β,
                -(∑ σ, ginv y m σ * g y σ β) * riemann g ginv y β α a m := by
            have hexp : ∀ m σ α,
                ginv y m σ * (ginv y r α * (-(∑ β, g y σ β * riemann g ginv y β α a m))) =
                ∑ β, -(ginv y r α * (ginv y m σ * g y σ β * riemann g ginv y β α a m)) := by
              intro m σ α
              rw [mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro β _
              ring
            conv_lhs =>
              arg 2; ext m; arg 2; ext σ
              rw [Finset.mul_sum]
            simp_rw [hexp]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro α _
            rw [Finset.sum_comm]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m _
            rw [Finset.sum_comm, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro β _
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro σ _
            ring
          rw [h1]
          apply Finset.sum_congr rfl
          intro α _
          congr 1
          apply Finset.sum_congr rfl
          intro m _
          simp_rw [hyL m]
          simp
    _ = ∑ m, ginv y r m * ricciTensor g ginv y m a := by
          apply Finset.sum_congr rfl
          intro α _
          congr 1
          unfold ricciTensor
          apply Finset.sum_congr rfl
          intro m _
          rw [riemann_skew_last g ginv y m α a m]
          ring

/-- Contracting the second second-Bianchi term with the inverse metric gives the
covariant divergence of the Ricci tensor. -/
lemma sum_ginv_covDerivRiemann_ricci_div {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (hginvSymm : ∀ᶠ y in 𝓝 x, ∀ i j, ginv y i j = ginv y j i)
    (hginvD : ∀ i j, DifferentiableAt ℝ (fun y => ginv y i j) x)
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => christoffel g ginv y k i j)
        x)
    (hRcontract_nhds : ∀ r a : Fin n,
      (fun y => ∑ m, ∑ σ, ginv y m σ * riemann g ginv y r σ a m) =ᶠ[𝓝 x]
        fun y => ∑ m, ginv y r m * ricciTensor g ginv y m a)
    (hInvUp : ∀ a i j, coordDeriv a (fun y => ginv y i j) x =
      -(∑ c, christoffel g ginv x i a c * ginv x c j)
        - ∑ c, christoffel g ginv x j a c * ginv x i c)
    (l : Fin n) :
    (∑ m, ∑ σ, ginv x m σ * ∑ r, covDerivRiemann g ginv x r r σ l m) =
    covDiv2 g ginv (ricciTensor g ginv) x l := by
  have hRD : ∀ ρ σ μ ν, DifferentiableAt ℝ (fun y => riemann g ginv y ρ σ μ ν) x :=
    fun ρ σ μ ν => differentiableAt_riemann g ginv hΓC2 ρ σ μ ν
  have hRicD : ∀ σ ν,
      DifferentiableAt ℝ (fun y => ricciTensor g ginv y σ ν) x :=
    fun σ ν => differentiableAt_ricciOf g ginv hΓC2 σ ν
  have hginv0 : ∀ a b, ginv x a b = ginv x b a := hginvSymm.self_of_nhds
  have hstep : ∀ r,
      (∑ m, ∑ σ, ginv x m σ * covDerivRiemann g ginv x r r σ l m) =
        coordDeriv r
          (fun y => ∑ m, ∑ σ, ginv y m σ * riemann g ginv y r σ l m) x
        + ∑ a, christoffel g ginv x r r a *
            (∑ m, ∑ σ, ginv x m σ * riemann g ginv x a σ l m)
        - ∑ a, christoffel g ginv x a r l *
            (∑ m, ∑ σ, ginv x m σ * riemann g ginv x r σ a m) := by
    intro r
    have hpd_lhs :
        coordDeriv r (fun y => ∑ m, ∑ σ, ginv y m σ
          * riemann g ginv y r σ l m) x =
          ∑ m, ∑ σ, (coordDeriv r (fun y => ginv y m σ) x
            * riemann g ginv x r σ l m
            + ginv x m σ
              * coordDeriv r (fun y => riemann g ginv y r σ l m) x) := by
      rw [coordDeriv_sum r
        (fun m y => ∑ σ, ginv y m σ * riemann g ginv y r σ l m) x
        (fun m => slice_differentiableAt r
          (DifferentiableAt.fun_sum fun σ _ => (hginvD m σ).fun_mul (hRD r σ l m)))]
      apply Finset.sum_congr rfl
      intro m _
      rw [coordDeriv_sum r
        (fun σ y => ginv y m σ * riemann g ginv y r σ l m) x
        (fun σ => slice_differentiableAt r ((hginvD m σ).fun_mul (hRD r σ l m)))]
      apply Finset.sum_congr rfl
      intro σ _
      exact coordDeriv_mul r x (slice_differentiableAt r (hginvD m σ))
        (slice_differentiableAt r (hRD r σ l m))
    have hsplit :
        (∑ m, ∑ σ, ((coordDeriv r (fun y => ginv y m σ) x)
          * riemann g ginv x r σ l m
          + ginv x m σ * coordDeriv r (fun y => riemann g ginv y r σ l m) x)) =
        (∑ m, ∑ σ, ginv x m σ
          * coordDeriv r (fun y => riemann g ginv y r σ l m) x)
          - (∑ m, ∑ σ, (∑ c, christoffel g ginv x σ r c * ginv x m c) *
              riemann g ginv x r σ l m)
          - (∑ m, ∑ σ, (∑ c, christoffel g ginv x m r c * ginv x c σ) *
              riemann g ginv x r σ l m) := by
      simp_rw [hInvUp]
      have heach : ∀ m σ,
          (-(∑ c, christoffel g ginv x m r c * ginv x c σ)
            - ∑ c, christoffel g ginv x σ r c * ginv x m c) * riemann g
                ginv x r σ l m
            + ginv x m σ * coordDeriv r (fun y => riemann g ginv y r σ l m) x =
          ginv x m σ * coordDeriv r (fun y => riemann g ginv y r σ l m) x
            - (∑ c, christoffel g ginv x σ r c * ginv x m c) * riemann g
                ginv x r σ l m
            - (∑ c, christoffel g ginv x m r c * ginv x c σ) * riemann g
                ginv x r σ l m := by
        intro m σ; ring
      have hstep_sum :
          (∑ m, ∑ σ,
            ((-(∑ c, christoffel g ginv x m r c * ginv x c σ)
              - ∑ c, christoffel g ginv x σ r c * ginv x m c) * riemann g
                  ginv x r σ l m
              + ginv x m σ
                * coordDeriv r (fun y => riemann g ginv y r σ l m) x)) =
          ∑ m, ∑ σ,
            (ginv x m σ * coordDeriv r (fun y => riemann g ginv y r σ l m) x
              - (∑ c, christoffel g ginv x σ r c * ginv x m c) * riemann
                  g ginv x r σ l m
              - (∑ c, christoffel g ginv x m r c * ginv x c σ) * riemann
                  g ginv x r σ l m) := by
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro σ _
        exact heach m σ
      rw [hstep_sum]
      simp_rw [Finset.sum_sub_distrib]
    rw [hpd_lhs, hsplit]
    simp only [covDerivRiemann, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hA :
        (∑ m, ∑ σ, ginv x m σ * ∑ a, christoffel g ginv x r r a * riemann
            g ginv x a σ l m) =
        (∑ a, christoffel g ginv x r r a * ∑ m, ∑ σ, ginv x m σ * riemann
            g ginv x a σ l m) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro σ _
      ring
    have hB :
        (∑ m, ∑ σ, ginv x m σ * ∑ a, christoffel g ginv x a r l * riemann
            g ginv x r σ a m) =
        (∑ a, christoffel g ginv x a r l * ∑ m, ∑ σ, ginv x m σ * riemann
            g ginv x r σ a m) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro σ _
      ring
    have hC :
        (∑ m, ∑ σ, ginv x m σ * ∑ a, christoffel g ginv x a r σ * riemann
            g ginv x r a l m) =
        (∑ m, ∑ σ, (∑ c, christoffel g ginv x σ r c * ginv x m c) *
          riemann g ginv x r σ l m) := by
      apply Finset.sum_congr rfl
      intro m _
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro c _
      rw [hginv0 m c]
      ring
    have hD :
        (∑ m, ∑ σ, ginv x m σ * ∑ a, christoffel g ginv x a r m * riemann
            g ginv x r σ l a) =
        (∑ m, ∑ σ, (∑ c, christoffel g ginv x m r c * ginv x c σ) *
          riemann g ginv x r σ l m) := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro c _
      rw [hginv0 c σ]
      ring
    rw [hA, hB, hC, hD]
    ring
  have hreord :
      (∑ m, ∑ σ, ginv x m σ * ∑ r, covDerivRiemann g ginv x r r σ l m) =
      ∑ r, ∑ m, ∑ σ, ginv x m σ * covDerivRiemann g ginv x r r σ l m := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
  rw [hreord]
  simp_rw [hstep]
  have hstep2 : ∀ r,
      coordDeriv r (fun y => ∑ m, ∑ σ, ginv y m σ * riemann g ginv y r σ l m) x
        + (∑ a, christoffel g ginv x r r a *
            ∑ m, ∑ σ, ginv x m σ * riemann g ginv x a σ l m)
        - (∑ a, christoffel g ginv x a r l *
            ∑ m, ∑ σ, ginv x m σ * riemann g ginv x r σ a m) =
      ∑ m, ginv x r m * covDeriv2 g ginv (ricciTensor g ginv) x r m l := by
    intro r
    rw [coordDeriv_congr_nhds r x (hRcontract_nhds r l)]
    simp_rw [(hRcontract_nhds _ l).self_of_nhds, (hRcontract_nhds r _).self_of_nhds]
    rw [coordDeriv_sum r
      (fun m y => ginv y r m * ricciTensor g ginv y m l) x
      (fun m => slice_differentiableAt r ((hginvD r m).fun_mul (hRicD m l)))]
    have hpm : ∀ m, coordDeriv r (fun y => ginv y r m
      * ricciTensor g ginv y m l) x =
        coordDeriv r (fun y => ginv y r m) x
          * ricciTensor g ginv x m l
          + ginv x r m
            * coordDeriv r (fun y => ricciTensor g ginv y m
            l) x :=
      fun m => coordDeriv_mul r x (slice_differentiableAt r (hginvD r m))
        (slice_differentiableAt r (hRicD m l))
    simp_rw [hpm, hInvUp]
    simp only [covDeriv2, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hX :
        (∑ a, christoffel g ginv x r r a * ∑ m, ginv x a m
          * ricciTensor g ginv x m l) =
        (∑ m, (∑ c, christoffel g ginv x r r c * ginv x c m)
          * ricciTensor g ginv x m l) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      ring
    have hY :
        (∑ m, ginv x r m * ∑ a, christoffel g ginv x a r m
          * ricciTensor g ginv x a l) =
        (∑ m, (∑ c, christoffel g ginv x m r c * ginv x r c)
          * ricciTensor g ginv x m l) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro c _
      ring
    have hZ :
        (∑ a, christoffel g ginv x a r l * ∑ m, ginv x r m
          * ricciTensor g ginv x m a) =
        (∑ m, ginv x r m * ∑ a, christoffel g ginv x a r l
          * ricciTensor g ginv x m a) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro a _
      ring
    have hsplit :
        (∑ m, (-(∑ c, christoffel g ginv x r r c * ginv x c m)
          - ∑ c, christoffel g ginv x m r c * ginv x r c)
            * ricciTensor g ginv x m l) =
        -(∑ m, (∑ c, christoffel g ginv x r r c * ginv x c m)
          * ricciTensor g ginv x m l)
          - (∑ m, (∑ c, christoffel g ginv x m r c * ginv x r c)
            * ricciTensor g ginv x m l) := by
      have hm : ∀ m,
          (-(∑ c, christoffel g ginv x r r c * ginv x c m)
            - ∑ c, christoffel g ginv x m r c * ginv x r c)
              * ricciTensor g ginv x m l =
          -((∑ c, christoffel g ginv x r r c * ginv x c m)
            * ricciTensor g ginv x m l)
            - (∑ c, christoffel g ginv x m r c * ginv x r c)
              * ricciTensor g ginv x m l := by
        intro m; ring
      simp_rw [hm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [hsplit, hX, hY, hZ]
    ring
  simp_rw [hstep2]
  rfl

/-- **General Contracted Bianchi Identity**:
`∇^μ Ric_{μl} = (1/2) ∂_l S` in arbitrary dimension `n`. -/
lemma contracted_bianchi {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (hgSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hginvSymm : ∀ᶠ y in 𝓝 x, ∀ i j, ginv y i j = ginv y j i)
    (hInvL : ∀ᶠ y in 𝓝 x, ∀ i j, ∑ k, ginv y i k * g y k j = if i = j then 1 else 0)
    (hInvR : ∀ᶠ y in 𝓝 x, ∀ i j, ∑ k, g y i k * ginv y k j = if i = j then 1 else 0)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x)
    (hginvD : ∀ i j, DifferentiableAt ℝ (fun y => ginv y i j) x)
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => christoffel g ginv y k i j)
        x)
    (l : Fin n) :
    covDiv2 g ginv (ricciTensor g ginv) x l = (1 / 2)
      * coordDeriv l (ricciScalar g ginv) x := by
  have hgD : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x :=
    fun i j => (hgC2 i j).differentiableAt two_ne_zero
  have hInvUp : ∀ a i j, coordDeriv a (fun y => ginv y i j) x =
      -(∑ c, christoffel g ginv x i a c * ginv x c j)
        - ∑ c, christoffel g ginv x j a c * ginv x i c :=
    fun a i j => coordDeriv_ginv g ginv hgSymm hInvL (hInvR.self_of_nhds)
      (hginvSymm.self_of_nhds) hgD hginvD a i j
  have hBsum := sum_covDerivRiemann_second_bianchi g ginv hgSymm hΓC2 l
  have hT1 := sum_ginv_covDerivRiemann_ricci g ginv hΓC2 l
  have hT3 := sum_ginv_covDerivRiemann_scalar g ginv hginvSymm hginvD hΓC2 hInvUp l
  have hT2 := sum_ginv_covDerivRiemann_ricci_div g ginv hginvSymm hginvD hΓC2
    (sum_ginv_riemann_ricci g ginv hgSymm hginvSymm hInvL hInvR hgC2 hΓC2) hInvUp l
  rw [hT1, hT2, hT3] at hBsum
  linarith
/-- **General Einstein tensor conservation**: `∇^μ G_{μl} = 0` in arbitrary
dimension `n`, proved from the contracted Bianchi identity and metric
compatibility. -/
lemma covDiv_einstein_eq_zero {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (hgSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hginvSymm : ∀ᶠ y in 𝓝 x, ∀ i j, ginv y i j = ginv y j i)
    (hInvL : ∀ᶠ y in 𝓝 x, ∀ i j, ∑ k, ginv y i k * g y k j = if i = j then 1 else 0)
    (hInvR : ∀ᶠ y in 𝓝 x, ∀ i j, ∑ k, g y i k * ginv y k j = if i = j then 1 else 0)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x)
    (hginvD : ∀ i j, DifferentiableAt ℝ (fun y => ginv y i j) x)
    (hΓC2 : ∀ k i j, ContDiffAt ℝ 2 (fun y => christoffel g ginv y k i j)
        x)
    (l : Fin n) :
    covDiv2 g ginv (einsteinTensor g ginv) x l = 0 := by
  have hgD : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x :=
    fun i j => (hgC2 i j).differentiableAt two_ne_zero
  have hRicD : ∀ σ ν,
      DifferentiableAt ℝ (fun y => ricciTensor g ginv y σ ν) x :=
    fun σ ν => differentiableAt_ricciOf g ginv hΓC2 σ ν
  have hSD : DifferentiableAt ℝ (ricciScalar g ginv) x :=
    differentiableAt_scalarOf g ginv hginvD hΓC2
  have hInvAt : ∀ m j, ∑ a, ginv x a m * g x a j = if m = j then 1 else 0 := by
    intro m j
    simpa [hginvSymm.self_of_nhds] using hInvL.self_of_nhds m j
  have hcd : ∀ μ ν,
      covDeriv2 g ginv (einsteinTensor g ginv) x μ ν l =
        covDeriv2 g ginv (ricciTensor g ginv) x μ ν l
          - (1 / 2) * coordDeriv μ (ricciScalar g ginv) x
            * g x ν l := by
    intro μ ν
    unfold covDeriv2 einsteinTensor
    have hsub := coordDeriv_sub μ x (slice_differentiableAt μ (hRicD ν l))
      (slice_differentiableAt μ ((hSD.const_mul (1 / 2 : ℝ)).fun_mul (hgD ν l)))
    have hmul := coordDeriv_mul μ x
      (slice_differentiableAt μ (hSD.const_mul (1 / 2 : ℝ)))
      (slice_differentiableAt μ (hgD ν l))
    have hcmul : coordDeriv μ
        (fun y => (1 / 2 : ℝ) * ricciScalar g ginv y) x
        = (1 / 2) * coordDeriv μ
            (ricciScalar g ginv) x :=
      coordDeriv_const_mul μ (1 / 2 : ℝ) x
    have hmc := metric_compat g ginv hgSymm hInvAt μ ν l
    unfold covDeriv2 at hmc
    rw [hsub, hmul, hcmul]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 :
        (∑ a, christoffel g ginv x a μ ν * ((1 / 2) * ricciScalar g ginv x
          * g x a l)) =
        (1 / 2) * ricciScalar g ginv x * ∑ a, christoffel g ginv x a μ ν
          * g x a l := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    have h2 :
        (∑ a, christoffel g ginv x a μ l * ((1 / 2) * ricciScalar g ginv x
          * g x ν a)) =
        (1 / 2) * ricciScalar g ginv x * ∑ a, christoffel g ginv x a μ l
          * g x ν a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [h1, h2]
    linear_combination -((1 / 2) * ricciScalar g ginv x) * hmc
  have hdiv :
      covDiv2 g ginv (einsteinTensor g ginv) x l =
        covDiv2 g ginv (ricciTensor g ginv) x l
          - (1 / 2)
            * coordDeriv l (ricciScalar g ginv) x := by
    unfold covDiv2
    simp_rw [hcd, mul_sub, Finset.sum_sub_distrib]
    congr 1
    calc
      ∑ μ, ∑ ν, ginv x μ ν * ((1 / 2)
        * coordDeriv μ (ricciScalar g ginv) x * g x ν l)
          = ∑ μ, (1 / 2)
            * coordDeriv μ (ricciScalar g ginv) x
            * (∑ ν, ginv x μ ν * g x ν l) := by
            apply Finset.sum_congr rfl
            intro μ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ν _
            ring
      _ = (1 / 2) * coordDeriv l
            (ricciScalar g ginv) x := by
            simp_rw [hInvL.self_of_nhds]
            simp
  rw [hdiv, contracted_bianchi g ginv hgSymm hginvSymm hInvL hInvR hgC2 hginvD hΓC2 l]
  ring




/-! ## Smoothness of the chart geometry

The field equations give the stress-energy tensor as `(G + Λg)/κ`, so the theorem
needs the Einstein tensor to be differentiable and the divergence to be linear.
Both follow from the `C⁴` metric and inverse metric of `IsChartGeometry`. -/

/-- The Christoffel symbols of a `C⁴` chart geometry are `C²`. -/
lemma contDiffAt_christoffel {n : ℕ} {U : Set (Fin n → ℝ)} {g ginv : (Fin n → ℝ) → Tensor2 n}
    {x : Fin n → ℝ} (hU : IsChartGeometry U g ginv) (hx : x ∈ U) (k i j : Fin n) :
    ContDiffAt ℝ 2 (fun y => christoffel g ginv y k i j) x := by
  have hg : ∀ a b : Fin n, ContDiffAt ℝ 4 (fun y => g y a b) x :=
    fun a b => (hU.smooth a b).contDiffAt (hU.isOpen.mem_nhds hx)
  have hgi : ∀ a b : Fin n, ContDiffAt ℝ 4 (fun y => ginv y a b) x :=
    fun a b => (hU.smooth_inv a b).contDiffAt (hU.isOpen.mem_nhds hx)
  have hd : ∀ (a b : Fin n) (μ : Fin n),
      ContDiffAt ℝ 2 (coordDeriv μ (fun y => g y a b)) x :=
    fun a b μ => contDiffAt_coordDeriv μ ((hg a b).of_le (by norm_num))
  have hterm : ∀ l : Fin n, ContDiffAt ℝ 2
      (fun y => ginv y k l *
        (coordDeriv i (fun z => g z j l) y + coordDeriv j (fun z => g z i l) y
          - coordDeriv l (fun z => g z i j) y)) x := fun l =>
    ((hgi k l).of_le (by norm_num)).mul (((hd j l i).add (hd i l j)).sub (hd i j l))
  simp only [christoffel]
  exact (contDiffAt_const (c := (1 / 2 : ℝ))).mul (ContDiffAt.sum fun l _ => hterm l)

/-- The prescribed inverse of a symmetric chart geometry is symmetric. -/
lemma ginv_symm_at {n : ℕ} {U : Set (Fin n → ℝ)} {g ginv : (Fin n → ℝ) → Tensor2 n}
    (hU : IsChartGeometry U g ginv) {y : Fin n → ℝ} (hy : y ∈ U) (i q : Fin n) :
    ginv y i q = ginv y q i := by
  have hsym : Matrix.transpose (g y) = g y := by
    ext a b
    simpa [Matrix.transpose_apply] using hU.symm y hy b a
  have ht : Matrix.transpose ((g y)⁻¹) = (g y)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsym]
  have h := congrFun (congrFun ht i) q
  simp only [Matrix.transpose_apply] at h
  rw [hU.inverse y hy]
  exact h.symm

/-! ## Linearity of the divergence -/

/-- The covariant derivative of a `(0, 2)` tensor is linear in the tensor. -/
lemma covDeriv2_scale_add {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (c d : ℝ) {A B : (Fin n → ℝ) → Tensor2 n}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hB : ∀ i j, DifferentiableAt ℝ (fun y => B y i j) x) (l i j : Fin n) :
    covDeriv2 g ginv (fun y => Matrix.of fun a b => c * A y a b + d * B y a b) x l i j
      = c * covDeriv2 g ginv A x l i j + d * covDeriv2 g ginv B x l i j := by
  have hcomp : ∀ (y : Fin n → ℝ) (i j : Fin n),
      (Matrix.of fun a b => c * A y a b + d * B y a b) i j = c * A y i j + d * B y i j := by
    intro y i j
    rw [Matrix.of_apply]
  have hderiv : coordDeriv l (fun y => (Matrix.of fun a b =>
        c * A y a b + d * B y a b) i j) x
      = c * coordDeriv l (fun y => A y i j) x + d * coordDeriv l (fun y => B y i j) x := by
    have h1 : DifferentiableAt ℝ (fun y => c * A y i j) x :=
      (differentiableAt_const c).mul (hA i j)
    have h2 : DifferentiableAt ℝ (fun y => d * B y i j) x :=
      (differentiableAt_const d).mul (hB i j)
    have he : (fun y => (Matrix.of fun a b => c * A y a b + d * B y a b) i j)
        = fun y => c * A y i j + d * B y i j :=
      funext fun y => hcomp y i j
    rw [he, coordDeriv_add l x (slice_differentiableAt l h1) (slice_differentiableAt l h2),
      coordDeriv_const_mul, coordDeriv_const_mul]
  have hs : ∀ (F E : Fin n → ℝ),
      (∑ a, christoffel g ginv x a l i * (c * F a + d * E a))
        = c * ∑ a, christoffel g ginv x a l i * F a
          + d * ∑ a, christoffel g ginv x a l i * E a := by
    intro F E
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hs' : ∀ (F E : Fin n → ℝ),
      (∑ a, christoffel g ginv x a l j * (c * F a + d * E a))
        = c * ∑ a, christoffel g ginv x a l j * F a
          + d * ∑ a, christoffel g ginv x a l j * E a := by
    intro F E
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [covDeriv2, hderiv, hcomp x]
  rw [hs (fun a => A x a j) (fun a => B x a j),
    hs' (fun a => A x i a) (fun a => B x i a)]
  ring

/-- The covariant divergence of a `(0, 2)` tensor is linear in the tensor. -/
lemma covDiv2_scale_add {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    (c d : ℝ) {A B : (Fin n → ℝ) → Tensor2 n}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hB : ∀ i j, DifferentiableAt ℝ (fun y => B y i j) x) (j : Fin n) :
    covDiv2 g ginv (fun y => Matrix.of fun a b => c * A y a b + d * B y a b) x j
      = c * covDiv2 g ginv A x j + d * covDiv2 g ginv B x j := by
  simp only [covDiv2]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [covDeriv2_scale_add g ginv c d hA hB μ ν j]
  ring

/-- The covariant divergence only sees the values of the tensor near the point. -/
lemma covDiv2_congr_nhds {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) {x : Fin n → ℝ}
    {T T' : (Fin n → ℝ) → Tensor2 n}
    (h : ∀ i j : Fin n, (fun y => T y i j) =ᶠ[𝓝 x] fun y => T' y i j) (j : Fin n) :
    covDiv2 g ginv T x j = covDiv2 g ginv T' x j := by
  simp only [covDiv2]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  have hd : coordDeriv μ (fun y => T y ν j) x = coordDeriv μ (fun y => T' y ν j) x :=
    coordDeriv_congr_nhds μ x (h ν j)
  have h1 : ∀ a : Fin n, T x a j = T' x a j := fun a => (h a j).self_of_nhds
  have h2 : ∀ a : Fin n, T x ν a = T' x ν a := fun a => (h ν a).self_of_nhds
  simp only [covDeriv2, hd, h1, h2]

/-! ## Conservation of the stress-energy tensor -/

/-- **Conservation of the stress-energy tensor.** On a chart carrying a symmetric
`C⁴` metric with its inverse, if the field equations `G + Λg = κT` hold everywhere
with `κ ≠ 0`, then the covariant divergence of `T` vanishes everywhere. -/
theorem stress_energy_divergence_free_chart
    (g ginv T : (Fin 4 → ℝ) → Tensor2 4) (U : Set (Fin 4 → ℝ)) (Λ κ : ℝ)
    (hU : IsChartGeometry U g ginv) (hκ : κ ≠ 0)
    (hE : FieldEquations g ginv T Λ κ U) :
    StressEnergyDivergenceFree g ginv T U := by
  intro x hx j
  -- smoothness and invertibility at the point
  have hgC2 : ∀ i q : Fin 4, ContDiffAt ℝ 2 (fun y => g y i q) x :=
    fun i q => (hU.smooth i q).contDiffAt (hU.isOpen.mem_nhds hx) |>.of_le (by norm_num)
  have hgD : ∀ i q : Fin 4, DifferentiableAt ℝ (fun y => g y i q) x :=
    fun i q => (hgC2 i q).differentiableAt (by norm_num)
  have hginvD : ∀ i q : Fin 4, DifferentiableAt ℝ (fun y => ginv y i q) x := fun i q =>
    ((hU.smooth_inv i q).contDiffAt (hU.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
  have hΓC2 : ∀ k i q : Fin 4, ContDiffAt ℝ 2 (fun y => christoffel g ginv y k i q) x :=
    fun k i q => contDiffAt_christoffel hU hx k i q
  have hmem : U ∈ 𝓝 x := hU.isOpen.mem_nhds hx
  have hgSymm : ∀ᶠ y in 𝓝 x, ∀ i q : Fin 4, g y i q = g y q i := by
    filter_upwards [hmem] with y hy
    exact hU.symm y hy
  have hInvL : ∀ᶠ y in 𝓝 x, ∀ i q : Fin 4,
      ∑ k, ginv y i k * g y k q = if i = q then 1 else 0 := by
    filter_upwards [hmem] with y hy
    intro i q
    have hentry := congrFun (congrFun (Matrix.nonsing_inv_mul (g y) (hU.isUnit_det y hy)) i) q
    simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
    rwa [← hU.inverse y hy] at hentry
  have hInvL' : ∀ m q : Fin 4, ∑ a, ginv x a m * g x a q = if m = q then 1 else 0 := by
    intro m q
    have h := hInvL.self_of_nhds m q
    rw [Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) => by rw [ginv_symm_at hU hx a m])]
    exact h
  have hInvR : ∀ᶠ y in 𝓝 x, ∀ i q : Fin 4,
      ∑ k, g y i k * ginv y k q = if i = q then 1 else 0 := by
    filter_upwards [hmem] with y hy
    intro i q
    have hentry := congrFun (congrFun (Matrix.mul_nonsing_inv (g y) (hU.isUnit_det y hy)) i) q
    simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
    simpa [hU.inverse y hy] using hentry
  have hginvSymm : ∀ᶠ y in 𝓝 x, ∀ i q : Fin 4, ginv y i q = ginv y q i := by
    filter_upwards [hmem] with y hy
    exact ginv_symm_at hU hy
  -- differentiability of the Einstein tensor
  have hRicD : ∀ σ ν : Fin 4, DifferentiableAt ℝ (fun y => ricciTensor g ginv y σ ν) x :=
    fun σ ν => differentiableAt_ricciOf g ginv hΓC2 σ ν
  have hScaD : DifferentiableAt ℝ (ricciScalar g ginv) x :=
    differentiableAt_scalarOf g ginv hginvD hΓC2
  -- the Einstein tensor, as a tensor field
  set E : (Fin 4 → ℝ) → Tensor2 4 := fun y => einsteinTensor g ginv y with hEdef
  have hEinD : ∀ i q : Fin 4, DifferentiableAt ℝ (fun y => E y i q) x := by
    intro i q
    simp only [hEdef]
    simp only [einsteinTensor]
    exact (hRicD i q).sub (((differentiableAt_const (1 / 2 : ℝ)).mul hScaD).mul (hgD i q))
  -- the field equations express the stress-energy tensor through the Einstein tensor
  have heq : ∀ i q : Fin 4, (fun y => T y i q) =ᶠ[𝓝 x]
      fun y => (Matrix.of fun a b => (1 / κ) * E y a b + (Λ / κ) * g y a b) i q := by
    intro i q
    filter_upwards [hmem] with y hy
    have h := hE y hy i q
    rw [Matrix.of_apply]
    have hT : T y i q = (1 / κ) * (einsteinTensor g ginv y i q + Λ * g y i q) := by
      field_simp
      linarith
    rw [hT, hEdef]
    ring
  rw [covDiv2_congr_nhds g ginv heq j,
    covDiv2_scale_add g ginv (1 / κ) (Λ / κ) hEinD hgD j]
  have hdivG : covDiv2 g ginv E x j = 0 := by
    rw [hEdef]
    exact covDiv_einstein_eq_zero g ginv hgSymm hginvSymm hInvL hInvR hgC2 hginvD hΓC2 j
  have hdivg : covDiv2 g ginv g x j = 0 := by
    simp only [covDiv2]
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    rw [metric_compat g ginv hgSymm hInvL' μ ν j]
    ring
  rw [hdivG, hdivg]
  ring


end EinsteinFieldEquations

open EinsteinFieldEquations

theorem solution (g ginv T : (Fin 4 → ℝ) → Tensor2 4) (U : Set (Fin 4 → ℝ)) (Λ κ : ℝ)
    (hU : IsChartGeometry U g ginv) (hκ : κ ≠ 0)
    (hE : FieldEquations g ginv T Λ κ U) :
    StressEnergyDivergenceFree g ginv T U :=
  stress_energy_divergence_free_chart g ginv T U Λ κ hU hκ hE
