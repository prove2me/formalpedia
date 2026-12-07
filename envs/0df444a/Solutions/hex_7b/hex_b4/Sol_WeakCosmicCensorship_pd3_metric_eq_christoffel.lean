-- Prove2me | solution 1 for WeakCosmicCensorship.pd3_metric_eq_christoffel
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T12:35:59.931638+00:00
-- url     : https://prove2.me/submissions/a50308e5-c6bb-465a-86e5-e8cdef2f3941

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship
open Filter Topology
open scoped Matrix

namespace WeakCosmicCensorship

/-! ## A. The chart partial derivative and metric symmetry -/

lemma pd_congr_nhds (a : Fin 4) {f h : Coords → ℝ} (x : Coords)
    (hfh : f =ᶠ[𝓝 x] h) : pd a f x = pd a h x := by
  simp only [pd]
  rw [hfh.fderiv_eq]

/-- A Lorentzian matrix is symmetric, being congruent to the symmetric Minkowski matrix. -/
lemma isLorentzianMatrix_symm {A : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentzianMatrix A) :
    Matrix.transpose A = A := by
  obtain ⟨P, -, rfl⟩ := h
  have hm : Matrix.transpose minkowskiMatrix = minkowskiMatrix := by
    simp [minkowskiMatrix, Matrix.diagonal_transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hm, Matrix.mul_assoc]

/-- The metric of a spacetime is symmetric at each point of its chart. -/
lemma metric_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) {x : Coords}
    (hx : x ∈ U) (a b : Fin 4) : g x a b = g x b a := by
  have h := isLorentzianMatrix_symm (hs.lorentzian x hx)
  have hab : Matrix.transpose (g x) a b = g x a b := by rw [h]
  simpa [Matrix.transpose_apply] using hab.symm

/-- A Lorentzian matrix is invertible. -/
lemma isLorentzianMatrix_isUnit_det {A : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentzianMatrix A) :
    IsUnit A.det := by
  obtain ⟨P, hP, rfl⟩ := h
  have hd : (Matrix.transpose P * minkowskiMatrix * P).det
      = P.det * P.det * minkowskiMatrix.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hm : minkowskiMatrix.det ≠ 0 := by
    rw [minkowskiMatrix, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    rintro i -
    by_cases h : i = 0 <;> simp [h]
  rw [hd]
  exact (hP.mul hP).mul (isUnit_iff_ne_zero.2 hm)

/-! ## B. The metric-dual Christoffel symbol -/

lemma ginv_symm_of (g : MetricField) (x : Coords) (_hdet : IsUnit (g x).det)
    (hsymm : ∀ u v : Fin 4, g x u v = g x v u) (d e : Fin 4) :
    ginv g x d e = ginv g x e d := by
  have hT : Matrix.transpose (g x) = g x := by
    ext u v
    exact hsymm v u
  calc ginv g x d e = ((g x)⁻¹) d e := rfl
    _ = (Matrix.transpose (g x))⁻¹ d e := by rw [hT]
    _ = Matrix.transpose ((g x)⁻¹) d e := by rw [Matrix.transpose_nonsing_inv]
    _ = ((g x)⁻¹) e d := rfl
    _ = ginv g x e d := rfl

lemma sum_ginv_mul_metric_of (g : MetricField) (x : Coords) (hdet : IsUnit (g x).det)
    (d c : Fin 4) :
    ∑ e : Fin 4, ginv g x d e * g x e c = if d = c then 1 else 0 := by
  have h' := Matrix.nonsing_inv_mul (g x) hdet
  have hdc := congrFun (congrFun h' d) c
  simpa [ginv, Matrix.mul_apply, Matrix.one_apply] using hdc

lemma sum_ginv_mul_metric'_of (g : MetricField) (x : Coords) (hdet : IsUnit (g x).det)
    (hsymm : ∀ u v : Fin 4, g x u v = g x v u) (d c : Fin 4) :
    ∑ e : Fin 4, ginv g x e d * g x e c = if d = c then 1 else 0 := by
  rw [← sum_ginv_mul_metric_of g x hdet d c]
  exact Finset.sum_congr rfl fun e _ => by rw [ginv_symm_of g x hdet hsymm e d]

/-- The metric-dual of the four-dimensional Christoffel symbol is the symbol of the first kind. -/
theorem sum_christoffel_mul_metric (g : MetricField) (x : Coords) (hdet : IsUnit (g x).det)
    (hsym : ∀ a b : Fin 4, g x a b = g x b a) (a b c : Fin 4) :
    ∑ e : Fin 4, christoffel g e a b x * g x e c
      = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
  have hsum : ∀ d : Fin 4, (∑ e : Fin 4, ginv g x e d * g x e c)
      = if d = c then 1 else 0 := fun d => sum_ginv_mul_metric'_of g x hdet hsym d c
  calc ∑ e : Fin 4, christoffel g e a b x * g x e c
      = ∑ e : Fin 4, ∑ d : Fin 4, ((1 / 2 : ℝ) * ginv g x e d *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x)) * g x e c := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [christoffel, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ e : Fin 4, ∑ d : Fin 4, ginv g x e d * g x e c *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ d : Fin 4, (∑ e : Fin 4, ginv g x e d * g x e c) *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_mul]
    _ = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
        simp only [hsum]
        simp

/-- Metric compatibility at a point of the spacetime region. -/
lemma pd_metric_eq_christoffel_local {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    {x : Coords} (hx : x ∈ U) (a b c : Fin 4) :
    pd a (fun z => g z b c) x
      = ∑ e : Fin 4, christoffel g e a b x * g x e c
        + ∑ e : Fin 4, christoffel g e a c x * g x b e := by
  have hU : U ∈ 𝓝 x := hs.isOpen.mem_nhds hx
  have hbc : pd a (fun z => g z c b) x = pd a (fun z => g z b c) x := by
    refine pd_congr_nhds a x ?_
    filter_upwards [hU] with z hz
    exact metric_symm hs hz c b
  have hdet : IsUnit (g x).det := isLorentzianMatrix_isUnit_det (hs.lorentzian x hx)
  have h2 : ∑ e : Fin 4, christoffel g e a c x * g x b e
      = ∑ e : Fin 4, christoffel g e a c x * g x e b :=
    Finset.sum_congr rfl fun e _ => by rw [metric_symm hs hx b e]
  rw [sum_christoffel_mul_metric g x hdet (fun p q => metric_symm hs hx p q) a b c, h2,
    sum_christoffel_mul_metric g x hdet (fun p q => metric_symm hs hx p q) a c b, hbc]
  ring

/-! ## C. The chain rule along the slice -/

lemma pd3_comp (a : Fin 3) (φ : Coords → ℝ) (ι : Coords3 → Coords) (x : Coords3)
    (hφ : DifferentiableAt ℝ φ (ι x)) (hι : DifferentiableAt ℝ ι x) :
    pd3 a (fun y => φ (ι y)) x = ∑ A : Fin 4, pd A φ (ι x) * jac34 ι x A a := by
  have hsingle : ∀ A : Fin 4, (fun j : Fin 4 => if A = j then 1 else 0) = dir A := by
    intro A
    funext j
    by_cases hj : j = A
    · subst hj; simp [dir]
    · simp [dir, Ne.symm hj]
  have hfun : (fun y => φ (ι y)) = φ ∘ ι := rfl
  have hderiv : HasFDerivAt (φ ∘ ι) ((fderiv ℝ φ (ι x)).comp (fderiv ℝ ι x)) x :=
    hφ.hasFDerivAt.comp x hι.hasFDerivAt
  have h1 : pd3 a (fun y => φ (ι y)) x
      = fderiv ℝ φ (ι x) (fderiv ℝ ι x (dir3 a)) := by
    rw [hfun]
    simp only [pd3, hderiv.fderiv, ContinuousLinearMap.comp_apply]
  have hlin : ∀ v : Coords, fderiv ℝ φ (ι x) v = ∑ A : Fin 4, v A * pd A φ (ι x) := by
    intro v
    show (fderiv ℝ φ (ι x)).toLinearMap v
      = ∑ A : Fin 4, v A * (fderiv ℝ φ (ι x)).toLinearMap (dir A)
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [smul_eq_mul]
    rw [hsingle A]
  rw [h1, hlin]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [show (fderiv ℝ ι x (dir3 a)) A = jac34 ι x A a from by
    simp [jac34, pd3, fderiv_apply hι A]]
  ring

/-- The chart derivative along the slice of the ambient metric, written with the ambient
Christoffel symbol. -/
theorem _root_.solution {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (hι : DifferentiableAt ℝ ι x)
    (a b : Fin 4) (c : Fin 3) :
    pd3 c (fun y => g (ι y) a b) x
      = ∑ E : Fin 4, (∑ F : Fin 4, christoffel g F E a (ι x) * g (ι x) F b
          + ∑ F : Fin 4, christoffel g F E b (ι x) * g (ι x) a F) * jac34 ι x E c := by
  have hdiff : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) := fun A B =>
    ((hs.smooth A B).differentiableOn (by simp)).differentiableAt (hs.isOpen.mem_nhds hx)
  rw [pd3_comp c (fun z => g z a b) ι x (hdiff a b) hι]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [pd_metric_eq_christoffel_local hs hx E a b]

end WeakCosmicCensorship
