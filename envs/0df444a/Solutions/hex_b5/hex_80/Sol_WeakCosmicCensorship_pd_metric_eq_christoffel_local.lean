-- Prove2me | solution 1 for WeakCosmicCensorship.pd_metric_eq_christoffel_local
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T12:36:01.145735+00:00
-- url     : https://prove2.me/submissions/181edcac-704b-4a83-80e8-552f5585831e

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

/-- Metric compatibility at a point of the spacetime region. -/
theorem _root_.solution {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    {x : Coords} (hx : x ∈ U) (a b c : Fin 4) :
    pd a (fun z => g z b c) x
      = ∑ e : Fin 4, christoffel g e a b x * g x e c
        + ∑ e : Fin 4, christoffel g e a c x * g x b e :=
  pd_metric_eq_christoffel_local hs hx a b c

end WeakCosmicCensorship
