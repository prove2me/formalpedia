-- Prove2me | solution 1 for WeakCosmicCensorship.pd3_ginv3
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T08:56:13.167852+00:00
-- url     : https://prove2.me/submissions/541b82a1-1772-44c4-8f38-fdc69c6051fa

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set
open StrongCosmicCensorship
open WeakCosmicCensorship
open scoped Matrix Topology

/-! ## Differentiability of the determinant, the adjugate and the inverse

The determinant and the adjugate are polynomials in the entries, and the inverse is
`det⁻¹ • adjugate`, so entrywise differentiability passes to all three. -/

private lemma matrix_det_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ} {x : E}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x) :
    DifferentiableAt ℝ (fun y => (M y).det) x := by
  simp_rw [Matrix.det_apply']
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine (differentiableAt_const _).mul ?_
  exact (HasFDerivAt.finsetProd fun i _ => (hM (σ i) i).hasFDerivAt).differentiableAt

private lemma matrix_adjugate_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ} {x : E}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x) (a b : ι) :
    DifferentiableAt ℝ (fun y => (M y).adjugate a b) x := by
  simp_rw [Matrix.adjugate_apply]
  refine matrix_det_diff fun r c => ?_
  by_cases h : r = b
  · subst h
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne h]
    exact hM r c

private lemma matrix_inv_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ} {x : E}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x)
    (hdet_ne : (M x).det ≠ 0) (a b : ι) :
    DifferentiableAt ℝ (fun y => (M y)⁻¹ a b) x := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact ((matrix_det_diff hM).inv hdet_ne).mul (matrix_adjugate_diff hM a b)

/-! ## The product rule for the slice chart derivative -/

private lemma pd3_mul (a : Fin 3) (f g : Coords3 → ℝ) (x : Coords3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd3 a (fun y => f y * g y) x = pd3 a f x * g x + f x * pd3 a g x := by
  have hEq : (fun y => f y * g y) = (f * g : Coords3 → ℝ) := rfl
  simp only [pd3, hEq, fderiv_mul hf hg]
  simp [smul_eq_mul]
  ring

/-! ## The derivative of the inverse metric -/

private lemma eventually_det_ne_zero (h : Field3) {x : Coords3}
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (h y).det ≠ 0 := by
  have hdetd : DifferentiableAt ℝ (fun y : Coords3 => (h y).det) x :=
    matrix_det_diff (M := h) hgD
  exact hdetd.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hdet)

private lemma eventually_ginv3_mul (h : Field3) {x : Coords3}
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (i j : Fin 3) :
    ∀ᶠ y in 𝓝 x, ∑ k : Fin 3, ginv3 h y i k * h y k j = if i = j then 1 else 0 := by
  filter_upwards [eventually_det_ne_zero h hgD hdet] with y hy
  have hy' : IsUnit (h y).det := isUnit_iff_ne_zero.mpr hy
  have h' := Matrix.nonsing_inv_mul (h y) hy'
  have hij := congrFun (congrFun h' i) j
  simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hij

private lemma ginv3_differentiableAt (h : Field3) {x : Coords3}
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (a b : Fin 3) :
    DifferentiableAt ℝ (fun y => ginv3 h y a b) x := by
  simpa [ginv3] using matrix_inv_diff (M := h) hgD hdet a b

private lemma pd3_ginv3_aux (h : Field3) (x : Coords3)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (a i b : Fin 3) :
    pd3 a (fun y => ginv3 h y i b) x
      = -∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x i k * pd3 a (fun y => h y k j) x * ginv3 h x j b := by
  have hgiD : ∀ i k, DifferentiableAt ℝ (fun y => ginv3 h y i k) x :=
    fun i k => ginv3_differentiableAt h hgD hdet i k
  have hInvR : ∀ k j, ∑ e : Fin 3, h x k e * ginv3 h x e j = if k = j then 1 else 0 := by
    intro k j
    have hx' : IsUnit (h x).det := isUnit_iff_ne_zero.mpr hdet
    have h' := Matrix.mul_nonsing_inv (h x) hx'
    have hkj := congrFun (congrFun h' k) j
    simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hkj
  have hderiv : ∀ j : Fin 3,
      (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x * h x k j)
        + ∑ k : Fin 3, ginv3 h x i k * pd3 a (fun y => h y k j) x = 0 := by
    intro j
    have hconst : pd3 a (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j) x = 0 := by
      have hev : (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j)
          =ᶠ[𝓝 x] fun _ => if i = j then 1 else 0 :=
        eventually_ginv3_mul h hgD hdet i j
      rw [pd3, hev.fderiv_eq]
      simp
    have hexp : pd3 a (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j) x
        = (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x * h x k j)
          + ∑ k : Fin 3, ginv3 h x i k * pd3 a (fun y => h y k j) x := by
      have hsum : pd3 a (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j) x
          = ∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k * h y k j) x := by
        simp only [pd3]
        rw [fderiv_fun_sum (u := Finset.univ)
          (A := fun k y => ginv3 h y i k * h y k j)
          (fun k _ => (hgiD i k).mul (hgD k j)), sum_apply]
      calc pd3 a (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j) x
          = ∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k * h y k j) x := hsum
        _ = ∑ k : Fin 3, (pd3 a (fun y => ginv3 h y i k) x * h x k j
              + ginv3 h x i k * pd3 a (fun y => h y k j) x) :=
            Finset.sum_congr rfl fun k _ => pd3_mul a _ _ x (hgiD i k) (hgD k j)
        _ = _ := Finset.sum_add_distrib
    rw [← hexp, hconst]
  have hmain : (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x
        * (∑ j : Fin 3, h x k j * ginv3 h x j b))
      + ∑ k : Fin 3, ginv3 h x i k * (∑ j : Fin 3, pd3 a (fun y => h y k j) x
        * ginv3 h x j b) = 0 := by
    have hzero : (∑ j : Fin 3, (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x * h x k j)
          * ginv3 h x j b)
        + ∑ j : Fin 3, (∑ k : Fin 3, ginv3 h x i k * pd3 a (fun y => h y k j) x)
          * ginv3 h x j b = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← add_mul, hderiv j, zero_mul]
    have h1 : ∑ j : Fin 3, (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x * h x k j)
        * ginv3 h x j b
        = ∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x
          * (∑ j : Fin 3, h x k j * ginv3 h x j b) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have h2 : ∑ j : Fin 3, (∑ k : Fin 3, ginv3 h x i k * pd3 a (fun y => h y k j) x)
        * ginv3 h x j b
        = ∑ k : Fin 3, ginv3 h x i k
          * (∑ j : Fin 3, pd3 a (fun y => h y k j) x * ginv3 h x j b) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [← h1, ← h2]
    exact hzero
  have hcoef : ∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x
      * (∑ j : Fin 3, h x k j * ginv3 h x j b) = pd3 a (fun y => ginv3 h y i b) x := by
    simp only [hInvR]
    simp
  rw [hcoef] at hmain
  have hgoal : ∑ k : Fin 3, ginv3 h x i k
      * (∑ j : Fin 3, pd3 a (fun y => h y k j) x * ginv3 h x j b)
      = ∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x i k * pd3 a (fun y => h y k j) x * ginv3 h x j b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hgoal] at hmain
  linarith [hmain]

/-- The chart derivative of the inverse slice metric. -/
theorem solution (h : Field3) (x : Coords3)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (a i b : Fin 3) :
    pd3 a (fun y => ginv3 h y i b) x
      = -∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x i k * pd3 a (fun y => h y k j) x * ginv3 h x j b :=
  pd3_ginv3_aux h x hgD hdet a i b
