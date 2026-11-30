-- Prove2me | solution 1 for RationalPolyhedron.bounded_integer_direction_in_positive_halfspace
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:11:38.947376+00:00
-- url     : https://prove2.me/submissions/7e9022ae-8a35-46b1-b582-e4afc13d1b25

import Mathlib
import Theorems.hex_7d.hex_1d.Thm_LinearOptimization_lp_vertex_extreme_bfs_equiv

/-! The compact-extreme-point and active-row Cramer arguments adapt the public
proof of EdgeSublinearMWIS.Main.binary_hull_polynomial_description. The row bound
and objective here apply to arbitrary finite systems of integer homogeneous rows. -/
open Matrix Set LinearOptimization
open scoped Classical
noncomputable section
namespace PackingDual
private theorem positive_extreme {n : ℕ} {P : Set (Fin n → ℝ)}
    (hcompact : IsCompact P) (hconvex : Convex ℝ P)
    (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hf : Continuous f)
    (hpositive : ∃ x ∈ P, 0 < f x) :
    ∃ x ∈ P.extremePoints ℝ, 0 < f x := by
  by_contra h
  push_neg at h
  have hext : P.extremePoints ℝ ⊆ {x | f x ≤ 0} := by
    intro x hx
    exact h x hx
  have hc : convexHull ℝ (P.extremePoints ℝ) ⊆ {x | f x ≤ 0} :=
    convexHull_min hext (convex_halfSpace_le ⟨f.map_add, fun c x => f.map_smul c x⟩ 0)
  have hclosed : IsClosed {x | f x ≤ 0} := isClosed_le hf continuous_const
  have hP : P ⊆ {x | f x ≤ 0} := by
    rw [← closure_convexHull_extremePoints hcompact hconvex]
    exact closure_minimal hc hclosed
  obtain ⟨x, hx, hp⟩ := hpositive
  exact (hP hx).not_gt hp


private def integerConstraints {ι : Type} {n : ℕ} (A : ι → Fin n → ℤ) (b : ι → ℤ) :
    ι → LinearConstraint n := fun i => ⟨fun j => (A i j : ℝ), (b i : ℝ), .le⟩

private theorem integer_extreme_scale {ι : Type} [Fintype ι] {n : ℕ}
    (A : ι → Fin n → ℤ) (b : ι → ℤ)
    (C : ℤ) (hA : ∀ i j, |A i j| ≤ C) (hb : ∀ i, |b i| ≤ C)
    (x : Fin n → ℝ)
    (hx : x ∈ (constraintSet (integerConstraints A b)).extremePoints ℝ) :
    ∃ (u : Fin n → ℤ) (t : ℝ), 0 < t ∧
      (∀ j, (u j : ℝ) = t * x j) ∧ ∀ j, |u j| ≤ (n.factorial : ℤ) * C^n := by
  have hxP := extremePoints_subset hx
  have hB : IsBasicFeasibleSolution (integerConstraints A b) x :=
    ((lp_vertex_extreme_bfs_equiv (integerConstraints A b) x ⟨x,hxP⟩ hxP).out 1 2).mp hx
  obtain ⟨s, hs, hactive, hlin⟩ := hB.1.2
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j => A (e i).1 j
  let B : Fin n → ℤ := fun i => b (e i).1
  let R : Matrix (Fin n) (Fin n) ℝ := M.map (Int.cast : ℤ → ℝ)
  have hrows : LinearIndependent ℝ R.row := by
    have he := hlin.comp e e.injective
    exact he
  have hdet : R.det ≠ 0 := by
    have hu := Matrix.linearIndependent_rows_iff_isUnit.mp hrows
    rwa [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at hu
  have hsolve : R *ᵥ x = fun i => (B i : ℝ) := by
    funext i
    exact hactive (e i).1 (e i).2
  have hcr : ∀ j, ((M.cramer B j : ℤ) : ℝ) = R.det * x j := by
    intro j
    have h := congrFun (congrArg (fun v => R.adjugate *ᵥ v) hsolve) j
    have hc : R.cramer (fun i => (B i : ℝ)) = R.det • x := by
      rw [Matrix.cramer_eq_adjugate_mulVec, ← hsolve, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hcast : ((M.cramer B j : ℤ) : ℝ) = R.cramer (fun i => (B i : ℝ)) j := by
      simp only [Matrix.cramer_apply]
      rw [Int.cast_det]
      congr 1
      ext i k
      simp [Matrix.updateCol_apply,R]
    rw [hcast,hc]
    rfl
  have hbound : ∀ j, |M.cramer B j| ≤ (n.factorial : ℤ) * C^n := by
    intro j
    rw [Matrix.cramer_apply]
    suffices ha : ∀ i k, |(M.updateCol j B) i k| ≤ C by
      simpa using Matrix.det_le (abv := AbsoluteValue.abs) ha
    intro i k
    by_cases hk : k=j
    · subst k
      simpa [Matrix.updateCol_apply,B] using hb (e i).1
    · rw [Matrix.updateCol_ne hk]
      exact hA (e i).1 k
  by_cases hp : 0 < R.det
  · exact ⟨M.cramer B,R.det,hp,hcr,hbound⟩
  · refine ⟨fun j => - M.cramer B j,- R.det,neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hdet),?_,?_⟩
    · intro j
      rw [Int.cast_neg,hcr]
      ring
    · intro j
      simpa only [abs_neg] using hbound j

private abbrev indices {ι : Type} {n : ℕ} (_A : ι → Fin n → ℤ) := ι ⊕ (Fin n × Bool)
private def normal {ι : Type} {n : ℕ} (A : ι → Fin n → ℤ) : indices A → Fin n → ℤ
  | .inl i => A i
  | .inr (j,b) => Pi.single j (if b then 1 else -1)
private def rhs {ι : Type} {n : ℕ} (A : ι → Fin n → ℤ) : indices A → ℤ
  | .inl _ => 0
  | .inr _ => 1
private abbrev dualPolytope {ι : Type} [Fintype ι] {n : ℕ} (A : ι → Fin n → ℤ) :=
  constraintSet (integerConstraints (normal A) (rhs A))

private theorem mem_dual_iff {ι : Type} [Fintype ι] {n : ℕ} (A : ι → Fin n → ℤ) (u : Fin n → ℝ) :
    u ∈ dualPolytope A ↔
      (∀ v, (fun i => (A v i : ℝ)) ⬝ᵥ u ≤ 0) ∧
      ∀ j, -1 ≤ u j ∧ u j ≤ 1 := by
  constructor
  · intro h
    constructor
    · intro v
      simpa [integerConstraints,normal,rhs,LinearConstraint.IsSatisfiedAt] using h (.inl v)
    · intro j
      have hhi := h (.inr (j,true))
      have hlo := h (.inr (j,false))
      simp only [integerConstraints,normal,rhs,LinearConstraint.IsSatisfiedAt,
        Bool.false_eq_true,if_false,if_true,
        Bool.false_eq_true,if_false,if_true,
          Pi.single_apply,Int.cast_ite,Int.cast_neg,Int.cast_one,Int.cast_zero,
        dotProduct,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,one_mul,neg_mul] at hlo hhi
      constructor <;> linarith
  · rintro ⟨hV,hbox⟩ i
    cases i with
    | inl v => simpa [integerConstraints,normal,rhs,LinearConstraint.IsSatisfiedAt] using hV v
    | inr k =>
      rcases k with ⟨j,b⟩
      cases b <;>
        simp only [integerConstraints,normal,rhs,LinearConstraint.IsSatisfiedAt,
          Bool.false_eq_true,if_false,if_true,
          Pi.single_apply,Int.cast_ite,Int.cast_neg,Int.cast_one,Int.cast_zero,
          dotProduct,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,one_mul,neg_mul]
      · linarith [(hbox j).1]
      · exact (hbox j).2

private theorem dual_closed {ι : Type} [Fintype ι] {n : ℕ} (A : ι → Fin n → ℤ) : IsClosed (dualPolytope A) := by
  change IsClosed {x | ∀ i : indices A, (fun j => (normal A i j : ℝ)) ⬝ᵥ x ≤ (rhs A i : ℝ)}
  simp only [setOf_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_le _ continuous_const
  unfold dotProduct
  fun_prop

private theorem dual_convex {ι : Type} [Fintype ι] {n : ℕ} (A : ι → Fin n → ℤ) : Convex ℝ (dualPolytope A) := by
  change Convex ℝ {x | ∀ i : indices A, (fun j => (normal A i j : ℝ)) ⬝ᵥ x ≤ (rhs A i : ℝ)}
  simp only [setOf_forall]
  apply convex_iInter
  intro i
  apply convex_halfSpace_le
  constructor
  · intro x y
    exact dotProduct_add _ _ _
  · intro c x
    simp only [dotProduct_smul,smul_eq_mul]

private theorem dual_compact {ι : Type} [Fintype ι] {n : ℕ} (A : ι → Fin n → ℤ) : IsCompact (dualPolytope A) := by
  apply (isCompact_Icc : IsCompact (Icc (fun _ : Fin n => (-1 : ℝ)) (fun _ => 1))).of_isClosed_subset (dual_closed A)
  intro u hu
  have hb := (mem_dual_iff A u).mp hu
  exact ⟨fun j => (hb.2 j).1,fun j => (hb.2 j).2⟩


end PackingDual
open PackingDual
theorem solution {ι : Type} [Fintype ι] {n : ℕ} (A : ι → Fin n → ℤ)
    (C : ℕ) (hC : 0 < C) (hA : ∀ i j, |A i j| ≤ (C : ℤ))
    (w : Fin n → ℝ)
    (hx : ∃ x : Fin n → ℝ, (∀ i, ∑ j, (A i j : ℝ) * x j ≤ 0) ∧ 0 < ∑ j, w j * x j) :
    ∃ u : Fin n → ℤ, (∀ j, |u j| ≤ (n.factorial : ℤ) * (C : ℤ)^n) ∧
      (∀ i, ∑ j, (A i j : ℝ) * (u j : ℝ) ≤ 0) ∧ 0 < ∑ j, w j * (u j : ℝ) := by
  obtain ⟨x,hx,hw⟩ := hx
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ w
  have hf : Continuous f := by change Continuous (fun u=>w ⬝ᵥ u); unfold dotProduct; fun_prop
  have hx' : ∃ p ∈ dualPolytope A, 0 < f p := by
    let den := 1 + ∑ j, |x j|
    have hd : 0 < den := by dsimp [den]; positivity
    refine ⟨den⁻¹ • x,(mem_dual_iff A _).mpr ⟨?_,?_⟩,?_⟩
    · intro i; rw [dotProduct_smul,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hd).le (hx i)
    · intro j
      have hh := Finset.single_le_sum (f:=fun j=>|x j|) (fun j _=>abs_nonneg (x j)) (Finset.mem_univ j)
      apply abs_le.mp
      simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hd)]
      rw [← div_eq_inv_mul]
      apply (div_le_one hd).mpr
      dsimp [den]; linarith
    · change 0 < w ⬝ᵥ (den⁻¹ • x)
      rw [dotProduct_smul,smul_eq_mul]; exact mul_pos (inv_pos.mpr hd) hw
  obtain ⟨p,hp,hpos⟩ := positive_extreme (dual_compact A) (dual_convex A) f hf hx'
  have hC' : (1:ℤ) ≤ C := by exact_mod_cast hC
  have bounds : ∀ i j, |normal A i j|≤(C:ℤ) := by
    intro i j
    cases i with
    | inl i => exact hA i j
    | inr k =>
      obtain ⟨k,b⟩ := k
      by_cases h : j=k
      · subst k; cases b <;> simpa [normal] using hC'
      · simp [normal,Pi.single_apply,h]
  have hR : ∀ i, |rhs A i|≤(C:ℤ) := by intro i; cases i <;> simp [rhs,hC']
  obtain ⟨u,t,ht,he,hu⟩ := integer_extreme_scale (normal A) (rhs A) C bounds hR p hp
  have hh : (fun j => (u j:ℝ)) = t • p := by funext j; exact he j
  refine ⟨u,hu,?_,?_⟩
  · intro i
    change (fun j => (A i j:ℝ)) ⬝ᵥ (fun j=>(u j:ℝ)) ≤ 0
    rw [hh,dotProduct_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (((mem_dual_iff A p).mp (extremePoints_subset hp)).1 i)
  · change 0 < w ⬝ᵥ (fun j=>(u j:ℝ))
    rw [hh,dotProduct_smul,smul_eq_mul]
    exact mul_pos ht hpos

end
