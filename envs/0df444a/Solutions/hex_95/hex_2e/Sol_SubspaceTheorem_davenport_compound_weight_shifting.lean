-- Prove2me | solution 1 for SubspaceTheorem.davenport_compound_weight_shifting
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T05:37:44.228504+00:00
-- url     : https://prove2.me/submissions/e8fcd554-743e-44ff-a7e5-295520e95505

import Mathlib
import Definitions.hex_14.hex_fa.Def_SubspaceTheorem_compound_lattice

/-!
# Row and column normalization for integer elimination

Independent rational input vectors have independent images after
the determinant-one linear map and the two positive rescalings.
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- Restricting functions to the subtype of all their arguments preserves independence. -/
private theorem to_full_set {N : ℕ} (x : Fin N → Fin N → ℝ)
    (hx : LinearIndependent ℝ x) :
    LinearIndependent ℝ (fun j : Fin N => fun i : ↥(Finset.univ : Finset (Fin N)) =>
      x j i.val) := by
  rw [Fintype.linearIndependent_iff] at hx ⊢
  intro c he
  apply hx
  funext i
  have hi := congrFun he ⟨i, Finset.mem_univ _⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢
  exact hi

/-- A rational basis remains a basis after rescaling the real form matrix. -/
theorem scaled_independent {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ)
    (hL : L.det = 1) (w : Fin N → Fin N → ℚ) (hw : LinearIndependent ℚ w)
    (D t : Fin N → ℝ) (hD : ∀ i, 0 < D i) (ht : ∀ j, 0 < t j) :
    LinearIndependent ℝ (fun j : Fin N => fun i : ↥(Finset.univ : Finset (Fin N)) =>
      L.mulVec (fun u => (w j u : ℝ)) i.val * t j / D i.val) := by
  let W : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j => w j i
  have hw₁ : LinearIndependent ℚ W.col := hw
  have hw' : IsUnit W := (Matrix.linearIndependent_cols_iff_isUnit (A := W)).mp hw₁
  have hw₀ : W.det ≠ 0 := (W.isUnit_iff_isUnit_det.mp hw').ne_zero
  let V := W.map (fun q => (q : ℝ))
  have hv : V.det ≠ 0 := by
    dsimp only [V]
    rw [← Rat.cast_det]
    exact_mod_cast hw₀
  let U := Matrix.diagonal (fun i => (D i)⁻¹) * (L * V) * Matrix.diagonal t
  have hu : U.det ≠ 0 := by
    dsimp only [U]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_diagonal, hL]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
      (inv_pos.mpr (hD i)).ne') (mul_ne_zero one_ne_zero hv))
      (Finset.prod_ne_zero_iff.mpr fun j _ => (ht j).ne')
  have hc (i j : Fin N) :
      U i j = L.mulVec (fun u => (w j u : ℝ)) i * t j / D i := by
    dsimp only [U]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change (D i)⁻¹ * (L.mulVec (fun u => (w j u : ℝ)) i) * t j = _
    rw [div_eq_mul_inv]
    ac_rfl
  have he : U.col = fun j => fun i =>
      L.mulVec (fun u => (w j u : ℝ)) i * t j / D i := funext fun j => funext fun i => hc i j
  have hr := Matrix.linearIndependent_cols_of_det_ne_zero hu
  rw [he] at hr
  exact to_full_set _ hr

/-- Distributing a real form through an integer combination of rational vectors. -/
theorem real_combination {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → Fin N → ℚ) (z : Fin N → ℤ) (y : Fin N → ℚ)
    (hy : ∀ u, y u = ∑ j, (z j : ℚ) * w j u) (i : Fin N) :
    L.mulVec (fun u => (y u : ℝ)) i =
      ∑ j, (z j : ℝ) * L.mulVec (fun u => (w j u : ℝ)) i := by
  simp only [Matrix.mulVec, dotProduct, hy, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_intCast, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro u _
  ring

end SubspaceTheorem

/-!
# Projection at a nonzero pivot
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- Select a largest absolute entry of the first independent column. -/
theorem pivot_exists {I : Type*} {n : ℕ} (s : Finset I) (hs : s.Nonempty)
    (a : Fin (n+1) → I → ℝ)
    (hli : LinearIndependent ℝ (fun j : Fin (n+1) => fun i : ↥s => a j i.val)) :
    ∃ p ∈ s, a 0 p ≠ 0 ∧ ∀ i ∈ s, |a 0 i| ≤ |a 0 p| := by
  classical
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image s (fun i => |a 0 i|) hs
  refine ⟨p, hp, ?_, hmax⟩
  intro hz
  apply hli.ne_zero 0
  funext i
  have h := hmax i.val i.property
  rw [hz, abs_zero] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

/-- The real multiple of the first column that cancels the pivot entry. -/
noncomputable def pivot_ratio {I : Type*} {n : ℕ} (a : Fin (n+1) → I → ℝ)
    (p : I) (j : Fin n) : ℝ :=
  a j.succ p / a 0 p

/-- The projected column, divided by two to keep its original width. -/
noncomputable def reduced_column {I : Type*} {n : ℕ} (a : Fin (n+1) → I → ℝ)
    (p : I) (j : Fin n) (i : I) : ℝ :=
  (a j.succ i - pivot_ratio a p j * a 0 i)/2

/-- The projection cancels the pivot entry before division. -/
theorem pivot_cancel {I : Type*} {n : ℕ} (a : Fin (n+1) → I → ℝ)
    (p : I) (hp : a 0 p ≠ 0) (j : Fin n) :
    a j.succ p - pivot_ratio a p j * a 0 p = 0 := by
  simp only [pivot_ratio, div_mul_cancel₀ _ hp, sub_self]

/-- A largest absolute pivot ensures the two terms of the residual fit the same width. -/
theorem reduced_column_bound {I : Type*} {n : ℕ} (s : Finset I) (a : Fin (n+1) → I → ℝ)
    (d : Fin (n+1) → ℝ) (ha : ∀ j i, i ∈ s → |a j i| ≤ d j)
    (p : I) (hp : p ∈ s) (hp₀ : a 0 p ≠ 0) (hmax : ∀ i ∈ s, |a 0 i| ≤ |a 0 p|)
    (j : Fin n) (i : I) (hi : i ∈ s) : |reduced_column a p j i| ≤ d j.succ := by
  have ht : |pivot_ratio a p j * a 0 i| ≤ d j.succ := by
    rw [abs_mul, pivot_ratio, abs_div, div_mul_eq_mul_div, div_le_iff₀ (abs_pos.mpr hp₀)]
    exact mul_le_mul (ha _ _ hp) (hmax _ hi) (abs_nonneg _) ((abs_nonneg _).trans (ha _ _ hp))
  unfold reduced_column
  rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), div_le_iff₀ (by norm_num)]
  have hd : |a j.succ i - pivot_ratio a p j * a 0 i| ≤
      |a j.succ i| + |pivot_ratio a p j * a 0 i| := by
    simpa only [sub_zero, zero_sub, abs_neg] using
      abs_sub_le (a j.succ i) 0 (pivot_ratio a p j * a 0 i)
  linarith only [hd, ht, ha j.succ i hi]

/-- A relation on the remaining rows extends to a relation on the original columns. -/
theorem reduced_column_independent {I : Type*} [DecidableEq I] {n : ℕ}
    (s : Finset I) (a : Fin (n+1) → I → ℝ) (p : I) (hp : a 0 p ≠ 0)
    (hli : LinearIndependent ℝ (fun j : Fin (n+1) => fun i : ↥s => a j i.val)) :
    LinearIndependent ℝ (fun j : Fin n => fun i : ↥(s.erase p) => reduced_column a p j i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let C : Fin (n+1) → ℝ := Fin.cons (-(∑ u, c u*pivot_ratio a p u)) c
  have hsum : (∑ v, C v • (fun i : ↥s => a v i.val)) = 0 := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_succ,
      C, Fin.cons_zero, Fin.cons_succ]
    have he :
        -(∑ u, c u*pivot_ratio a p u)*a 0 i.val + ∑ u, c u*a u.succ i.val =
          ∑ u, c u*(a u.succ i.val-pivot_ratio a p u*a 0 i.val) := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [he]
    by_cases hi : i.val = p
    · simp only [hi, pivot_cancel a p hp, mul_zero, Finset.sum_const_zero]
    · let k : ↥(s.erase p) := ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩
      have hz := congrFun hc k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, k] at hz
      calc
        (∑ u, c u*(a u.succ i.val-pivot_ratio a p u*a 0 i.val)) =
            2*(∑ u, c u*reduced_column a p u i.val) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u _
          unfold reduced_column
          ring
        _ = 0 := by rw [hz, mul_zero]
  exact Fintype.linearIndependent_iff.mp hli C hsum j.succ

end SubspaceTheorem

/-!
# Integer triangular elimination with a conserved product of widths
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- An integer lower triangular column change fits each active row into an assigned width. -/
theorem real_elimination {I : Type*} (n : ℕ) (s : Finset I) (hs : s.card = n)
    (a : Fin n → I → ℝ) (d : Fin n → ℝ)
    (hd : ∀ j, 0 < d j) (hm : Monotone d)
    (ha : ∀ j i, i ∈ s → |a j i| ≤ d j)
    (hli : LinearIndependent ℝ (fun j : Fin n => fun i : ↥s => a j i.val)) :
    ∃ (Z : Matrix (Fin n) (Fin n) ℤ) (b : I → ℝ),
      (∀ j, Z j j = 1) ∧
      (∀ j u, j < u → Z j u = 0) ∧
      (∀ i ∈ s, ∃ j : Fin n, b i = d j) ∧
      (∏ i ∈ s, b i) = (∏ j : Fin n, d j) ∧
      ∀ j i, i ∈ s → |∑ u : Fin n, (Z j u : ℝ) * a u i| ≤ (3 : ℝ)^n * b i := by
  classical
  induction n generalizing s with
  | zero =>
    have h := Finset.card_eq_zero.mp hs
    subst s
    exact ⟨0, fun _ => 1, fun j => j.elim0, fun j => j.elim0,
      fun _ hi => (Finset.notMem_empty _ hi).elim, by simp, fun j => j.elim0⟩
  | succ n ih =>
    have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp, hp₀, hmax⟩ := pivot_exists s hsne a hli
    have hcard : (s.erase p).card = n := by
      rw [Finset.card_erase_of_mem hp, hs]
      omega
    obtain ⟨Y, β, hYdiag, hYtri, hβ, hprod, hY⟩ := ih (s.erase p) hcard
      (reduced_column a p) (fun j => d j.succ) (fun j => hd j.succ)
      (fun _ _ h => hm (Fin.succ_le_succ_iff.mpr h))
      (fun j i hi => reduced_column_bound s a d ha p hp hp₀ hmax j i
        (Finset.mem_erase.mp hi).2)
      (reduced_column_independent s a p hp₀ hli)
    let σ (j : Fin n) : ℝ := ∑ u, (Y j u : ℝ)*pivot_ratio a p u
    let Z : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
      Fin.cons (Fin.cons 1 (fun _ => 0)) (fun j => Fin.cons (-⌊σ j⌋) (Y j))
    let b (i : I) : ℝ := if i = p then d 0 else β i
    have hb (i : I) (hi : i ∈ s) : ∃ j : Fin (n+1), b i = d j := by
      by_cases he : i = p
      · exact ⟨0, if_pos he⟩
      · obtain ⟨j, hj⟩ := hβ i (Finset.mem_erase.mpr ⟨he, hi⟩)
        exact ⟨j.succ, (if_neg he).trans hj⟩
    have hlo (i : I) (hi : i ∈ s) : d 0 ≤ b i := by
      obtain ⟨j, hj⟩ := hb i hi
      rw [hj]
      exact hm (Fin.zero_le j)
    have hpos (i : I) (hi : i ∈ s) : 0 < b i := (hd 0).trans_le (hlo i hi)
    have hdiag (j : Fin (n+1)) : Z j j = 1 := by
      exact Fin.cases rfl (fun j => hYdiag j) j
    have htri (j u : Fin (n+1)) : j < u → Z j u = 0 := by
      refine Fin.cases ?_ (fun j => ?_) j
      · exact Fin.cases (fun h => (lt_irrefl _ h).elim) (fun _ _ => rfl) u
      · exact Fin.cases (fun h => (Fin.not_lt_zero _ h).elim)
          (fun u h => hYtri j u (Fin.succ_lt_succ_iff.mp h)) u
    have hwidth : (∏ i ∈ s, b i) = ∏ j : Fin (n+1), d j := by
      rw [← Finset.prod_erase_mul s b hp]
      have he : (∏ i ∈ s.erase p, b i) = ∏ i ∈ s.erase p, β i := by
        apply Finset.prod_congr rfl
        intro i hi
        exact if_neg (Finset.mem_erase.mp hi).1
      rw [he, hprod, Fin.prod_univ_succ]
      simp [b, mul_comm]
    have hrow (j : Fin n) (i : I) :
        (∑ u, (Z j.succ u : ℝ)*a u i) =
          2*(∑ u, (Y j u : ℝ)*reduced_column a p u i) +
            (σ j-(⌊σ j⌋ : ℝ))*a 0 i := by
      have hsplit : 2*(∑ u, (Y j u : ℝ)*reduced_column a p u i) =
          (∑ u, (Y j u : ℝ)*a u.succ i)-σ j*a 0 i := by
        dsimp only [σ]
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro u _
        unfold reduced_column
        ring
      simp only [Fin.sum_univ_succ, Z, Fin.cons_succ, Fin.cons_zero, Int.cast_neg]
      rw [hsplit]
      ring
    refine ⟨Z, b, hdiag, htri, hb, hwidth, ?_⟩
    intro j i hi
    have hthree : 1 ≤ (3:ℝ)^n := one_le_pow₀ (by norm_num)
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.sum_univ_succ, Z, Fin.cons_zero, Fin.cons_succ, Int.cast_one, Int.cast_zero,
        one_mul, zero_mul, Finset.sum_const_zero, add_zero]
      calc
        |a 0 i| ≤ d 0 := ha 0 i hi
        _ ≤ b i := hlo i hi
        _ ≤ (3:ℝ)^(n+1)*b i := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)) (hpos i hi).le
    · rw [hrow]
      let T := ∑ u, (Y j u : ℝ)*reduced_column a p u i
      let e := σ j-(⌊σ j⌋ : ℝ)
      have he₀ : 0 ≤ e := sub_nonneg.mpr (Int.floor_le _)
      have he₁ : e ≤ 1 := by
        have h := Int.lt_floor_add_one (σ j)
        dsimp only [e]
        linarith
      have hround : |e*a 0 i| ≤ d 0 := by
        rw [abs_mul, abs_of_nonneg he₀]
        have h := mul_le_mul_of_nonneg_right he₁ (abs_nonneg (a 0 i))
        rw [one_mul] at h
        exact h.trans (ha 0 i hi)
      have htail : |T| ≤ (3:ℝ)^n*b i := by
        by_cases he : i = p
        · subst i
          simp only [T, reduced_column, pivot_cancel a p hp₀, zero_div, mul_zero,
            Finset.sum_const_zero, abs_zero]
          exact mul_nonneg (by positivity) (hpos p hp).le
        · simpa only [b, if_neg he, T] using hY j i (Finset.mem_erase.mpr ⟨he, hi⟩)
      calc
        |2*T+e*a 0 i| ≤ |2*T|+|e*a 0 i| := abs_add_le _ _
        _ = 2*|T|+|e*a 0 i| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        _ ≤ 2*((3:ℝ)^n*b i)+d 0 := add_le_add (mul_le_mul_of_nonneg_left htail (by norm_num)) hround
        _ ≤ (3:ℝ)^(n+1)*b i := by
          rw [pow_succ]
          have h := mul_le_mul_of_nonneg_right hthree (hpos i hi).le
          nlinarith only [h, hlo i hi]

end SubspaceTheorem

/-!
# Returning from normalized columns to bounds for real forms

A positive choice of auxiliary widths lets us apply elimination.
The original columns at the retained indices are unchanged by
normalization once each row is multiplied by its original scale.
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- Normalize rows by their scales and columns by the ratio of new and original widths. -/
private theorem scaled_entry {x t u D : ℝ} (ht : 0 < t) (hu : 0 < u) (hD : 0 < D)
    (h : |x| ≤ t * D) : |x * (u/t) / D| ≤ u := by
  rw [abs_div, abs_mul, abs_of_pos (div_pos hu ht), abs_of_pos hD]
  apply (div_le_iff₀ hD).mpr
  exact (mul_le_mul_of_nonneg_right h (div_pos hu ht).le).trans_eq (by field_simp)

/-- Retained combinations have the original linear forms after removing the row scale. -/
private theorem restore_row {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℤ)
    (htri : ∀ j u, j < u → Z j u = 0)
    (j : Fin N) (hj : j.val < N-1) (μ d x : Fin N → ℝ) (D : ℝ)
    (hμ : ∀ j, 0 < μ j) (hd : ∀ j : Fin N, j.val < N-1 → d j = μ j) :
    (∑ u, (Z j u : ℝ) * (x u * (d u / μ u) / D)) =
      (∑ u, (Z j u : ℝ) * x u) / D := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : u.val < N-1
  · rw [hd u h, div_self (hμ u).ne', mul_one, mul_div_assoc]
  · have hju : j < u := Fin.lt_def.mpr (by omega)
    simp [htri j u hju]

/-- Eliminate at prescribed positive widths agreeing on the retained columns. -/
theorem scaled_elimination {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ)
    (hL : L.det = 1) (w : Fin N → Fin N → ℚ) (hw : LinearIndependent ℚ w)
    (D μ d : Fin N → ℝ) (hD : ∀ i, 0 < D i) (hμ : ∀ j, 0 < μ j)
    (hd : ∀ j, 0 < d j) (hm : Monotone d)
    (he : ∀ j : Fin N, j.val < N-1 → d j = μ j)
    (ha : ∀ j i, |L.mulVec (fun u => (w j u : ℝ)) i| ≤ μ j * D i) :
    ∃ (Z : Matrix (Fin N) (Fin N) ℤ) (b : Fin N → ℝ),
      (∀ j, Z j j = 1) ∧ (∀ j u, j < u → Z j u = 0) ∧
      (∀ i, ∃ j, b i = d j) ∧ (∏ i, b i) = (∏ j, d j) ∧
      ∀ (j : Fin N), j.val < N-1 → ∀ (y : Fin N → ℚ),
        (∀ u, y u = ∑ v, (Z j v : ℚ) * w v u) →
        ∀ i, |L.mulVec (fun u => (y u : ℝ)) i| ≤ (3 : ℝ)^N * b i * D i := by
  let x := fun j i => L.mulVec (fun u => (w j u : ℝ)) i
  let a := fun j i => x j i * (d j / μ j) / D i
  have hi := scaled_independent L hL w hw D (fun j => d j / μ j) hD
    (fun j => div_pos (hd j) (hμ j))
  obtain ⟨Z, b, hdiag, ht, hb, hprod, hbound⟩ := real_elimination N Finset.univ
    (Fintype.card_fin N) a d hd hm (fun j i _ => scaled_entry (hμ j) (hd j) (hD i) (ha j i)) hi
  refine ⟨Z, b, hdiag, ht, fun i => hb i (Finset.mem_univ _), hprod, ?_⟩
  intro j hj y hy i
  have h := hbound j i (Finset.mem_univ _)
  dsimp only [a] at h
  rw [restore_row Z ht j hj μ d (fun u => x u i) (D i) hμ he,
    abs_div, abs_of_pos (hD i)] at h
  rw [real_combination L w (Z j) y hy i]
  exact (div_le_iff₀ (hD i)).mp h

end SubspaceTheorem

/-!
# Integer combinations at the finite places

A common positive denominator for a finite family is obtained
from the product of its individual denominators. The ultrametric
inequality bounds the norm of the corresponding integer sum.
-/

set_option autoImplicit false

namespace SubspaceTheorem

open scoped BigOperators

/-- Integer combinations preserve integrality away from the allowed denominator primes. -/
theorem shift_integral_sum {N : ℕ} {ι : Type*} [Fintype ι] (S : Finset ℕ)
    (w : ι → Fin N → ℚ) (a : ι → ℤ) (hint : ∀ j, IsSIntVec S (w j)) :
    IsSIntVec S (fun t => ∑ j, (a j : ℚ) * w j t) := by
  classical
  choose d hd hdS hz using hint
  choose z hz using hz
  let D := ∏ j, d j
  have hdiv (j : ι) : d j ∣ D := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  choose e he using hdiv
  refine ⟨D, Finset.prod_pos (fun j _ => hd j), ?_, ?_⟩
  · intro p hp hpD
    obtain ⟨j, _, hj⟩ := hp.prime.exists_mem_finset_dvd hpD
    exact hdS j p hp hj
  · intro t
    refine ⟨∑ j, a j * (e j : ℤ) * z j t, ?_⟩
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [he j, Nat.cast_mul]
    push_cast
    calc
      _ = (a j : ℚ) * (e j : ℚ) * ((d j : ℚ) * w j t) := by ring
      _ = _ := by rw [hz]

/-- An integer combination of p-adically bounded terms preserves the common bound. -/
theorem shift_padic_sum_le {ι : Type*} [Fintype ι] (p : ℕ) [Fact p.Prime]
    (a : ι → ℤ) (x : ι → ℚ_[p]) (T : ℝ) (hT : 0 ≤ T) (h : ∀ j, ‖x j‖ ≤ T) :
    ‖∑ j, (a j : ℚ_[p]) * x j‖ ≤ T := by
  classical
  have hall (s : Finset ι) : ‖∑ j ∈ s, (a j : ℚ_[p]) * x j‖ ≤ T := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, norm_zero] using hT
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      apply (Padic.nonarchimedean _ _).trans (max_le ?_ ih)
      rw [norm_mul]
      calc
        _ ≤ 1 * ‖x j‖ := mul_le_mul_of_nonneg_right (Padic.norm_int_le_one _) (norm_nonneg _)
        _ ≤ T := by simpa only [one_mul] using h j
  exact hall Finset.univ

end SubspaceTheorem

/-!
# The integer change of the retained vectors

The leading square block of a unit lower triangular matrix is
invertible. The omitted column has zero coefficients in the
retained rows. Integer combinations preserve the local conditions.
-/

set_option autoImplicit false

namespace SubspaceTheorem

open scoped BigOperators

/-- Applying an invertible scalar matrix to an independent family preserves its independence and span. -/
private theorem shift_change_basis {m N : ℕ} (v : Fin m → Fin N → ℚ)
    (hv : LinearIndependent ℚ v) (A : Matrix (Fin m) (Fin m) ℚ) (hA : IsUnit A.det) :
    let b : Fin m → Fin N → ℚ := fun j => ∑ u, A j u • v u
    LinearIndependent ℚ b ∧ Submodule.span ℚ (Set.range b) = Submodule.span ℚ (Set.range v) := by
  let b : Fin m → Fin N → ℚ := fun j => ∑ u, A j u • v u
  change LinearIndependent ℚ b ∧ Submodule.span ℚ (Set.range b) = Submodule.span ℚ (Set.range v)
  have hcomb (c : Fin m → ℚ) : Fintype.linearCombination ℚ b c =
      Fintype.linearCombination ℚ v (Matrix.vecMul c A) := by
    simp only [Fintype.linearCombination_apply, b, Matrix.vecMul, dotProduct,
      Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
  constructor
  · apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
    intro x y hxy
    have he := hv.fintypeLinearCombination_injective ((hcomb x).symm.trans (hxy.trans (hcomb y)))
    have h := congrArg (fun t => Matrix.vecMul t A⁻¹) he
    simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A hA, Matrix.vecMul_one] using h
  · rw [← Fintype.range_linearCombination ℚ b, ← Fintype.range_linearCombination ℚ v]
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨Matrix.vecMul c A, (hcomb c).symm⟩
    · rintro ⟨c, rfl⟩
      refine ⟨Matrix.vecMul c A⁻¹, (hcomb _).trans ?_⟩
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul A hA, Matrix.vecMul_one]

/-- The retained triangular combinations preserve independence, span, and all finite-place bounds. -/
theorem shift_vectors {N : ℕ} (_hN : 2 ≤ N) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
    (E_p : ℕ → Fin N → ℚ) (Q : ℕ)
    (w : Fin N → Fin N → ℚ) (hw : LinearIndependent ℚ w)
    (Z : Matrix (Fin N) (Fin N) ℤ) (hdiag : ∀ j, Z j j = 1)
    (htri : ∀ j u, j < u → Z j u = 0) (hint : ∀ j, IsSIntVec S (w j))
    (hlocal : ∀ (p : ℕ) (hp : p ∈ S),
      haveI : Fact p.Prime := ⟨hS p hp⟩
      ∀ j i : Fin N, ‖(L_p p).mulVec (fun r => (w j r : ℚ_[p])) i‖ ≤
        (Q : ℝ) ^ (E_p p i : ℝ)) :
    ∃ w' : Fin (N - 1) → Fin N → ℚ,
      LinearIndependent ℚ w' ∧
      Submodule.span ℚ (Set.range w') = Submodule.span ℚ (w '' {j : Fin N | j.1 < N - 1}) ∧
      (∀ j : Fin (N - 1), IsSIntVec S (w' j)) ∧
      (∀ (p : ℕ) (hp : p ∈ S),
        haveI : Fact p.Prime := ⟨hS p hp⟩
        ∀ j : Fin (N - 1), ∀ i : Fin N,
          ‖(L_p p).mulVec (fun r => (w' j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (E_p p i : ℝ)) ∧
      ∀ j t, w' j t = ∑ u : Fin N, (Z (Fin.castLE (Nat.sub_le N 1) j) u : ℚ) * w u t := by
  let c : Fin (N-1) → Fin N := Fin.castLE (Nat.sub_le N 1)
  have hc : Function.Injective c := Fin.castLE_injective _
  let A : Matrix (Fin (N-1)) (Fin (N-1)) ℚ := fun j u => (Z (c j) (c u) : ℚ)
  let v : Fin (N-1) → Fin N → ℚ := w ∘ c
  let b : Fin (N-1) → Fin N → ℚ := fun j => ∑ u, A j u • v u
  have hv : LinearIndependent ℚ v := hw.comp c hc
  have ht (j u : Fin (N-1)) (h : j < u) : A j u = 0 := by
    change (Z (c j) (c u) : ℚ) = 0
    rw [htri _ _ h]
    norm_num
  have hdet : A.det = 1 := by
    have hd : A.det = ∏ i, A i i := by
      have hb : A.transpose.BlockTriangular id := fun {i j} h => ht j i h
      rw [← Matrix.det_transpose, hb.det_fintype]
      simp only [Matrix.det_toSquareBlock_id, Matrix.transpose_apply]
    rw [hd]
    have hdiagA (j : Fin (N-1)) : A j j = 1 := by
      change (Z (c j) (c j) : ℚ) = 1
      rw [hdiag]
      norm_num
    simp only [hdiagA, Finset.prod_const_one]
  obtain ⟨hli, hspan⟩ := shift_change_basis v hv A (hdet.symm ▸ isUnit_one)
  have hprefix (u : Fin N) : u ∈ Finset.univ.image c ↔ u.val < N-1 := by
    constructor
    · rintro hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
      exact j.isLt
    · intro hu
      exact Finset.mem_image.mpr ⟨⟨u.val, hu⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have heq (j : Fin (N-1)) (t : Fin N) :
      b j t = ∑ u : Fin N, (Z (c j) u : ℚ) * w u t := by
    simp only [b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A, v, Function.comp_apply]
    calc
      _ = ∑ u ∈ Finset.univ.image c, (Z (c j) u : ℚ) * w u t := by
        rw [Finset.sum_image (fun _ _ _ _ h => hc h)]
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro u _ hu
        have hu' : N-1 ≤ u.val := Nat.le_of_not_gt (fun h => hu ((hprefix u).mpr h))
        have hlt : c j < u := (show j.val < u.val from j.isLt.trans_le hu')
        rw [htri _ _ hlt, Int.cast_zero, zero_mul]
  have hrange : Set.range v = w '' {j : Fin N | j.val < N-1} := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨c j, j.isLt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j.val,hj⟩, congrArg w (Fin.ext rfl)⟩
  refine ⟨b, hli, hspan.trans (congrArg (Submodule.span ℚ) hrange), ?_, ?_, heq⟩
  · intro j
    have he : b j = fun t => ∑ u : Fin N, (Z (c j) u : ℚ) * w u t := funext (heq j)
    rw [he]
    exact shift_integral_sum S w (Z (c j)) hint
  · intro p hp j i
    let : Fact p.Prime := ⟨hS p hp⟩
    have he : (fun r => (b j r : ℚ_[p])) =
        ∑ u : Fin N, (Z (c j) u : ℚ_[p]) • (fun r => (w u r : ℚ_[p])) := by
      funext t
      rw [heq, Rat.cast_sum, Finset.sum_apply]
      simp only [Rat.cast_mul, Rat.cast_intCast, Pi.smul_apply, smul_eq_mul]
    rw [he, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact shift_padic_sum_le p (Z (c j)) _ _ (Real.rpow_nonneg (by positivity) _)
      (fun u => hlocal p hp u i)

end SubspaceTheorem

/-!
# Revised widths and conserved scales

The final gauge is lowered to the penultimate gauge. The geometric
mean of the assigned widths gives scales whose product is one.
-/

set_option autoImplicit false

namespace SubspaceTheorem

open scoped BigOperators

/-- Lower the last gauge to the penultimate gauge. -/
def davenport_width {N : ℕ} (hN : 2 ≤ N) (μ : Fin N → ℝ) (j : Fin N) : ℝ :=
  if j.val < N-1 then μ j else μ ⟨N-2, by omega⟩

/-- Each width before the last index equals the original gauge. -/
theorem davenport_width_lt {N : ℕ} (hN : 2 ≤ N) (μ : Fin N → ℝ) (j : Fin N)
    (hj : j.val < N-1) : davenport_width hN μ j = μ j :=
  if_pos hj

/-- The last width equals the penultimate gauge. -/
theorem davenport_width_last {N : ℕ} (hN : 2 ≤ N) (μ : Fin N → ℝ) :
    davenport_width hN μ ⟨N-1, by omega⟩ = μ ⟨N-2, by omega⟩ :=
  if_neg (lt_irrefl _)

/-- Positive gauges give positive revised widths. -/
theorem davenport_width_pos {N : ℕ} (hN : 2 ≤ N) (μ : Fin N → ℝ)
    (hμ : ∀ j, 0 < μ j) (j : Fin N) : 0 < davenport_width hN μ j := by
  unfold davenport_width
  split <;> exact hμ _

/-- The revised widths preserve the order of the gauges. -/
theorem davenport_width_mono {N : ℕ} (hN : 2 ≤ N) (μ : Fin N → ℝ)
    (hmono : Monotone μ) : Monotone (davenport_width hN μ) := by
  intro i j hij
  by_cases hj : j.val < N-1
  · have hi : i.val < N-1 := (show i.val ≤ j.val from hij).trans_lt hj
    rw [davenport_width_lt hN μ i hi, davenport_width_lt hN μ j hj]
    exact hmono hij
  · by_cases hi : i.val < N-1
    · have hip : i ≤ (⟨N-2, by omega⟩ : Fin N) := by
        change i.val ≤ N-2
        omega
      simpa only [davenport_width, if_pos hi, if_neg hj] using hmono hip
    · simp only [davenport_width, if_neg hi, if_neg hj, le_refl]

/-- The revised product differs by the ratio of the final two gauges. -/
theorem davenport_width_prod {N : ℕ} (hN : 2 ≤ N) (μ : Fin N → ℝ)
    (hμ : ∀ j, 0 < μ j) :
    (∏ j, davenport_width hN μ j) =
      (∏ j, μ j) * (μ ⟨N-2, by omega⟩ / μ ⟨N-1, by omega⟩) := by
  classical
  let l : Fin N := ⟨N-1, by omega⟩
  have he : (∏ j ∈ Finset.univ.erase l, davenport_width hN μ j) =
      ∏ j ∈ Finset.univ.erase l, μ j := by
    apply Finset.prod_congr rfl
    intro j hj
    apply davenport_width_lt
    have hne : j ≠ l := (Finset.mem_erase.mp hj).1
    have hlt := j.isLt
    by_contra! h
    exact hne (Fin.ext (by change j.val = N-1; omega))
  have h₁ := Finset.prod_erase_mul Finset.univ (davenport_width hN μ) (Finset.mem_univ l)
  have h₂ := Finset.prod_erase_mul Finset.univ μ (Finset.mem_univ l)
  rw [← h₁, ← h₂, he]
  change (∏ j ∈ Finset.univ.erase l, μ j) * davenport_width hN μ ⟨N-1, by omega⟩ =
    ((∏ j ∈ Finset.univ.erase l, μ j)*μ l)*(μ ⟨N-2, by omega⟩/μ l)
  rw [davenport_width_last]
  field_simp [(hμ l).ne']

/-- Taking a positive integral root undoes the corresponding power on nonnegative reals. -/
private theorem davenport_root_pow (N : ℕ) (hN : 0 < N) (a : ℝ) (ha : 0 ≤ a) :
    (a^N)^(1/(N : ℝ)) = a := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_one_div, div_self hNne, Real.rpow_one]

/-- The geometric mean of the revised widths supplies the normalized shift scales. -/
theorem davenport_width_scales {N : ℕ} (hN : 2 ≤ N)
    (μ b : Fin N → ℝ) (C0 c1 δ Q : ℝ)
    (hC0 : 0 < C0) (hc1 : 0 < c1) (hQ : 0 < Q)
    (hμ : ∀ j, 0 < μ j) (hmono : Monotone μ)
    (hmul : (∏ j, μ j) ≤ C0)
    (hgap : c1 * Q ^ δ ≤ μ ⟨N-1, by omega⟩ / μ ⟨N-2, by omega⟩)
    (hb : ∀ i, ∃ j, b i = davenport_width hN μ j)
    (hP : (∏ i, b i) = ∏ j, davenport_width hN μ j) :
    ∃ ρ : Fin N → ℝ,
      (∀ i, 0 < ρ i) ∧ (∏ i, ρ i) = 1 ∧
      (∀ i, μ ⟨0, by omega⟩ ^ N / C0 ≤ ρ i ∧
        ρ i ≤ C0 / μ ⟨0, by omega⟩ ^ N) ∧
      ∀ i, (3 : ℝ)^N * b i ≤
        ((3 : ℝ)^N * (C0/c1)^(1/(N : ℝ))) * Q^(-δ/(N : ℝ)) / ρ i := by
  classical
  let z : Fin N := ⟨0, by omega⟩
  let l : Fin N := ⟨N-1, by omega⟩
  let k : Fin N := ⟨N-2, by omega⟩
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  let P := ∏ i, b i
  have hbounds (i : Fin N) : μ z ≤ b i ∧ b i ≤ μ l := by
    obtain ⟨j, hj⟩ := hb i
    have hj₁ : z ≤ j := Nat.zero_le _
    have hj₂ : j ≤ l := by
      change j.val ≤ N-1
      have := j.isLt
      omega
    have hkl : k ≤ l := by change N-2 ≤ N-1; omega
    have hz : davenport_width hN μ z = μ z :=
      davenport_width_lt hN μ z (by change 0 < N-1; omega)
    have hl : davenport_width hN μ l = μ k := davenport_width_last hN μ
    have hw := davenport_width_mono hN μ hmono
    have hlo := hw hj₁
    have hup := hw hj₂
    rw [hz, ← hj] at hlo
    rw [hl, ← hj] at hup
    exact ⟨hlo, hup.trans (hmono hkl)⟩
  have hbpos (i : Fin N) : 0 < b i := (hμ z).trans_le (hbounds i).1
  have hPpos : 0 < P := Finset.prod_pos fun i _ => hbpos i
  have hgap' : c1*Q^δ ≤ μ l / μ k := hgap
  have hrecip : μ k / μ l ≤ 1/(c1*Q^δ) := by
    apply (div_le_div_iff₀ (hμ l) (mul_pos hc1 (Real.rpow_pos_of_pos hQ _))).mpr
    simpa only [one_mul, mul_comm (μ k) (c1*Q^δ)] using (le_div_iff₀ (hμ k)).mp hgap'
  have hPbnd : P ≤ (C0/c1)*Q^(-δ) := by
    calc
      _ = (∏ j, μ j) * (μ k / μ l) := hP.trans (davenport_width_prod hN μ hμ)
      _ ≤ C0*(1/(c1*Q^δ)) := mul_le_mul hmul hrecip (div_nonneg (hμ k).le (hμ l).le) hC0.le
      _ = _ := by
        rw [Real.rpow_neg hQ.le]
        field_simp [hc1.ne', (Real.rpow_pos_of_pos hQ δ).ne']
  let G := P^(1/(N : ℝ))
  have hGpos : 0 < G := Real.rpow_pos_of_pos hPpos _
  have hGN : G^N = P := by
    change (P^(1/(N : ℝ)))^N = P
    rw [← Real.rpow_mul_natCast hPpos.le, div_mul_cancel₀ _ hNr.ne', Real.rpow_one]
  have hGbound : G ≤ (C0/c1)^(1/(N : ℝ))*Q^(-δ/(N : ℝ)) := by
    have hh := Real.rpow_le_rpow hPpos.le hPbnd (by positivity : 0 ≤ 1/(N : ℝ))
    rw [Real.mul_rpow (div_nonneg hC0.le hc1.le) (Real.rpow_nonneg hQ.le _),
      ← Real.rpow_mul hQ.le, mul_one_div] at hh
    exact hh
  have hPlow : (μ z)^N ≤ P := by
    have hh := Finset.prod_le_prod (s := Finset.univ)
      (fun (_ : Fin N) _ => (hμ z).le) (fun i _ => (hbounds i).1)
    simpa only [P, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hh
  have hPupp : P ≤ (μ l)^N := by
    have hh := Finset.prod_le_prod (s := Finset.univ)
      (fun (i : Fin N) _ => (hbpos i).le) (fun i _ => (hbounds i).2)
    simpa only [P, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hh
  have hGmin : μ z ≤ G := by
    have hh := Real.rpow_le_rpow (pow_nonneg (hμ z).le _) hPlow (by positivity : 0 ≤ 1/(N : ℝ))
    rwa [davenport_root_pow N hNpos _ (hμ z).le] at hh
  have hGmax : G ≤ μ l := by
    have hh := Real.rpow_le_rpow hPpos.le hPupp (by positivity : 0 ≤ 1/(N : ℝ))
    rwa [davenport_root_pow N hNpos _ (hμ l).le] at hh
  have hcap : (μ z)^(N-1)*μ l ≤ C0 := by
    have hprod := Finset.prod_le_prod (s := Finset.univ.erase l)
      (fun _ _ => (hμ z).le) (fun j _ => hmono (show z ≤ j from Nat.zero_le _))
    have hc : (Finset.univ.erase l).card = N-1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_const, hc] at hprod
    exact ((mul_le_mul_of_nonneg_right hprod (hμ l).le).trans_eq
      (Finset.prod_erase_mul _ _ (Finset.mem_univ l))).trans hmul
  have hparam : (μ z)^N*μ l ≤ C0*μ z := by
    have h := mul_le_mul_of_nonneg_right hcap (hμ z).le
    conv_lhs => rw [show N = N-1+1 by omega, pow_succ]
    simpa only [mul_right_comm ((μ z)^(N-1)) (μ l) (μ z)] using h
  let ρ (i : Fin N) := G / b i
  have hρpos (i : Fin N) : 0 < ρ i := div_pos hGpos (hbpos i)
  have hρprod : (∏ i, ρ i) = 1 := by
    simp only [ρ, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hGN]
    exact div_self hPpos.ne'
  refine ⟨ρ, hρpos, hρprod, ?_, ?_⟩
  · intro i
    change (μ z)^N/C0 ≤ G/b i ∧ G/b i ≤ C0/(μ z)^N
    have hlo : μ z/μ l ≤ G/b i :=
      (div_le_div_iff₀ (hμ l) (hbpos i)).mpr
        (mul_le_mul hGmin (hbounds i).2 (hbpos i).le hGpos.le)
    have hup : G/b i ≤ μ l/μ z :=
      (div_le_div_iff₀ (hbpos i) (hμ z)).mpr
        (mul_le_mul hGmax (hbounds i).1 (hμ z).le (hμ l).le)
    exact ⟨((div_le_div_iff₀ hC0 (hμ l)).mpr
        (by simpa only [mul_comm C0 (μ z)] using hparam)).trans hlo,
      hup.trans ((div_le_div_iff₀ (hμ z) (pow_pos (hμ z) N)).mpr (by rwa [mul_comm (μ l)]))⟩
  · intro i
    have he : b i = G/ρ i := by
      change b i = G/(G/b i)
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hGpos.ne']
    calc
      _ = ((3 : ℝ)^N*G)/ρ i := by rw [mul_div_assoc, ← he]
      _ ≤ _ := div_le_div_of_nonneg_right
        (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hGbound (by positivity))
        (hρpos i).le

end SubspaceTheorem

/-!
# Davenport shifting for a penultimate rational hyperplane

Use integer elimination on a real basis whose last width is
reduced to the penultimate one. The first N - 1 columns of the
result depend only on the original unscaled rational inputs.
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- The penultimate gap gives a conserved scaling and independent small vectors. -/
theorem davenport_shifting
    (N : ℕ) (hN : 2 ≤ N)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin N) (Fin N) ℝ)
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (E_inf : Fin N → ℝ) (E_p : ℕ → Fin N → ℚ)
    (_hsum : (∑ i : Fin N, E_inf i) + (∑ p ∈ S, ∑ i : Fin N, (E_p p i : ℝ)) = 0)
    (C0' c1' δ1 : ℝ) (hC0' : 0 < C0') (hc1' : 0 < c1') (_hδ1 : 0 < δ1) :
    ∃ (Q_shift : ℕ) (C3 : ℝ),
      2 ≤ Q_shift ∧ 0 < C3 ∧
      ∀ (Q : ℕ), Q_shift ≤ Q → ∀ (w : Fin N → Fin N → ℚ) (μ : Fin N → ℝ),
        LinearIndependent ℚ w →
        (∀ j : Fin N, 0 < μ j) →
        Monotone μ →
        (∏ j : Fin N, μ j ≤ C0') →
        (c1' * (Q : ℝ) ^ δ1 ≤ μ ⟨N - 1, by omega⟩ / μ ⟨N - 2, by omega⟩) →
        (∀ j : Fin N, IsSIntVec S (w j)) →
        (∀ j i : Fin N, |L_inf.mulVec (fun r => (w j r : ℝ)) i| ≤ μ j * (Q : ℝ) ^ (E_inf i)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ j i : Fin N, ‖(L_p p).mulVec (fun r => (w j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (E_p p i : ℝ)) →
        ∃ (ρ : Fin N → ℝ) (w' : Fin (N - 1) → Fin N → ℚ),
          (∀ i : Fin N, 0 < ρ i) ∧
          (∏ i : Fin N, ρ i = 1) ∧
          (∀ i : Fin N, μ ⟨0, by omega⟩ ^ N / C0' ≤ ρ i ∧ ρ i ≤ C0' / μ ⟨0, by omega⟩ ^ N) ∧
          LinearIndependent ℚ w' ∧
          Submodule.span ℚ (Set.range w') = Submodule.span ℚ (w '' {j : Fin N | j.1 < N - 1}) ∧
          (∀ j : Fin (N - 1), IsSIntVec S (w' j)) ∧
          (∀ j : Fin (N - 1), ∀ i : Fin N,
            |L_inf.mulVec (fun r => (w' j r : ℝ)) i| ≤
              C3 * (Q : ℝ) ^ (-δ1 / (N : ℝ)) * ((Q : ℝ) ^ (E_inf i) / ρ i)) ∧
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j : Fin (N - 1), ∀ i : Fin N,
              ‖(L_p p).mulVec (fun r => (w' j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (E_p p i : ℝ)) := by
  let C := (3 : ℝ)^N * (C0'/c1')^(1/(N : ℝ))
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨2, C, le_rfl, hC, ?_⟩
  intro Q hQ w μ hw hμ hm hmprod hgap hint hinf hfin
  have hq : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  let D := fun i => (Q : ℝ) ^ (E_inf i)
  have hD : ∀ i, 0 < D i := fun i => Real.rpow_pos_of_pos hq _
  obtain ⟨Z, b, hdiag, htri, hb, hprod, hrow⟩ :=
    scaled_elimination L_inf hL_inf_det w hw D μ (davenport_width hN μ) hD hμ
      (davenport_width_pos hN μ hμ) (davenport_width_mono hN μ hm)
      (davenport_width_lt hN μ) hinf
  obtain ⟨ρ, hρ, hone, hbox, hcost⟩ :=
    davenport_width_scales hN μ b C0' c1' δ1 Q hC0' hc1' hq hμ hm hmprod hgap hb hprod
  obtain ⟨v, hv, hspan, hvint, hvfin, he⟩ :=
    shift_vectors hN S hS L_p E_p Q w hw Z hdiag htri hint hfin
  refine ⟨ρ, v, hρ, hone, hbox, hv, hspan, hvint, ?_, hvfin⟩
  intro j i
  have hr := hrow (Fin.castLE (Nat.sub_le N 1) j) j.isLt (v j) (he j) i
  apply (hr.trans (mul_le_mul_of_nonneg_right (hcost i) (hD i).le)).trans_eq
  dsimp only [C, D]
  ring

end SubspaceTheorem

open SubspaceTheorem

theorem solution
    (N : ℕ) (hN : 2 ≤ N)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin N) (Fin N) ℝ)
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (E_inf : Fin N → ℝ) (E_p : ℕ → Fin N → ℚ)
    (hsum : (∑ i : Fin N, E_inf i) + (∑ p ∈ S, ∑ i : Fin N, (E_p p i : ℝ)) = 0)
    (C0' c1' δ1 : ℝ) (hC0' : 0 < C0') (hc1' : 0 < c1') (hδ1 : 0 < δ1) :
    ∃ (Q_shift : ℕ) (C3 : ℝ),
      2 ≤ Q_shift ∧ 0 < C3 ∧
      ∀ (Q : ℕ), Q_shift ≤ Q → ∀ (w : Fin N → Fin N → ℚ) (μ : Fin N → ℝ),
        LinearIndependent ℚ w →
        (∀ j : Fin N, 0 < μ j) →
        Monotone μ →
        (∏ j : Fin N, μ j ≤ C0') →
        (c1' * (Q : ℝ) ^ δ1 ≤ μ ⟨N - 1, by omega⟩ / μ ⟨N - 2, by omega⟩) →
        (∀ j : Fin N, IsSIntVec S (w j)) →
        (∀ j i : Fin N, |L_inf.mulVec (fun r => (w j r : ℝ)) i| ≤ μ j * (Q : ℝ) ^ (E_inf i)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ j i : Fin N, ‖(L_p p).mulVec (fun r => (w j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (E_p p i : ℝ)) →
        ∃ (ρ : Fin N → ℝ) (w' : Fin (N - 1) → Fin N → ℚ),
          (∀ i : Fin N, 0 < ρ i) ∧
          (∏ i : Fin N, ρ i = 1) ∧
          (∀ i : Fin N, μ ⟨0, by omega⟩ ^ N / C0' ≤ ρ i ∧ ρ i ≤ C0' / μ ⟨0, by omega⟩ ^ N) ∧
          LinearIndependent ℚ w' ∧
          Submodule.span ℚ (Set.range w') = Submodule.span ℚ (w '' {j : Fin N | j.1 < N - 1}) ∧
          (∀ j : Fin (N - 1), IsSIntVec S (w' j)) ∧
          (∀ j : Fin (N - 1), ∀ i : Fin N,
            |L_inf.mulVec (fun r => (w' j r : ℝ)) i| ≤
              C3 * (Q : ℝ) ^ (-δ1 / (N : ℝ)) * ((Q : ℝ) ^ (E_inf i) / ρ i)) ∧
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j : Fin (N - 1), ∀ i : Fin N,
              ‖(L_p p).mulVec (fun r => (w' j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (E_p p i : ℝ)) := by
  exact SubspaceTheorem.davenport_shifting N hN S hS L_inf hL_inf_det L_p hL_p_det
    E_inf E_p hsum C0' c1' δ1 hC0' hc1' hδ1
