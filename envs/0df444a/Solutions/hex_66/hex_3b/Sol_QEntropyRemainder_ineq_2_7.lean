-- Prove2me | solution 1 for QEntropyRemainder.ineq_2_7
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:33:57.368055+00:00
-- url     : https://prove2.me/submissions/eed64f37-d581-4cfd-80e9-83a191d5a8c1

import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_5b.hex_e2.Def_QEntropyRemainder_MatrixFunctions
import Definitions.hex_2e.hex_0b.Def_QEntropyRemainder_PartialTrace

open scoped Matrix ComplexOrder Kronecker
open Matrix QEntropyRemainder
open QAlgorithms (IsDensityMatrix)

namespace QEntropyRemainder

/-- A strict rational lower bound for the scalar relative-entropy integrand. -/
private theorem scalarGap_pos {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) :
    0 < x * Real.log x - x + 1 - (3 / 2 : ℝ) * (x - 1)^2 / (x + 2) := by
  let f (t : ℝ) := t * Real.log t - (5 / 2 : ℝ) * t + 7 - 27 / (2 * (t + 2))
  let g (t : ℝ) := Real.log t - 3 / 2 + 27 / (2 * (t + 2)^2)
  have hf (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t := by
    have hd := ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')).sub
      ((hasDerivAt_const t (5 / 2 : ℝ)).mul (hasDerivAt_id t))
    have he := (hasDerivAt_const t (27 : ℝ)).div
      ((hasDerivAt_const t (2 : ℝ)).mul ((hasDerivAt_id t).add_const 2))
      (by dsimp; positivity)
    convert (hd.add_const 7).sub he using 1
    all_goals try rfl
    all_goals
      dsimp [g, f]
      try field_simp [ht.ne', show t + 2 ≠ 0 by positivity]
      ring
  have hg (t : ℝ) (ht : 0 < t) :
      HasDerivAt g ((t - 1)^2 * (t + 8) / (t * (t + 2)^3)) t := by
    have he := (hasDerivAt_const t (27 : ℝ)).div
      ((hasDerivAt_const t (2 : ℝ)).mul (((hasDerivAt_id t).add_const 2).pow 2))
      (by dsimp; positivity)
    convert ((Real.hasDerivAt_log ht.ne').sub_const (3 / 2 : ℝ)).add he using 1
    all_goals try rfl
    all_goals
      dsimp [g]
      try field_simp [ht.ne', show t + 2 ≠ 0 by positivity]
      ring
  have hg1 : g 1 = 0 := by norm_num [g]
  have hf1 : f 1 = 0 := by norm_num [f]
  have hc (s : Set ℝ) (hs : ∀ t ∈ s, 0 < t) : ContinuousOn g s :=
    fun t ht => (hg t (hs t ht)).continuousAt.continuousWithinAt
  have hfc (s : Set ℝ) (hs : ∀ t ∈ s, 0 < t) : ContinuousOn f s :=
    fun t ht => (hf t (hs t ht)).continuousAt.continuousWithinAt
  have hder (t : ℝ) (ht : 0 < t) (hne : t ≠ 1) : 0 < deriv g t := by
    rw [(hg t ht).deriv]
    have hsq : 0 < (t - 1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    positivity
  have hp : 0 < f x := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : StrictMonoOn g (Set.Ioc 0 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioc ..) (hc _ fun _ h => h.1) ?_
        rw [interior_Ioc]
        exact fun t ht => hder t ht.1 ht.2.ne
      have hanti : StrictAntiOn f (Set.Ioc 0 1) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioc ..) (hfc _ fun _ h => h.1) ?_
        rw [interior_Ioc]
        intro t ht
        rw [(hf t ht.1).deriv, ← hg1]
        exact hmono ⟨ht.1, ht.2.le⟩ (by norm_num) ht.2
      rw [← hf1]
      exact hanti ⟨hx, hlt.le⟩ (by norm_num) hlt
    · have hmono : StrictMonoOn g (Set.Ici 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici ..) (hc _ fun _ h => lt_of_lt_of_le zero_lt_one h) ?_
        rw [interior_Ici]
        exact fun t ht => hder t (zero_lt_one.trans ht) (ne_of_gt ht)
      have hfmono : StrictMonoOn f (Set.Ici 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici ..) (hfc _ fun _ h => lt_of_lt_of_le zero_lt_one h) ?_
        rw [interior_Ici]
        intro t ht
        rw [(hf t (zero_lt_one.trans ht)).deriv, ← hg1]
        exact hmono (Set.mem_Ici.mpr (le_refl (1 : ℝ))) (Set.mem_Ici.mpr ht.le) ht
      rw [← hf1]
      exact hfmono (Set.mem_Ici.mpr (le_refl (1 : ℝ))) (Set.mem_Ici.mpr hgt.le) hgt
  convert hp using 1
  dsimp [f]
  field_simp [show x + 2 ≠ 0 by positivity]
  ring

private theorem scalarGap {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : s = 0 → r = 0) :
    (r - s)^2 / (2 * ((r + 2 * s) / 3)) ≤ r * (Real.log r - Real.log s) - r + s ∧
    (r ≠ s → (r - s)^2 / (2 * ((r + 2 * s) / 3)) <
      r * (Real.log r - Real.log s) - r + s) := by
  by_cases heq : r = s
  · subst r
    simp
  have hs' : 0 < s := lt_of_le_of_ne hs (fun he => heq ((h he.symm).trans he))
  have hlt : (r - s)^2 / (2 * ((r + 2 * s) / 3)) <
      r * (Real.log r - Real.log s) - r + s := by
    by_cases hr0 : r = 0
    · subst r
      simp only [zero_sub, neg_sq, zero_mul, sub_zero, zero_add]
      apply (div_lt_iff₀ (by positivity)).2
      nlinarith [sq_pos_of_pos hs']
    have hr' := lt_of_le_of_ne hr (Ne.symm hr0)
    have hne : r / s ≠ 1 := by rwa [ne_eq, div_eq_iff hs'.ne', one_mul]
    have hp := mul_pos hs' (scalarGap_pos (div_pos hr' hs') hne)
    rw [Real.log_div hr0 hs'.ne'] at hp
    have hden : 0 < r + 2 * s := by positivity
    have hden' : 0 < r / s + 2 := by positivity
    apply (div_lt_iff₀ (by positivity)).2
    have h' := mul_pos hden' hp
    field_simp [hs'.ne', hden'.ne'] at h'
    nlinarith only [h']
  exact ⟨hlt.le, fun _ => hlt⟩

/-- Weighted Cauchy–Schwarz with the affine denominator in `scalarGap`. -/
private theorem weighted_bound {k : Type*} [Fintype k] (r s : k → ℝ) (c e : k → ℂ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    (hsupp : ∀ i, s i = 0 → r i * Complex.normSq (c i) = 0)
    (he : ∑ i, ((r i + 2 * s i) / 3) * Complex.normSq (e i) = 1) :
    let T := ∑ i, (r i - s i) * (c i * e i).re
    let D := ∑ i, (r i * (Real.log (r i) - Real.log (s i)) - r i + s i) * Complex.normSq (c i)
    T^2 / 2 ≤ D ∧ (T ≠ 0 → T^2 / 2 < D) := by
  dsimp only
  let d (i : k) := (r i + 2 * s i) / 3
  let a (i : k) := |r i - s i| * ‖c i‖ / Real.sqrt (d i)
  let b (i : k) := Real.sqrt (d i) * ‖e i‖
  let q (i : k) := (r i - s i)^2 / d i * Complex.normSq (c i)
  let integrand (i : k) :=
    (r i * (Real.log (r i) - Real.log (s i)) - r i + s i) * Complex.normSq (c i)
  let t (i : k) := (r i - s i) * (c i * e i).re
  change (∑ i, t i)^2 / 2 ≤ ∑ i, integrand i ∧
    ((∑ i, t i) ≠ 0 → (∑ i, t i)^2 / 2 < ∑ i, integrand i)
  have hd (i : k) : 0 ≤ d i := by dsimp [d]; linarith [hr i, hs i]
  have hdz (i : k) (h : d i = 0) : r i = s i := by
    dsimp [d] at h
    linarith [hr i, hs i]
  have hab (i : k) : |t i| ≤ a i * b i := by
    by_cases hz : d i = 0
    · simp [a, t, hdz i hz, hz]
    rw [show a i * b i = |r i - s i| * ‖c i * e i‖ by
      have hn := (Real.sqrt_pos.2 (lt_of_le_of_ne (hd i) (Ne.symm hz))).ne'
      unfold a b
      rw [norm_mul]
      field_simp [hn]]
    unfold t
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
  have ha (i : k) : a i ^ 2 = q i := by
    unfold a q
    rw [div_pow, mul_pow, sq_abs, Complex.sq_norm, Real.sq_sqrt (hd i), mul_div_right_comm]
  have hb (i : k) : b i ^ 2 = d i * Complex.normSq (e i) := by
    unfold b
    rw [mul_pow, Real.sq_sqrt (hd i), Complex.sq_norm]
  have hT : (∑ i, t i)^2 ≤ ∑ i, q i := by
    have ht := (Finset.abs_sum_le_sum_abs t Finset.univ).trans
      (Finset.sum_le_sum fun i _ => hab i)
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    simp only [ha, hb] at hc
    change (∑ i, a i * b i)^2 ≤ (∑ i, q i) * ∑ i, d i * Complex.normSq (e i) at hc
    rw [he, mul_one] at hc
    exact (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2 :
      (∑ i, t i)^2 ≤ (∑ i, a i * b i)^2).trans hc
  have hI (i : k) : q i / 2 ≤ integrand i ∧ (t i ≠ 0 → q i / 2 < integrand i) := by
    by_cases hz : Complex.normSq (c i) = 0
    · have hc : c i = 0 := Complex.normSq_eq_zero.mp hz
      simp [q, integrand, t, hc]
    have hpos := lt_of_le_of_ne (Complex.normSq_nonneg (c i)) (Ne.symm hz)
    have hh := scalarGap (hr i) (hs i) (fun h => (mul_eq_zero.mp (hsupp i h)).resolve_right hz)
    have hq : q i / 2 = (r i - s i)^2 / (2 * d i) * Complex.normSq (c i) := by
      by_cases hz : d i = 0
      · simp [q, hz]
      unfold q
      field_simp [hz]
    rw [hq]
    exact ⟨mul_le_mul_of_nonneg_right hh.1 hpos.le, fun ht =>
      mul_lt_mul_of_pos_right (hh.2 fun h => ht (by simp [t, h])) hpos⟩
  have hhalf : (∑ i, q i) / 2 = ∑ i, q i / 2 := by rw [Finset.sum_div]
  have hfirst : (∑ i, t i)^2 / 2 ≤ ∑ i, q i / 2 := by
    rw [← hhalf]
    exact div_le_div_of_nonneg_right hT (by norm_num)
  refine ⟨hfirst.trans (Finset.sum_le_sum fun i _ => (hI i).1), fun hne => ?_⟩
  apply lt_of_le_of_lt hfirst
  apply Finset.sum_lt_sum (fun i _ => (hI i).1)
  contrapose! hne
  exact Finset.sum_eq_zero (fun i hi => not_not.mp (fun ht => not_lt_of_ge (hne i hi) ((hI i).2 ht)))

section Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private theorem spectral_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hA.cfc_eq]
  rfl

private theorem trace_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ))
    (X : Matrix n n ℂ) : (U * X * star U).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, (Unitary.mem_iff.mp hU).1, one_mul]

private theorem trace_diag_mul (X : Matrix n n ℂ) (a : n → ℝ) :
    (X * diagonal (fun i => (a i : ℂ))).trace.re = ∑ i, (X i i).re * a i := by
  simp [Matrix.trace, Matrix.mul_diagonal, Complex.mul_re]

private theorem col_normSq {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (j : n) :
    ∑ i, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun M : Matrix n n ℂ => (M j j).re) (Unitary.mem_iff.mp hU).1
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, mul_comm, Complex.mul_conj] using h

private theorem row_normSq {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (i : n) :
    ∑ j, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun M : Matrix n n ℂ => (M i i).re) (Unitary.mem_iff.mp hU).2
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Complex.mul_conj] using h

private theorem unitary_mul_conj {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ))
    (X Y : Matrix n n ℂ) : (U * X * star U) * (U * Y * star U) = U * (X * Y) * star U := by
  calc
    _ = U * X * (star U * U) * Y * star U := by simp only [mul_assoc]
    _ = _ := by rw [(Unitary.mem_iff.mp hU).1, mul_one, mul_assoc U X Y]

private theorem trace_entropy_spectral {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (A * mlog A).trace.re = ∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) := by
  let U := hA.eigenvectorUnitary
  have hspec : A = (U : Matrix n n ℂ) * diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      star (U : Matrix n n ℂ) := hA.spectral_theorem
  rw [mlog, spectral_cfc hA]
  nth_rw 1 [hspec]
  rw [unitary_mul_conj U.property, trace_unitary U.property]
  simp [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum, ← Complex.ofReal_mul]

/-- A unitary sign matrix realizes the trace norm of a Hermitian matrix. -/
private theorem traceNorm_sign {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    ∃ S ∈ unitary (Matrix n n ℂ), traceNorm X = (X * S).trace.re := by
  let U := hX.eigenvectorUnitary
  let d := hX.eigenvalues
  let ε (x : ℝ) : ℝ := if x < 0 then -1 else 1
  let E := diagonal (fun i => (ε (d i) : ℂ))
  let S := (U : Matrix n n ℂ) * E * star (U : Matrix n n ℂ)
  have hE : star E = E := by
    simp [E, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  have hEE : E * E = 1 := by
    rw [show E = diagonal (fun i => (ε (d i) : ℂ)) from rfl, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : d i < 0 <;> simp [ε, hi]
  have hEu : E ∈ unitary (Matrix n n ℂ) := Unitary.mem_iff.mpr (by rw [hE]; exact ⟨hEE, hEE⟩)
  refine ⟨S, (unitary _).mul_mem ((unitary _).mul_mem U.property hEu) (Unitary.star_mem U.property), ?_⟩
  have hspec : X = (U : Matrix n n ℂ) * diagonal (fun i => (d i : ℂ)) *
      star (U : Matrix n n ℂ) := hX.spectral_theorem
  have habs : msqrt (Xᴴ * X) = cfc (fun x : ℝ => |x|) X := by
    rw [hX.eq, ← pow_two, ← cfc_pow_id (R := ℝ) X 2 hX.isSelfAdjoint, msqrt,
      ← cfc_comp Real.sqrt (fun x : ℝ => x ^ 2) X hX.isSelfAdjoint
        Real.continuous_sqrt.continuousOn (by fun_prop)]
    congr 1
    funext x
    exact Real.sqrt_sq_eq_abs x
  have hprod : X * S = (U : Matrix n n ℂ) * diagonal (fun i => ((|d i| : ℝ) : ℂ)) *
      star (U : Matrix n n ℂ) := by
    conv_lhs => lhs; rw [hspec]
    unfold S
    rw [unitary_mul_conj U.property, show E = diagonal (fun i => (ε (d i) : ℂ)) from rfl,
      Matrix.diagonal_mul_diagonal]
    apply congrArg (fun v : n → ℂ => (U : Matrix n n ℂ) * diagonal v * star (U : Matrix n n ℂ))
    funext i
    rw [← Complex.ofReal_mul]
    congr 1
    by_cases hi : d i < 0 <;> simp [ε, hi, abs_of_neg, abs_of_nonneg, le_of_not_gt]
  rw [traceNorm, habs, spectral_cfc hX, hprod]

private theorem trace_mixed {U V : Matrix n n ℂ}
    (hU : U ∈ unitary (Matrix n n ℂ)) (hV : V ∈ unitary (Matrix n n ℂ))
    (r s : n → ℝ) (S : Matrix n n ℂ) :
    (((U * diagonal (fun i => (r i : ℂ)) * star U) -
      (V * diagonal (fun i => (s i : ℂ)) * star V)) * S).trace.re =
      ∑ i, ∑ j, (r i - s j) * (((star U * V) i j) * ((star V * S * U) j i)).re := by
  let R := diagonal (fun i => (r i : ℂ))
  let Q := diagonal (fun i => (s i : ℂ))
  let X := U * R * star U - V * Q * star V
  let C := star U * V
  let E := star V * S * U
  have h : X * S = U * ((star U * X * V) * E) * star U := by
    unfold E
    calc
      _ = (U * star U) * X * (V * star V) * S * (U * star U) := by
        rw [(Unitary.mem_iff.mp hU).2, (Unitary.mem_iff.mp hV).2]
        simp
      _ = _ := by simp only [mul_assoc]
  have hX : star U * X * V = R * C - C * Q := by
    unfold X C
    rw [mul_sub, sub_mul]
    calc
      _ = (star U * U) * R * (star U * V) - (star U * V) * Q * (star V * V) := by
        simp only [mul_assoc]
      _ = _ := by rw [(Unitary.mem_iff.mp hU).1, (Unitary.mem_iff.mp hV).1, one_mul, mul_one]
  change (X * S).trace.re = ∑ i, ∑ j, (r i - s j) * (C i j * E j i).re
  rw [h, trace_unitary hU, hX]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.sub_apply, show R = diagonal (fun i => (r i : ℂ)) from rfl,
    show Q = diagonal (fun j => (s j : ℂ)) from rfl, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [mul_comm (C i j), ← sub_mul, ← Complex.ofReal_sub, mul_assoc, Complex.mul_re]
  simp

private theorem diag_in_basis {U V : Matrix n n ℂ} {A : Matrix n n ℂ} {r : n → ℝ}
    (hA : A = U * diagonal (fun i => (r i : ℂ)) * star U) (j : n) :
    ((star V * A * V) j j).re = ∑ i, r i * Complex.normSq ((star U * V) i j) := by
  let C := star U * V
  have h : star V * A * V = star C * diagonal (fun i => (r i : ℂ)) * C := by
    rw [hA]
    simp only [C, star_mul, star_star, mul_assoc]
  rw [h, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.star_apply]
  change ((starRingEnd ℂ (C i j) * (r i : ℂ)) * C i j).re = _
  rw [mul_comm _ (r i : ℂ), mul_assoc, mul_comm _ (C i j), Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re]

omit [DecidableEq n] [DecidableEq m] in
private theorem trace_ptrace2 (ρ : Matrix (n × m) (n × m) ℂ) : (ptrace2 ρ).trace = ρ.trace := by
  simp only [ptrace2, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fintype.sum_prod_type]

omit [DecidableEq n] [DecidableEq m] in
private theorem trace_ptrace1 (ρ : Matrix (n × m) (n × m) ℂ) : (ptrace1 ρ).trace = ρ.trace := by
  simp only [ptrace1, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
private theorem ptrace2_posSemidef {ρ : Matrix (n × m) (n × m) ℂ} (hρ : ρ.PosSemidef) :
    (ptrace2 ρ).PosSemidef := by
  have h : ptrace2 ρ = ∑ j : m, ρ.submatrix (·, j) (·, j) := by
    ext i i'
    simp [ptrace2, Matrix.sum_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ (fun j _ => hρ.submatrix (·, j))

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
private theorem ptrace1_posSemidef {ρ : Matrix (n × m) (n × m) ℂ} (hρ : ρ.PosSemidef) :
    (ptrace1 ρ).PosSemidef := by
  have h : ptrace1 ρ = ∑ i : n, ρ.submatrix (i, ·) (i, ·) := by
    ext j j'
    simp [ptrace1, Matrix.sum_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ (fun i _ => hρ.submatrix (i, ·))

omit [DecidableEq n] in
private theorem trace_kronecker_one (ρ : Matrix (n × m) (n × m) ℂ) (A : Matrix n n ℂ) :
    (ρ * (A ⊗ₖ (1 : Matrix m m ℂ))).trace = (ptrace2 ρ * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, ptrace2, Matrix.of_apply]
  simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

omit [DecidableEq m] in
private theorem trace_one_kronecker (ρ : Matrix (n × m) (n × m) ℂ) (B : Matrix m m ℂ) :
    (ρ * ((1 : Matrix n n ℂ) ⊗ₖ B)).trace = (ptrace1 ρ * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, ptrace1, Matrix.of_apply]
  simp_rw [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_comm

omit [DecidableEq n] in
private theorem trace_rotate (U X Y : Matrix n n ℂ) :
    (star U * X * U * Y).trace = (X * (U * Y * star U)).trace := by
  calc
    _ = (star U * (X * (U * Y))).trace := by simp only [mul_assoc]
    _ = ((X * (U * Y)) * star U).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [mul_assoc]

private theorem diagonal_tensor_left (ρ : Matrix (n × m) (n × m) ℂ)
    (U : Matrix n n ℂ) {V : Matrix m m ℂ} (hV : V ∈ unitary (Matrix m m ℂ)) (f : n → ℝ) :
    let W := U ⊗ₖ V
    ∑ p : n × m, ((star W * ρ * W) p p).re * f p.1 =
      ∑ i, ((star U * ptrace2 ρ * U) i i).re * f i := by
  dsimp only
  rw [← trace_diag_mul, ← trace_diag_mul, trace_rotate, trace_rotate]
  have hD : (diagonal fun p : n × m => (f p.1 : ℂ)) =
      diagonal (fun i => (f i : ℂ)) ⊗ₖ (1 : Matrix m m ℂ) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    simp
  rw [hD, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one,
    ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    (Unitary.mem_iff.mp hV).2, trace_kronecker_one]

private theorem diagonal_tensor_right (ρ : Matrix (n × m) (n × m) ℂ)
    {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (V : Matrix m m ℂ) (f : m → ℝ) :
    let W := U ⊗ₖ V
    ∑ p : n × m, ((star W * ρ * W) p p).re * f p.2 =
      ∑ j, ((star V * ptrace1 ρ * V) j j).re * f j := by
  dsimp only
  rw [← trace_diag_mul, ← trace_diag_mul, trace_rotate, trace_rotate]
  have hD : (diagonal fun p : n × m => (f p.2 : ℂ)) =
      (1 : Matrix n n ℂ) ⊗ₖ diagonal (fun j => (f j : ℂ)) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    simp
  rw [hD, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one,
    ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    (Unitary.mem_iff.mp hU).2, trace_one_kronecker]

private theorem diagonal_spectral {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    ((star (hA.eigenvectorUnitary : Matrix n n ℂ) * A *
      (hA.eigenvectorUnitary : Matrix n n ℂ)) i i).re = hA.eigenvalues i := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let R := diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hspec : A = U * R * star U := hA.spectral_theorem
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h : star U * A * U = R := by
    rw [hspec]
    calc
      _ = (star U * U) * R * (star U * U) := by simp only [mul_assoc]
      _ = _ := by rw [hU, one_mul, mul_one]
  change ((star U * A * U) i i).re = _
  rw [h]
  simp [R]

private theorem sum_eigenvalues_density {A : Matrix n n ℂ} (hA : IsDensityMatrix A) :
    ∑ i, hA.1.isHermitian.eigenvalues i = 1 := by
  have h := congrArg Complex.re hA.1.isHermitian.trace_eq_sum_eigenvalues
  change (A.trace).re = (∑ i, (hA.1.isHermitian.eigenvalues i : ℂ)).re at h
  simpa only [hA.2, Complex.one_re, Complex.re_sum, Complex.ofReal_re] using h.symm

omit [DecidableEq n] in
private theorem sum_row_weight {k : Type*} [Fintype k] (f : n → ℝ) (w : n × k → ℝ)
    (hw : ∀ i, ∑ j, w (i, j) = 1) : ∑ p, f p.1 * w p = ∑ i, f i := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hw, mul_one]

omit [DecidableEq n] in
private theorem sum_col_weight {k : Type*} [Fintype k] (f : k → ℝ) (w : n × k → ℝ)
    (hw : ∀ j, ∑ i, w (i, j) = 1) : ∑ p, f p.2 * w p = ∑ j, f j := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hw, mul_one]

private theorem zero_of_marginal_zero {k l : Type*} [Fintype k] [Fintype l] [DecidableEq l]
    (p : k → l) (w : k → ℝ) (v : l → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ f : l → ℝ, ∑ i, w i * f (p i) = ∑ j, v j * f j)
    (i : k) (hi : v (p i) = 0) : w i = 0 := by
  let f (j : l) : ℝ := if j = p i then 1 else 0
  have hs : ∑ j, w j * f (p j) = 0 := by
    rw [h]
    simp [f, hi, mul_ite]
  have hnonneg (j : k) : 0 ≤ w j * f (p j) := by
    apply mul_nonneg (hw j)
    unfold f
    split <;> norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnonneg j).1 hs i (Finset.mem_univ _)
  simpa [f] using hz

omit [DecidableEq n] [DecidableEq m] in
private theorem product_log_weight
    (d : (n × m) → ℝ) (a : n → ℝ) (b : m → ℝ)
    (hz : ∀ j, a j.1 * b j.2 = 0 → d j = 0)
    (ha : ∀ f : n → ℝ, ∑ j, d j * f j.1 = ∑ i, a i * f i)
    (hb : ∀ f : m → ℝ, ∑ j, d j * f j.2 = ∑ i, b i * f i) :
    ∑ j, d j * Real.log (a j.1 * b j.2) =
      (∑ i, a i * Real.log (a i)) + ∑ i, b i * Real.log (b i) := by
  rw [← ha (fun i => Real.log (a i)), ← hb (fun i => Real.log (b i)), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : a j.1 * b j.2 = 0
  · simp [hz j h]
  · rw [Real.log_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), mul_add]

end Matrix

end QEntropyRemainder

theorem solution {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (hρ : IsDensityMatrix ρ) :
    vnEntropy (ptrace2 ρ) + vnEntropy (ptrace1 ρ) - vnEntropy ρ ≥
        (1 / 2 : ℝ) * traceNorm (ρ - ptrace2 ρ ⊗ₖ ptrace1 ρ) ^ 2 ∧
      (vnEntropy (ptrace2 ρ) + vnEntropy (ptrace1 ρ) - vnEntropy ρ =
          (1 / 2 : ℝ) * traceNorm (ρ - ptrace2 ρ ⊗ₖ ptrace1 ρ) ^ 2 →
        vnEntropy (ptrace2 ρ) + vnEntropy (ptrace1 ρ) - vnEntropy ρ = 0) := by
  let A := ptrace2 ρ
  let B := ptrace1 ρ
  let σ := A ⊗ₖ B
  have hA : IsDensityMatrix A := ⟨ptrace2_posSemidef hρ.1, (trace_ptrace2 ρ).trans hρ.2⟩
  have hB : IsDensityMatrix B := ⟨ptrace1_posSemidef hρ.1, (trace_ptrace1 ρ).trans hρ.2⟩
  have hσ : σ.PosSemidef := hA.1.kronecker hB.1
  let N := ι × κ
  let U : Matrix N N ℂ := hρ.1.isHermitian.eigenvectorUnitary
  let V₁ : Matrix ι ι ℂ := hA.1.isHermitian.eigenvectorUnitary
  let V₂ : Matrix κ κ ℂ := hB.1.isHermitian.eigenvectorUnitary
  let V : Matrix N N ℂ := V₁ ⊗ₖ V₂
  have hU : U ∈ unitary (Matrix N N ℂ) := hρ.1.isHermitian.eigenvectorUnitary.property
  have hV₁ : V₁ ∈ unitary (Matrix ι ι ℂ) := hA.1.isHermitian.eigenvectorUnitary.property
  have hV₂ : V₂ ∈ unitary (Matrix κ κ ℂ) := hB.1.isHermitian.eigenvectorUnitary.property
  have hV : V ∈ unitary (Matrix N N ℂ) := Matrix.kronecker_mem_unitary hV₁ hV₂
  let r : N → ℝ := hρ.1.isHermitian.eigenvalues
  let a : ι → ℝ := hA.1.isHermitian.eigenvalues
  let b : κ → ℝ := hB.1.isHermitian.eigenvalues
  let s (j : N) := a j.1 * b j.2
  have hρform : ρ = U * diagonal (fun i => (r i : ℂ)) * star U := hρ.1.isHermitian.spectral_theorem
  have hAform : A = V₁ * diagonal (fun i => (a i : ℂ)) * star V₁ := hA.1.isHermitian.spectral_theorem
  have hBform : B = V₂ * diagonal (fun j => (b j : ℂ)) * star V₂ := hB.1.isHermitian.spectral_theorem
  have hσform : σ = V * diagonal (fun j => (s j : ℂ)) * star V := by
    unfold σ V
    rw [hAform, hBform, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
      Matrix.diagonal_kronecker_diagonal]
    simp only [s, Complex.ofReal_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]
    rfl
  have hr : ∀ i, 0 ≤ r i := hρ.1.eigenvalues_nonneg
  have hs (j : N) : 0 ≤ s j := mul_nonneg (hA.1.eigenvalues_nonneg _) (hB.1.eigenvalues_nonneg _)
  have hrtrace : ∑ i, r i = 1 := sum_eigenvalues_density hρ
  have hstrace : ∑ j, s j = 1 := by
    change ∑ j : ι × κ, a j.1 * b j.2 = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, show ∑ i, a i = 1 from sum_eigenvalues_density hA,
      show ∑ j, b j = 1 from sum_eigenvalues_density hB, one_mul]
  let C := star U * V
  let w (ij : N × N) := Complex.normSq (C ij.1 ij.2)
  have hC : C ∈ unitary (Matrix N N ℂ) := (unitary _).mul_mem (Unitary.star_mem hU) hV
  let d (j : N) := ((star V * ρ * V) j j).re
  have hd (j : N) : d j = ∑ i, r i * w (i, j) := diag_in_basis (V := V) hρform j
  have hdnn (j : N) : 0 ≤ d j := by
    rw [hd]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hr i) (Complex.normSq_nonneg _))
  have hleft (f : ι → ℝ) : ∑ j, d j * f j.1 = ∑ i, a i * f i := by
    calc
      _ = ∑ i, ((star V₁ * A * V₁) i i).re * f i := diagonal_tensor_left ρ V₁ hV₂ f
      _ = _ := by simp only [A, V₁, a, diagonal_spectral]
  have hright (f : κ → ℝ) : ∑ j, d j * f j.2 = ∑ i, b i * f i := by
    calc
      _ = ∑ i, ((star V₂ * B * V₂) i i).re * f i := diagonal_tensor_right ρ hV₁ V₂ f
      _ = _ := by simp only [B, V₂, b, diagonal_spectral]
  have hd0 (j : N) (hj : s j = 0) : d j = 0 := by
    rcases mul_eq_zero.mp hj with ha | hb
    · exact zero_of_marginal_zero Prod.fst d a hdnn hleft j ha
    · exact zero_of_marginal_zero Prod.snd d b hdnn hright j hb
  have hsupp (ij : N × N) (hj : s ij.2 = 0) : r ij.1 * w ij = 0 := by
    have hz := hd0 ij.2 hj
    rw [hd] at hz
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (hr i) (Complex.normSq_nonneg (C i ij.2)))).1 hz ij.1 (Finset.mem_univ _)
  have hlogprod : ∑ ij, (r ij.1 * Real.log (s ij.2)) * w ij =
      (∑ i, a i * Real.log (a i)) + ∑ i, b i * Real.log (b i) := by
    rw [← product_log_weight d a b hd0 hleft hright, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hd, Finset.sum_mul, mul_right_comm]
    rfl
  have hrow (i : N) : ∑ j, w (i, j) = 1 := row_normSq hC i
  have hcol (j : N) : ∑ i, w (i, j) = 1 := col_normSq hC j
  have hD : vnEntropy A + vnEntropy B - vnEntropy ρ =
      ∑ ij : N × N, (r ij.1 * (Real.log (r ij.1) - Real.log (s ij.2)) - r ij.1 + s ij.2) * w ij := by
    rw [vnEntropy, vnEntropy, vnEntropy, trace_entropy_spectral hA.1.isHermitian,
      trace_entropy_spectral hB.1.isHermitian, trace_entropy_spectral hρ.1.isHermitian]
    change -(∑ i, a i * Real.log (a i)) + -(∑ j, b j * Real.log (b j)) -
      -(∑ i, r i * Real.log (r i)) = _
    simp only [mul_sub, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hlogprod, sum_row_weight (fun i => r i * Real.log (r i)) w hrow,
      sum_row_weight r w hrow, sum_col_weight s w hcol, hrtrace, hstrace]
    ring
  obtain ⟨S, hS, hnorm⟩ := traceNorm_sign (hρ.1.isHermitian.sub hσ.isHermitian)
  let E := star V * S * U
  have hE : E ∈ unitary (Matrix N N ℂ) := (unitary _).mul_mem
    ((unitary _).mul_mem (Unitary.star_mem hV) hS) hU
  let e (ij : N × N) := Complex.normSq (E ij.2 ij.1)
  have he : ∑ ij : N × N, ((r ij.1 + 2 * s ij.2) / 3) * e ij = 1 := by
    simp only [add_div, add_mul, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    rw [sum_row_weight r e (col_normSq hE), sum_col_weight s e (row_normSq hE), hrtrace, hstrace]
    norm_num
  have hT : traceNorm (ρ - σ) = ∑ ij : N × N, (r ij.1 - s ij.2) * (C ij.1 ij.2 * E ij.2 ij.1).re := by
    rw [hnorm, Fintype.sum_prod_type]
    have h := trace_mixed hU hV r s S
    rwa [← hρform, ← hσform] at h
  have hgap := weighted_bound (fun ij : N × N => r ij.1) (fun ij : N × N => s ij.2)
    (fun ij => C ij.1 ij.2) (fun ij => E ij.2 ij.1) (fun ij => hr ij.1) (fun ij => hs ij.2) hsupp he
  dsimp only at hgap
  rw [← hT, ← hD] at hgap
  change (1 / 2 : ℝ) * traceNorm (ρ - σ) ^ 2 ≤ vnEntropy A + vnEntropy B - vnEntropy ρ ∧ _
  constructor
  · linarith only [hgap.1]
  · intro h
    change vnEntropy A + vnEntropy B - vnEntropy ρ = (1 / 2 : ℝ) * traceNorm (ρ - σ) ^ 2 at h
    have hzero : traceNorm (ρ - σ) = 0 := by
      by_contra hn
      linarith only [hgap.2 hn, h]
    simpa [hzero] using h
