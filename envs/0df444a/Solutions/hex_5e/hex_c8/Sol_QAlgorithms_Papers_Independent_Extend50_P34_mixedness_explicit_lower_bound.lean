-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P34.mixedness_explicit_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T02:37:30.843899+00:00
-- url     : https://prove2.me/submissions/e3bb0d9e-49b9-4754-83d5-5742feee2db2

import Definitions.hex_0f.hex_a7.Def_QAlgorithms_Papers_Independent_Extend50_P34

noncomputable section

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P34
open QAlgorithms.Papers.Independent.Support50.P38 (tv)

namespace MixednessLowerBound

open Finset

private def sign (b : Bool) : ℝ := if b then 1 else -1

private lemma cosh_nonneg (x : ℝ) : 0 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  positivity

private lemma cosh_sq_sub_one_bound (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 3 / 5) :
    Real.exp (Real.cosh t ^ 2 - 1) < 3 / 2 := by
  have hp := (abs_sub_le_iff.mp (Real.exp_bound (x := (3/5 : ℝ)) (n := 8)
    (by norm_num) (by norm_num))).1
  have hm := (abs_sub_le_iff.mp (Real.exp_bound (x := (-3/5 : ℝ)) (n := 8)
    (by norm_num) (by norm_num))).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at hp hm
  have hc : Real.cosh (3/5) ≤ (1185466/1000000 : ℝ) := by
    rw [Real.cosh_eq]
    linarith
  have htcosh : Real.cosh t ≤ Real.cosh (3/5) := Real.cosh_le_cosh.mpr (by
    rw [abs_of_nonneg ht, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3/5)]
    exact ht')
  have harg : Real.cosh t ^ 2 - 1 ≤ (4054/10000 : ℝ) := by
    calc
      _ ≤ (1185466/1000000 : ℝ)^2 - 1 := by
        gcongr
        exact htcosh.trans hc
      _ ≤ _ := by norm_num
  have hu := Real.exp_bound' (x := (4054/10000 : ℝ)) (n := 8)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hu
  exact (Real.exp_le_exp.mpr harg).trans_lt (by linarith)

private lemma agreeing_perms_card {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)) :
    ((univ : Finset (Equiv.Perm (Fin m))).filter (fun τ => ∀ i ∈ s, τ i = σ i)).card =
      (m - s.card).factorial := by
  classical
  let undo (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) := τ.trans σ.symm
  have hundo (τ : {τ : Equiv.Perm (Fin m) // ∀ i ∈ s, τ i = σ i})
      (i : Fin m) : undo τ.val i ∉ s ↔ i ∉ s := by
    change (σ.symm (τ.val i) ∉ s) ↔ i ∉ s
    constructor
    · exact fun h hi => h (by simpa [τ.property i hi] using hi)
    · intro hi hback
      have h := τ.property _ hback
      have heq : σ.symm (τ.val i) = i := τ.val.injective (by simpa using h)
      exact hi (heq ▸ hback)
  let e : Equiv.Perm {i : Fin m // i ∉ s} ≃
      {τ : Equiv.Perm (Fin m) // ∀ i ∈ s, τ i = σ i} :=
    { toFun := fun p => ⟨p.ofSubtype.trans σ, fun i hi => by
        change σ (p.ofSubtype i) = σ i
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem p (show ¬ i ∉ s from not_not_intro hi)]⟩
      invFun := fun τ => (undo τ.val).subtypePerm (hundo τ)
      left_inv := by
        intro p
        apply Equiv.ext
        intro i
        apply Subtype.ext
        change σ.symm (σ (p.ofSubtype i.val)) = (p i).val
        rw [σ.symm_apply_apply, Equiv.Perm.ofSubtype_apply_of_mem p i.property]
      right_inv := by
        intro τ
        apply Subtype.ext
        apply Equiv.ext
        intro i
        change σ (((undo τ.val).subtypePerm (hundo τ)).ofSubtype i) = τ.val i
        by_cases hi : i ∈ s
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem ((undo τ.val).subtypePerm (hundo τ))
            (show ¬ i ∉ s from not_not_intro hi),
            τ.property i hi]
        · rw [Equiv.Perm.ofSubtype_apply_of_mem ((undo τ.val).subtypePerm (hundo τ)) hi]
          change σ (σ.symm (τ.val i)) = τ.val i
          exact σ.apply_symm_apply _ }
  have h := Fintype.card_congr e.symm
  simpa [Fintype.card_subtype, Fintype.card_perm, filter_not, Finset.card_sdiff] using h

/-- Expand the product over subsets of coincident edges in two matchings. -/
private lemma perm_overlap_sum {m : ℕ} (σ : Equiv.Perm (Fin m)) (a : ℝ) (ha : 0 ≤ a) :
    (∑ τ : Equiv.Perm (Fin m), ∏ i : Fin m, (1 + if τ i = σ i then a else 0)) ≤
      (m.factorial : ℝ) * Real.exp a := by
  classical
  calc
    _ = ∑ s ∈ (univ : Finset (Fin m)).powerset,
        ∑ τ : Equiv.Perm (Fin m), if ∀ i ∈ s, τ i = σ i then a ^ s.card else 0 := by
      simp_rw [Finset.prod_one_add]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun s _ => sum_congr rfl fun τ _ => ?_
      split_ifs with hs
      · rw [prod_congr rfl (fun i hi => if_pos (hs i hi)), prod_const]
      · push Not at hs
        exact prod_eq_zero hs.choose_spec.1 (if_neg hs.choose_spec.2)
    _ = ∑ s ∈ (univ : Finset (Fin m)).powerset,
        ((m - s.card).factorial : ℝ) * a ^ s.card := by
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, agreeing_perms_card]
    _ = (m.factorial : ℝ) * ∑ k ∈ range (m + 1), a ^ k / (k.factorial : ℝ) := by
      rw [Finset.sum_powerset_apply_card (fun k => ((m-k).factorial : ℝ) * a ^ k),
        card_univ, Fintype.card_fin, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have h := Nat.choose_mul_factorial_mul_factorial (n := m) (k := k) (by simpa using hk)
      have h' : (m.choose k : ℝ) * k.factorial * (m - k).factorial = m.factorial := by
        exact_mod_cast h
      have hk' : (k.factorial : ℝ) ≠ 0 := by positivity
      rw [nsmul_eq_mul, ← h']
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg ha _) (by positivity)

private abbrev Ensemble (m : ℕ) := Equiv.Perm (Fin m) × (Fin m → Bool) × (Fin m → Bool)

private def coincidences {m : ℕ} (x y : Ensemble m) : ℝ :=
  ∑ i : Fin m, if y.1 i = x.1 i then
    sign (x.2.1 i) * sign (y.2.1 i) + sign (x.2.2 i) * sign (y.2.2 i) else 0

private lemma sum_sign (t : ℝ) (b : Bool) :
    (∑ c : Bool, Real.exp (t * (sign b * sign c))) = 2 * Real.cosh t := by
  cases b <;> simp [sign, Real.cosh_eq, add_comm] <;> ring

private lemma sum_phases {m : ℕ} (x : Ensemble m) (τ : Equiv.Perm (Fin m)) (t : ℝ) :
    (∑ y : (Fin m → Bool) × (Fin m → Bool), Real.exp (t * coincidences x (τ, y))) =
      (2 ^ m : ℝ) ^ 2 *
        ∏ i : Fin m, (1 + if τ i = x.1 i then Real.cosh t ^ 2 - 1 else 0) := by
  classical
  let f (i : Fin m) (p : Bool × Bool) := Real.exp
    (t * if τ i = x.1 i then sign (x.2.1 i) * sign p.1 + sign (x.2.2 i) * sign p.2 else 0)
  have hsplit (i : Fin m) : (∑ p, f i p) =
      4 * (1 + if τ i = x.1 i then Real.cosh t ^ 2 - 1 else 0) := by
    by_cases hi : τ i = x.1 i
    · simp only [f, hi, if_true, mul_add, Real.exp_add, Fintype.sum_prod_type,
        ← Finset.mul_sum, ← Finset.sum_mul, sum_sign]
      ring
    · simp [f, hi]
  let e : ((Fin m → Bool) × (Fin m → Bool)) ≃ (Fin m → Bool × Bool) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun p => (fun i => (p i).1, fun i => (p i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ p : Fin m → Bool × Bool, ∏ i, f i (p i) := by
      apply Fintype.sum_equiv e
      intro y
      simp [f, e, coincidences, Finset.mul_sum, Real.exp_sum]
    _ = ∏ i, ∑ p, f i p := by
      simpa only [Fintype.piFinset_univ] using
        (Finset.sum_prod_piFinset (univ : Finset (Bool × Bool)) f)
    _ = _ := by
      simp_rw [hsplit]
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      congr 1
      rw [← pow_mul, mul_comm m 2, pow_mul]
      norm_num

private lemma total_overlap {m : ℕ} (x : Ensemble m) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 3/5) :
    (∑ y : Ensemble m, Real.exp (t * coincidences x y)) <
      (Fintype.card (Ensemble m) : ℝ) * (3/2) := by
  classical
  have ha : 0 ≤ Real.cosh t ^ 2 - 1 := by nlinarith [Real.one_le_cosh t]
  have hp := perm_overlap_sum x.1 (Real.cosh t ^ 2 - 1) ha
  calc
    _ = (2 ^ m : ℝ)^2 * ∑ τ : Equiv.Perm (Fin m),
        ∏ i : Fin m, (1 + if τ i = x.1 i then Real.cosh t ^ 2 - 1 else 0) := by
      rw [Fintype.sum_prod_type]
      simp_rw [sum_phases, ← mul_sum]
    _ ≤ (2 ^ m : ℝ)^2 * ((m.factorial : ℝ) * Real.exp (Real.cosh t ^ 2 - 1)) := by
      gcongr
    _ < _ := by
      simp only [Ensemble, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_two, ← mul_assoc, mul_comm (m.factorial : ℝ) (2 ^ m * 2 ^ m)]
      have h := mul_lt_mul_of_pos_left (cosh_sq_sub_one_bound t ht ht')
        (show 0 < (2 ^ m : ℝ) * 2 ^ m * m.factorial by positivity)
      simpa only [mul_assoc] using h

private def phase (b c : Bool) : ℂ := ⟨sign b / Real.sqrt 2, sign c / Real.sqrt 2⟩

private lemma phase_inner (b c b' c' : Bool) :
    (phase b c * star (phase b' c')).re = (sign b * sign b' + sign c * sign c') / 2 := by
  change (phase b c * (starRingEnd ℂ) (phase b' c')).re = _
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, phase]
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  simp only [mul_neg, sub_neg_eq_add, div_mul_div_comm, hs]
  ring

private lemma phase_unit (b c : Bool) : phase b c * star (phase b c) = 1 := by
  apply Complex.ext
  · rw [phase_inner]
    cases b <;> cases c <;> norm_num [sign]
  · change (phase b c * (starRingEnd ℂ) (phase b c)).im = _
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im]
    ring

private def monomial {m : ℕ} (x : Ensemble m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => if x.1 i = j then phase (x.2.1 i) (x.2.2 i) else 0

private lemma monomial_mul_adj_apply {m : ℕ} (x y : Ensemble m) (i j : Fin m) :
    (monomial x * (monomial y)ᴴ) i j = if y.1 j = x.1 i then
      phase (x.2.1 i) (x.2.2 i) * star (phase (y.2.1 j) (y.2.2 j)) else 0 := by
  classical
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, monomial, Matrix.of_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, mem_univ, if_true]
  split_ifs <;> simp

private lemma monomial_mul_adj {m : ℕ} (x : Ensemble m) : monomial x * (monomial x)ᴴ = 1 := by
  ext i j
  rw [monomial_mul_adj_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, if_pos rfl, phase_unit]
  · simp [h, Ne.symm h]

private def block {m : ℕ} (x : Ensemble m) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  Matrix.fromBlocks 0 (monomial x) (monomial x)ᴴ 0

private lemma block_herm {m : ℕ} (x : Ensemble m) : (block x).IsHermitian := by
  change (block x)ᴴ = block x
  simp [block, Matrix.fromBlocks_conjTranspose]

private lemma block_mul_self {m : ℕ} (x : Ensemble m) : block x * block x = 1 := by
  have h := monomial_mul_adj x
  have h' : (monomial x)ᴴ * monomial x = 1 := mul_eq_one_comm.mp h
  simp [block, Matrix.fromBlocks_multiply, h, h', Matrix.fromBlocks_one]

private lemma block_tr {m : ℕ} (x : Ensemble m) : (block x).trace = 0 := by
  simp [Matrix.trace, Fintype.sum_sum_type, block]

private lemma block_overlap {m : ℕ} (x y : Ensemble m) :
    (block x * block y).trace.re = coincidences x y := by
  have h : ((monomial x)ᴴ * monomial y).trace.re =
      (monomial x * (monomial y)ᴴ).trace.re := by
    have ht := congrArg Complex.re (Matrix.trace_conjTranspose ((monomial x)ᴴ * monomial y))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm] at ht
    exact ht.symm
  unfold block
  rw [Matrix.fromBlocks_multiply]
  simp only [zero_mul, add_zero, mul_zero, zero_add]
  have ht (A B : Matrix (Fin m) (Fin m) ℂ) (C D : Matrix (Fin m) (Fin m) ℂ) :
      (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [ht, Complex.add_re, h]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, monomial_mul_adj_apply, ← sum_add_distrib,
    coincidences]
  refine sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [phase_inner]
    ring
  · simp

private def perturbation {m : ℕ} (x : Ensemble m) : Matrix (Fin (m+m)) (Fin (m+m)) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m+m)) (block x)

private lemma trace_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (A : Matrix ι ι ℂ) : (Matrix.reindex e e A).trace = A.trace := by
  exact Equiv.sum_comp e.symm (fun i => A i i)

private lemma perturbation_herm {m : ℕ} (x : Ensemble m) : (perturbation x).IsHermitian := by
  change (Matrix.reindex _ _ (block x)).IsHermitian
  exact (block_herm x).submatrix _

private lemma perturbation_sq {m : ℕ} (x : Ensemble m) : perturbation x * perturbation x = 1 := by
  rw [perturbation, ← map_mul, block_mul_self, map_one]

private lemma perturbation_tr {m : ℕ} (x : Ensemble m) : (perturbation x).trace = 0 := by
  unfold perturbation
  exact (trace_reindex _ _).trans (block_tr x)

private lemma perturbation_overlap {m : ℕ} (x y : Ensemble m) :
    (perturbation x * perturbation y).trace.re = coincidences x y := by
  unfold perturbation
  rw [← map_mul]
  exact congrArg Complex.re (trace_reindex _ _) |>.trans (block_overlap x y)

open Matrix

private def state {d : ℕ} (epsilon : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((1 / d : ℝ) : ℂ) • 1 + ((2 * epsilon / d : ℝ) : ℂ) • A

private lemma herm_state {d : ℕ} (epsilon : ℝ) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) : (state epsilon A).IsHermitian :=
  (isHermitian_one.smul (by simp [IsSelfAdjoint])).add (hA.smul (by simp [IsSelfAdjoint]))

private lemma eigen_centered {d : ℕ} (epsilon : ℝ) (he : 0 ≤ epsilon)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hAsq : A * A = 1)
    (i : Fin d) : |(herm_state epsilon hA).eigenvalues i - 1 / d| = 2 * epsilon / d := by
  let ρ := state epsilon A
  let hρ : ρ.IsHermitian := herm_state epsilon hA
  let c : ℝ := 1 / d
  let r : ℝ := 2 * epsilon / d
  let U := Unitary.conjStarAlgAut ℂ (Matrix (Fin d) (Fin d) ℂ) hρ.eigenvectorUnitary
  let Λ := diagonal fun j => (hρ.eigenvalues j : ℂ)
  have hdiag : U Λ = ρ := hρ.spectral_theorem.symm
  have hcenter : U (Λ - (c : ℂ) • 1) = (r : ℂ) • A := by
    rw [map_sub, map_smul, map_one, hdiag]
    change (c : ℂ) • 1 + (r : ℂ) • A - (c : ℂ) • 1 = (r : ℂ) • A
    abel
  have hsquare : (Λ - (c : ℂ) • 1) * (Λ - (c : ℂ) • 1) = ((r*r : ℝ) : ℂ) • 1 := by
    apply U.injective
    change U _ = U _
    rw [map_mul, hcenter, map_smul, map_one, smul_mul_assoc, mul_smul_comm, hAsq, smul_smul]
    simp
  have hΛ : Λ - (c : ℂ) • 1 = diagonal (fun j => ((hρ.eigenvalues j - c : ℝ) : ℂ)) := by
    ext j k
    by_cases hjk : j = k
    · subst k
      simp [Λ]
    · simp [Λ, hjk, Matrix.diagonal_apply_ne]
  rw [hΛ, diagonal_mul_diagonal] at hsquare
  have heq := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (M i i).re) hsquare
  have heq' : (hρ.eigenvalues i - c)^2 = r^2 := by
    simpa [pow_two, ← Complex.ofReal_mul] using heq
  change |hρ.eigenvalues i - c| = r
  rw [← abs_of_nonneg (show 0 ≤ r by dsimp [r]; positivity)]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp heq'

private lemma density_state {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 ≤ epsilon)
    (he' : epsilon ≤ 1 / 2) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hAsq : A * A = 1) (hAtr : A.trace = 0) :
    IsDensityMatrix (state epsilon A) := by
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨(herm_state epsilon hA).posSemidef_iff_eigenvalues_nonneg.mpr ?_, ?_⟩
  · intro i
    have h := (abs_le.mp (eigen_centered epsilon he hA hAsq i).le).1
    have hc : 2 * epsilon / (d : ℝ) ≤ 1 / d := by gcongr; linarith
    change 0 ≤ (herm_state epsilon hA).eigenvalues i
    linarith
  · simp [state, hAtr, hdc]

private lemma spectrum_state_dist {d : ℕ} (epsilon : ℝ) (he : 0 ≤ epsilon)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hAsq : A * A = 1) (i : Fin d) :
    |decreasingSpectrum (state epsilon A) i - unif d i| = 2 * epsilon / d := by
  let hρ := herm_state epsilon hA
  unfold decreasingSpectrum ascEigenvalues unif
  rw [dif_pos hρ]
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
  let j := (Fin.cast (Fintype.card_fin d).symm i.rev).rev
  simpa only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply, e, j] using
    (eigen_centered epsilon he hA hAsq (e j))

private lemma far_state {d : ℕ} (hd : 0 < d) (epsilon : ℝ) (he : 0 ≤ epsilon)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hAsq : A * A = 1) :
    Far {unif d} epsilon (decreasingSpectrum (state epsilon A)) := by
  intro q hq
  have hq' : q = unif d := hq
  subst q
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [tv, spectrum_state_dist epsilon he hA hAsq, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  apply le_of_eq
  field_simp

private lemma uniform_spectrum {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hAsq : A * A = 1) :
    decreasingSpectrum (state 0 A) = unif d := by
  funext i
  have hi := spectrum_state_dist 0 (by norm_num) hA hAsq i
  simpa [sub_eq_zero] using hi

private lemma piKron_mul {d : ℕ} (n : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    piKron n (A * B) = piKron n A * piKron n B := by
  ext x y
  simp only [piKron, Matrix.mul_apply, Matrix.of_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

private lemma trace_piKron {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (piKron n A).trace = A.trace ^ n := by
  simp only [Matrix.trace, Matrix.diag_apply, piKron, Matrix.of_apply, Fintype.sum_pow]

private lemma piKron_adj {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (piKron n A)ᴴ = piKron n Aᴴ := by
  ext x y
  simp [piKron]

private lemma piKron_psd {d n : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    (piKron n A).PosSemidef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.star_eq_conjTranspose, piKron_mul, ← piKron_adj]
  exact posSemidef_conjTranspose_mul_self _

private lemma trace_mul_psd {I : Type*} [Fintype I] [DecidableEq I] {X Y : Matrix I I ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [Matrix.star_eq_conjTranspose, mul_assoc, Matrix.trace_mul_comm Cᴴ (C * Y)]
  exact (Complex.nonneg_iff.mp (hY.mul_mul_conjTranspose_same C).trace_nonneg).1

private lemma uniform_tensor {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    piKron n (state 0 A) = ((1 / (d : ℝ)^n : ℝ) : ℂ) • 1 := by
  ext x y
  simp [piKron, state, Matrix.one_apply, Fintype.prod_ite_zero, funext_iff]

section TracePairing

variable {I : Type*} [Fintype I]

private def pairing (X Y : Matrix I I ℂ) : ℝ := (X * Y).trace.re

private lemma pairing_comm (X Y : Matrix I I ℂ) : pairing X Y = pairing Y X := by
  simp only [pairing, trace_mul_comm X Y]

private lemma pairing_add_left (X Y Z : Matrix I I ℂ) :
    pairing (X + Y) Z = pairing X Z + pairing Y Z := by
  simp [pairing, add_mul]

private lemma pairing_sub_left (X Y Z : Matrix I I ℂ) :
    pairing (X - Y) Z = pairing X Z - pairing Y Z := by
  simp [pairing, sub_mul]

private lemma pairing_smul_left (r : ℝ) (X Y : Matrix I I ℂ) :
    pairing ((r : ℂ) • X) Y = r * pairing X Y := by
  simp [pairing, smul_mul_assoc]

private lemma pairing_add_right (X Y Z : Matrix I I ℂ) :
    pairing X (Y + Z) = pairing X Y + pairing X Z := by
  rw [pairing_comm X, pairing_add_left, pairing_comm Y, pairing_comm Z]

private lemma pairing_sub_right (X Y Z : Matrix I I ℂ) :
    pairing X (Y - Z) = pairing X Y - pairing X Z := by
  rw [pairing_comm X, pairing_sub_left, pairing_comm Y, pairing_comm Z]

private lemma pairing_smul_right (r : ℝ) (X Y : Matrix I I ℂ) :
    pairing X ((r : ℂ) • Y) = r * pairing X Y := by
  rw [pairing_comm X, pairing_smul_left, pairing_comm Y]

private lemma pairing_sum_left {J : Type*} (s : Finset J) (X : J → Matrix I I ℂ)
    (Y : Matrix I I ℂ) : pairing (∑ j ∈ s, X j) Y = ∑ j ∈ s, pairing (X j) Y := by
  simp [pairing, sum_mul, trace_sum, Complex.re_sum]

private lemma pairing_sum_right {J : Type*} (s : Finset J) (X : Matrix I I ℂ)
    (Y : J → Matrix I I ℂ) : pairing X (∑ j ∈ s, Y j) = ∑ j ∈ s, pairing X (Y j) := by
  simp [pairing, mul_sum, trace_sum, Complex.re_sum]

variable [DecidableEq I]

private lemma pairing_one_left (X : Matrix I I ℂ) : pairing 1 X = X.trace.re := by
  simp [pairing]

private lemma pairing_one_right (X : Matrix I I ℂ) : pairing X 1 = X.trace.re := by
  simp [pairing]

omit [DecidableEq I] in
private lemma pairing_self_nonneg {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    0 ≤ pairing X X := by
  have h := posSemidef_conjTranspose_mul_self X
  change Xᴴ = X at hX
  rw [hX] at h
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

omit [DecidableEq I] in
private lemma pairing_cauchy {X Y : Matrix I I ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    pairing X Y ^ 2 ≤ pairing X X * pairing Y Y := by
  have h : discrim (pairing X X) (2 * pairing X Y) (pairing Y Y) ≤ 0 := by
    apply discrim_le_zero
    intro r
    have hr := pairing_self_nonneg ((hX.smul (k := (r : ℂ)) (by simp [IsSelfAdjoint])).add hY)
    simp only [pairing_add_left, pairing_add_right, pairing_smul_left, pairing_smul_right,
      pairing_comm Y X] at hr
    linarith only [hr]
  unfold discrim at h
  nlinarith

end TracePairing

private lemma state_overlap {d : ℕ} (hd : 0 < d) (epsilon : ℝ)
    (A B : Matrix (Fin d) (Fin d) ℂ) (hA : A.trace = 0) (hB : B.trace = 0) :
    (d : ℝ) * pairing (state epsilon A) (state epsilon B) =
      1 + (4 * epsilon^2 / d) * (A * B).trace.re := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold state
  simp only [pairing_add_left, pairing_add_right, pairing_smul_left, pairing_smul_right]
  simp only [pairing_one_left, pairing_one_right, hA, hB, trace_one, Fintype.card_fin, Complex.natCast_re,
    Complex.zero_re, mul_zero, zero_add, add_zero]
  unfold pairing
  field_simp
  ring

private lemma tensor_overlap {d n : ℕ} (hd : 0 < d) (epsilon : ℝ)
    (A B : Matrix (Fin d) (Fin d) ℂ) (hA : A.trace = 0) (hB : B.trace = 0)
    (hρ : (state epsilon A).PosSemidef) (hσ : (state epsilon B).PosSemidef) :
    (d : ℝ)^n * pairing (piKron n (state epsilon A)) (piKron n (state epsilon B)) ≤
      Real.exp ((4 * n * epsilon ^ 2 / d) * (A * B).trace.re) := by
  unfold pairing
  rw [← piKron_mul, trace_piKron]
  let z := (state epsilon A * state epsilon B).trace
  have hz : 0 ≤ z := by
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
    rw [Matrix.star_eq_conjTranspose] at hC
    dsimp [z]
    rw [hC, mul_assoc, Matrix.trace_mul_comm Cᴴ (C * state epsilon B)]
    exact (hσ.mul_mul_conjTranspose_same C).trace_nonneg
  have hreal : (z.re : ℂ) = z := by
    apply Complex.ext
    · simp
    · simpa using (Complex.nonneg_iff.mp hz).2
  change (d : ℝ)^n * (z^n).re ≤ _
  rw [← hreal, ← Complex.ofReal_pow, Complex.ofReal_re, ← mul_pow]
  change ((d : ℝ) * pairing (state epsilon A) (state epsilon B))^n ≤ _
  rw [state_overlap hd epsilon A B hA hB]
  have hb : 0 ≤ 1 + (4 * epsilon^2 / d) * (A * B).trace.re := by
    rw [← state_overlap hd epsilon A B hA hB]
    exact mul_nonneg (by positivity) (Complex.nonneg_iff.mp hz).1
  calc
    _ ≤ (Real.exp ((4 * epsilon^2 / d) * (A * B).trace.re))^n := by
      apply pow_le_pow_left₀ hb
      simpa [add_comm] using Real.add_one_le_exp ((4 * epsilon^2 / d) * (A * B).trace.re)
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- A two-outcome effect with probabilities at least 2/3 and at most 1/3
forces a squared Hilbert–Schmidt divergence of at least 1/2. -/
private lemma tester_gap {I : Type*} [Fintype I] [DecidableEq I] {D : ℝ}
    (hD : 0 < D) (hcard : (Fintype.card I : ℝ) = D)
    (M R : Matrix I I ℂ) (hM : IsEffect M) (hR : R.IsHermitian) (htr : R.trace.re = 1)
    (hy : 2/3 ≤ pairing M (((D⁻¹ : ℝ) : ℂ) • 1)) (hn : pairing M R ≤ 1/3) :
    3/2 ≤ D * pairing R R := by
  let p := pairing M ((↑(D⁻¹) : ℂ) • 1)
  have hptr : p = D⁻¹ * M.trace.re := by simp [p, pairing_smul_right, pairing_one_right]
  have hptr' : M.trace.re = D * p := by
    rw [hptr, ← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]
  have hp : 2/3 ≤ p := hy
  have hgap : 1/3 ≤ p - pairing M R := by linarith
  have hMM : pairing M M ≤ M.trace.re := by
    have h := trace_mul_psd hM.1 hM.2
    change 0 ≤ pairing M (1 - M) at h
    simpa only [pairing_sub_right, pairing_one_right, sub_nonneg] using h
  let C : Matrix I I ℂ := M - (p : ℂ) • 1
  let V : Matrix I I ℂ := R - (↑(D⁻¹) : ℂ) • 1
  have hC : C.IsHermitian := hM.1.isHermitian.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hV : V.IsHermitian := hR.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hOne : pairing (1 : Matrix I I ℂ) 1 = D := by
    simp [pairing, hcard]
  have hCC : pairing C C ≤ D * (2/9) := by
    calc
      pairing C C = pairing M M - D * p^2 := by
        simp only [C, pairing_sub_left, pairing_sub_right, pairing_smul_left, pairing_smul_right]
        rw [hOne, pairing_one_left, pairing_one_right, hptr']
        ring
      _ ≤ D * (p - p^2) := by rw [hptr'] at hMM; linarith
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        nlinarith [mul_nonneg (show 0 ≤ p - 2/3 by linarith)
          (show 0 ≤ p - 1/3 by linarith)]
  have hVV : pairing V V = pairing R R - D⁻¹ := by
    simp only [V, pairing_sub_left, pairing_sub_right, pairing_smul_left, pairing_smul_right]
    rw [hOne, pairing_one_left, pairing_one_right, htr]
    field_simp
    ring
  have hCV : pairing C V = pairing M R - p := by
    simp only [C, V, pairing_sub_left, pairing_sub_right, pairing_smul_left, pairing_smul_right]
    rw [hOne, pairing_one_left, pairing_one_right, htr, hptr']
    field_simp
    ring
  have hsq : (1/3 : ℝ)^2 ≤ pairing C V ^ 2 := by
    rw [hCV]
    calc
      _ ≤ (p - pairing M R)^2 := pow_le_pow_left₀ (by norm_num) hgap 2
      _ = _ := by ring
  have htotal := hsq.trans ((pairing_cauchy hC hV).trans
    (mul_le_mul_of_nonneg_right hCC (pairing_self_nonneg hV)))
  rw [hVV, mul_comm D, mul_assoc, mul_sub, mul_inv_cancel₀ hD.ne'] at htotal
  linarith

private lemma even_dimension_bound (m n : ℕ) (hd : 0 < m + m)
    (epsilon : ℝ) (he : 0 < epsilon) (he1 : epsilon ≤ 1/2)
    (hTest : QuantumTestable (m+m) n {unif (m+m)} epsilon) :
    (15/100 : ℝ)*(m+m : ℕ)/epsilon^2 ≤ n := by
  classical
  let d := m+m
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let I := Fin n → Fin d
  let D : ℝ := (d : ℝ)^n
  have hD : 0 < D := by positivity
  have hcard : (Fintype.card I : ℝ) = D := by simp [I, D]
  let K : ℝ := Fintype.card (Ensemble m)
  have hK : 0 < K := by
    dsimp [K]
    exact_mod_cast Fintype.card_pos (α := Ensemble m)
  let A : Ensemble m → Matrix (Fin d) (Fin d) ℂ := perturbation
  have hA (x : Ensemble m) : (A x).IsHermitian := perturbation_herm x
  have hAsq (x : Ensemble m) : A x * A x = 1 := perturbation_sq x
  have hAtr (x : Ensemble m) : (A x).trace = 0 := perturbation_tr x
  let x0 : Ensemble m := (1, fun _ => true, fun _ => true)
  let T (x : Ensemble m) : Matrix I I ℂ := piKron n (state epsilon (A x))
  have ρdens (x : Ensemble m) : IsDensityMatrix (state epsilon (A x)) :=
    density_state hd he.le he1 (hA x) (hAsq x) (hAtr x)
  have Tpos (x : Ensemble m) : (T x).PosSemidef := piKron_psd (ρdens x).1
  have Ttr (x : Ensemble m) : (T x).trace = 1 := by
    unfold T
    rw [trace_piKron, (ρdens x).2, one_pow]
  let R : Matrix I I ℂ := ((K⁻¹ : ℝ) : ℂ) • ∑ x, T x
  have Rpos : R.PosSemidef := by
    refine Matrix.PosSemidef.smul ?_ ?_
    · exact Matrix.posSemidef_sum Finset.univ (fun x _ => Tpos x)
    · exact Complex.nonneg_iff.mpr ⟨by simpa using (inv_nonneg.mpr hK.le), by simp⟩
  have Rtr : R.trace.re = 1 := by
    simp only [R, trace_smul, trace_sum, Ttr, sum_const, card_univ, nsmul_eq_mul, mul_one,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.natCast_re]
    exact inv_mul_cancel₀ hK.ne'
  obtain ⟨M, hM, htest⟩ := hTest
  have hyes : 2/3 ≤ pairing M ((↑(D⁻¹) : ℂ) • 1) := by
    have hy := (htest _ (density_state hd (epsilon := 0) (by norm_num) (by norm_num)
      (hA x0) (hAsq x0) (hAtr x0))).1 (by rw [uniform_spectrum (hA x0) (hAsq x0)]; simp [d])
    change 2/3 ≤ pairing M (piKron n (state 0 (A x0))) at hy
    rw [uniform_tensor, one_div] at hy
    exact hy
  have hno (x : Ensemble m) : pairing M (T x) ≤ 1/3 :=
    (htest _ (ρdens x)).2 (far_state hd epsilon he.le (hA x) (hAsq x))
  have hnoR : pairing M R ≤ 1/3 := by
    simp only [R, pairing_smul_right, pairing_sum_right]
    calc
      _ ≤ K⁻¹ * ∑ _ : Ensemble m, (1/3 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hno x) (inv_nonneg.mpr hK.le)
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc];
                  rw [inv_mul_cancel₀ hK.ne', one_mul]
  by_contra! hsmall
  have ht : 0 ≤ 4 * (n : ℝ) * epsilon^2 / d := by positivity
  have ht' : 4 * (n : ℝ) * epsilon^2 / d ≤ 3/5 := by
    have hn := (lt_div_iff₀ (sq_pos_of_pos he)).mp hsmall
    apply (div_le_iff₀ hd').mpr
    change (n : ℝ) * epsilon^2 < (15/100 : ℝ) * d at hn
    linarith
  have hsum (x : Ensemble m) : (∑ y, D * pairing (T x) (T y)) < K * (3/2) := by
    apply lt_of_le_of_lt (sum_le_sum _) (total_overlap x _ ht ht')
    intro y _
    have h := tensor_overlap (n := n) hd epsilon (A x) (A y) (hAtr x) (hAtr y)
      (ρdens x).1 (ρdens y).1
    rwa [perturbation_overlap x y] at h
  have hlt : D * pairing R R < 3/2 := by
    have hs : (∑ x : Ensemble m, ∑ y : Ensemble m, D * pairing (T x) (T y)) <
        K * (K * (3/2)) := by
      simpa only [sum_const, card_univ, nsmul_eq_mul] using
        (sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => hsum x))
    calc
      _ = (K⁻¹ * K⁻¹) * ∑ x : Ensemble m, ∑ y : Ensemble m, D * pairing (T x) (T y) := by
        dsimp only [R]
        rw [pairing_smul_left, pairing_smul_right, pairing_sum_left]
        simp_rw [pairing_sum_right, ← mul_sum]
        ring
      _ < (K⁻¹ * K⁻¹) * (K * (K * (3/2))) := mul_lt_mul_of_pos_left hs (by positivity)
      _ = _ := by field_simp
  exact (not_lt_of_ge (tester_gap hD hcard M R hM Rpos.isHermitian Rtr hyes hnoR)) hlt

end MixednessLowerBound

theorem solution
    (d n : ℕ) (hd : 0 < d) (heven : Even d)
    (epsilon : ℝ) (he : 0 < epsilon) (he1 : epsilon ≤ 1/2)
    (hTest : QuantumTestable d n {unif d} epsilon) :
    (15/100 : ℝ)*d/epsilon^2 ≤ n := by
  obtain ⟨m, rfl⟩ := heven
  exact MixednessLowerBound.even_dimension_bound m n hd epsilon he he1 hTest
