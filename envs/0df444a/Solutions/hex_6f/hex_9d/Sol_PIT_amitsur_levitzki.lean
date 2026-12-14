-- Prove2me | solution 1 for PIT.amitsur_levitzki
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:12:18.159559+00:00
-- url     : https://prove2.me/submissions/88dbf0c3-b5fe-4ffc-bd06-da3bba1e5f82

import Mathlib
import Definitions.hex_50.hex_5c.Def_PIT_Identities

open PIT

open Polynomial Matrix

namespace P2M_6f9d5186

section Newton

variable {C : Type*} [CommRing C] {n : ℕ}

theorem derivative_charmatrix_entry (Y : Matrix (Fin n) (Fin n) C) (i j : Fin n) :
    derivative (charmatrix Y i j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [charmatrix_apply_eq]
  · simp [h]

/-- Jacobi's formula for the characteristic matrix. -/
theorem derivative_charpoly (Y : Matrix (Fin n) (Fin n) C) :
    derivative Y.charpoly = trace (adjugate (charmatrix Y)) := by
  classical
  have hd : ∀ (u : ℤˣ) (p : C[X]), derivative (u • p) = u • derivative p := fun u p => by
    rw [Units.smul_def, Units.smul_def, map_zsmul]
  rw [Matrix.charpoly, Matrix.det_apply]
  simp only [trace, diag, adjugate_apply, Matrix.det_apply]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hd, derivative_prod_finset, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [derivative_charmatrix_entry]
  by_cases hσ : σ a = a
  · rw [if_pos hσ, mul_one, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    rw [hσ, updateRow_self, Pi.single_eq_same, one_mul]
    refine Finset.prod_congr rfl fun b hb => ?_
    have hb' : σ b ≠ a := by
      intro h
      apply (Finset.mem_erase.mp hb).1
      exact σ.injective (h.trans hσ.symm)
    rw [updateRow_ne hb']
  · rw [if_neg hσ, mul_zero]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ (σ.symm a))
    have hne : σ.symm a ≠ a := by
      intro h; apply hσ; conv_lhs => rw [← h]; simp
    rw [Equiv.apply_symm_apply, updateRow_self, Pi.single_eq_of_ne hne]

/-- The polynomial matrix `∑ᵢ aᵢ ∑_{j<i} X^j Y^{i-1-j}`, which equals `adj (X - Y)`. -/
noncomputable def adjPoly (Y : Matrix (Fin n) (Fin n) C) : Matrix (Fin n) (Fin n) C[X] :=
  ∑ i ∈ Finset.range (Y.charpoly.natDegree + 1),
    Polynomial.C (Y.charpoly.coeff i) • ∑ j ∈ Finset.range i,
      (scalar (Fin n) (X : C[X])) ^ j * ((Polynomial.C : C →+* C[X]).mapMatrix Y) ^ (i - 1 - j)

theorem charmatrix_mul_adjPoly (Y : Matrix (Fin n) (Fin n) C) :
    charmatrix Y * adjPoly Y = Y.charpoly • (1 : Matrix (Fin n) (Fin n) C[X]) := by
  have hcomm : Commute (scalar (Fin n) (X : C[X])) ((Polynomial.C : C →+* C[X]).mapMatrix Y) :=
    scalar_commute _ (fun r => Commute.all _ r) _
  unfold adjPoly
  rw [Finset.mul_sum]
  simp_rw [Matrix.mul_smul]
  rw [charmatrix]
  simp_rw [hcomm.mul_geom_sum₂, smul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ i ∈ Finset.range (Y.charpoly.natDegree + 1),
      Polynomial.C (Y.charpoly.coeff i) • (scalar (Fin n) (X : C[X])) ^ i =
      Y.charpoly • (1 : Matrix (Fin n) (Fin n) C[X]) := by
    conv_rhs => rw [Y.charpoly.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_pow, scalar_apply, mul_smul, smul_one_eq_diagonal]
  have h2 : ∑ i ∈ Finset.range (Y.charpoly.natDegree + 1),
      Polynomial.C (Y.charpoly.coeff i) • ((Polynomial.C : C →+* C[X]).mapMatrix Y) ^ i = 0 := by
    have hCH := aeval_self_charpoly Y
    rw [aeval_eq_sum_range] at hCH
    have := congrArg (Polynomial.C : C →+* C[X]).mapMatrix hCH
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_pow]
    ext a b
    simp
  rw [h1, h2, sub_zero]

theorem adjugate_charmatrix (Y : Matrix (Fin n) (Fin n) C) :
    adjugate (charmatrix Y) = adjPoly Y := by
  have h1 : charmatrix Y * (adjPoly Y - adjugate (charmatrix Y)) = 0 := by
    rw [Matrix.mul_sub, charmatrix_mul_adjPoly, mul_adjugate, Matrix.charpoly, sub_self]
  have h2 : Y.charpoly • (adjPoly Y - adjugate (charmatrix Y)) = 0 := by
    have : adjugate (charmatrix Y) * charmatrix Y * (adjPoly Y - adjugate (charmatrix Y)) = 0 := by
      rw [Matrix.mul_assoc, h1, Matrix.mul_zero]
    rwa [adjugate_mul, Matrix.smul_mul, Matrix.one_mul, ← Matrix.charpoly] at this
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun h2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
  have := (Monic.mul_right_eq_zero_iff (charpoly_monic Y)).mp this
  rw [Matrix.sub_apply, sub_eq_zero] at this
  exact this.symm

theorem trace_scalar_pow_mul (a : C[X]) (j : ℕ) (N : Matrix (Fin n) (Fin n) C[X]) :
    trace ((scalar (Fin n) a) ^ j * N) = a ^ j * trace N := by
  rw [← map_pow, scalar_apply, ← smul_eq_diagonal_mul, trace_smul, smul_eq_mul]

theorem trace_mapMatrix_pow (Y : Matrix (Fin n) (Fin n) C) (m : ℕ) :
    trace (((Polynomial.C : C →+* C[X]).mapMatrix Y) ^ m) = Polynomial.C (trace (Y ^ m)) := by
  rw [← map_pow, RingHom.mapMatrix_apply, AddMonoidHom.map_trace]

theorem trace_adjPoly (Y : Matrix (Fin n) (Fin n) C) (htr : ∀ k : ℕ, 1 ≤ k → trace (Y ^ k) = 0) :
    trace (adjPoly Y) = ∑ i ∈ Finset.range Y.charpoly.natDegree,
      Polynomial.C (Y.charpoly.coeff (i + 1) * n) * X ^ i := by
  unfold adjPoly
  rw [trace_sum, Finset.sum_range_succ']
  simp only [Finset.range_zero, Finset.sum_empty, smul_zero, trace_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_smul, trace_sum, Finset.sum_eq_single i]
  · rw [trace_scalar_pow_mul, trace_mapMatrix_pow, show i + 1 - 1 - i = 0 by omega, pow_zero,
      trace_one, Fintype.card_fin, smul_eq_mul, map_mul]
    ring
  · intro j hj hji
    have hj' : j < i := by
      have := Finset.mem_range.mp hj; omega
    rw [trace_scalar_pow_mul, trace_mapMatrix_pow, htr _ (by omega), map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Newton's identities in the form needed: a matrix over a commutative ring in which `1, …, n`
are invertible, all of whose power traces vanish, satisfies `Y ^ n = 0`. -/
theorem pow_eq_zero_of_trace_pow (Y : Matrix (Fin n) (Fin n) C)
    (hinv : ∀ k : ℕ, 1 ≤ k → k ≤ n → IsUnit (k : C))
    (htr : ∀ k : ℕ, 1 ≤ k → trace (Y ^ k) = 0) : Y ^ n = 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact Subsingleton.elim _ _
  rcases subsingleton_or_nontrivial C with hC | hC
  · exact Subsingleton.elim _ _
  have hdeg : Y.charpoly.natDegree = n := by simp
  have hder := derivative_charpoly Y
  rw [adjugate_charmatrix, trace_adjPoly Y htr, hdeg] at hder
  have hcoeff : ∀ k, k + 1 < n → Y.charpoly.coeff (k + 1) = 0 := by
    intro k hk
    have h1 := congrArg (fun p => Polynomial.coeff p k) hder
    simp only [coeff_derivative, finsetSum_coeff, coeff_C_mul_X_pow] at h1
    rw [Finset.sum_eq_single k] at h1
    · rw [if_pos rfl] at h1
      have hu := hinv (n - (k + 1)) (by omega) (by omega)
      have h2 : ((n - (k + 1) : ℕ) : C) * Y.charpoly.coeff (k + 1) = 0 := by
        rw [Nat.cast_sub (by omega : k + 1 ≤ n)]
        push_cast at h1 ⊢
        linear_combination -h1
      exact hu.mul_right_eq_zero.mp h2
    · intro b _ hb; rw [if_neg (Ne.symm hb)]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hCH := aeval_self_charpoly Y
  rw [aeval_eq_sum_range, hdeg] at hCH
  have h0 : Y.charpoly.coeff 0 = 0 := by
    have h1 := congrArg trace hCH
    rw [trace_sum, trace_zero, Finset.sum_range_succ'] at h1
    rw [Finset.sum_eq_zero (fun i _ => by rw [trace_smul, htr _ (by omega), smul_zero]),
      zero_add, pow_zero, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at h1
    exact (hinv n (by omega) le_rfl).mul_left_eq_zero.mp h1
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add] at hCH
  · have hlead : Y.charpoly.coeff n = 1 := by
      have h1 := (charpoly_monic Y).leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg] at h1
    rwa [hlead, one_smul] at hCH
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    rcases i with _ | k
    · rw [h0, zero_smul]
    · rw [hcoeff k hi', zero_smul]

end Newton

section Rosset

variable {R : Type*} [CommRing R] {n m : ℕ}

/-- The standard polynomial evaluated on matrices. -/
noncomputable def std (m : ℕ) (B : Fin m → Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • (List.ofFn (fun i => B (σ i))).prod

/-- The generators of the exterior algebra. -/
noncomputable def gen (R : Type*) [CommRing R] {m : ℕ} (k : Fin m) :
    ExteriorAlgebra R (Fin m → R) :=
  ExteriorAlgebra.ι R (Pi.single k (1 : R))

/-- Rosset's matrix `X = ∑ₖ Aₖ eₖ`. -/
noncomputable def bigX (A : Fin m → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (ExteriorAlgebra R (Fin m → R)) :=
  ∑ k, gen R k • (A k).map (algebraMap R _)

theorem smul_map_mul_smul {E : Type*} [Ring E] [Algebra R E] (e f : E)
    (M : Matrix (Fin n) (Fin n) R) (N : Matrix (Fin n) (Fin n) E) :
    (e • M.map (algebraMap R E)) * (f • N) = (e * f) • (M.map (algebraMap R E) * N) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, ← mul_assoc (algebraMap R E (M i l)) f, Algebra.commutes]
  simp only [mul_assoc]

theorem pow_bigX (A : Fin m → Matrix (Fin n) (Fin n) R) (p : ℕ) :
    (bigX A) ^ p = ∑ w : Fin p → Fin m,
      ExteriorAlgebra.ιMulti R p (fun i => (Pi.single (w i) (1 : R) : Fin m → R)) •
        ((List.ofFn fun i => A (w i)).prod).map (algebraMap R _) := by
  induction p with
  | zero =>
    simp [Matrix.map_one]
  | succ p ih =>
    rw [pow_succ', ih, bigX, Finset.sum_mul]
    simp_rw [Finset.mul_sum, gen, smul_map_mul_smul]
    rw [← (Fin.consEquiv fun _ => Fin m).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero,
      List.ofFn_succ, Fin.cons_succ, List.prod_cons, Matrix.map_mul]
    rfl

theorem pow_bigX_top (A : Fin m → Matrix (Fin n) (Fin n) R) :
    (bigX A) ^ m = ExteriorAlgebra.ιMulti R m (fun i => (Pi.single i (1 : R) : Fin m → R)) •
        (std m A).map (algebraMap R _) := by
  classical
  rw [pow_bigX]
  set F : (Fin m → Fin m) → Matrix (Fin n) (Fin n) (ExteriorAlgebra R (Fin m → R)) := fun w =>
    ExteriorAlgebra.ιMulti R m (fun i => (Pi.single (w i) (1 : R) : Fin m → R)) •
        ((List.ofFn fun i => A (w i)).prod).map (algebraMap R _) with hF
  have hsub : (Finset.univ.map ⟨fun σ : Equiv.Perm (Fin m) => (σ : Fin m → Fin m),
      DFunLike.coe_injective⟩) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub, Finset.sum_map]
  · simp only [Function.Embedding.coeFn_mk]
    rw [std, ← (algebraMap R (ExteriorAlgebra R (Fin m → R))).mapMatrix_apply, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : (fun i => (Pi.single (σ i) (1 : R) : Fin m → R)) =
        (fun i => (Pi.single i (1 : R) : Fin m → R)) ∘ σ := rfl
    rw [h1, AlternatingMap.map_perm, map_zsmul, RingHom.mapMatrix_apply]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Units.smul_def]
    rw [smul_mul_assoc, mul_smul_comm]
  · intro w _ hw
    have hni : ¬ Function.Injective w := by
      intro hinj
      apply hw
      refine Finset.mem_map.mpr ⟨Equiv.ofBijective w (Finite.injective_iff_bijective.mp hinj),
        Finset.mem_univ _, rfl⟩
    have h0 : ExteriorAlgebra.ιMulti R m (fun i => (Pi.single (w i) (1 : R) : Fin m → R)) = 0 := by
      apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
      intro hv
      apply hni
      intro a b hab
      exact hv (by simp only [hab])
    simp only [h0, zero_smul]

theorem ofFn_finRotate_prod {M : Type*} [Monoid M] (p : ℕ) (g : Fin (p + 1) → M) :
    (List.ofFn (fun i => g (finRotate (p + 1) i))).prod =
      (List.ofFn fun i : Fin p => g i.succ).prod * g 0 := by
  rw [List.ofFn_succ', List.prod_concat, finRotate_last]
  congr 3
  funext i
  rw [finRotate_apply, Fin.coeSucc_eq_succ]

theorem trace_ofFn_finRotate (p : ℕ) (g : Fin (p + 1) → Matrix (Fin n) (Fin n) R) :
    trace (List.ofFn (fun i => g (finRotate (p + 1) i))).prod = trace (List.ofFn g).prod := by
  rw [ofFn_finRotate_prod, List.ofFn_succ, List.prod_cons, Matrix.trace_mul_comm]

theorem trace_pow_bigX_eq_zero (A : Fin m → Matrix (Fin n) (Fin n) R) (h2 : IsUnit (2 : R))
    (q : ℕ) (hq : 1 ≤ q) : trace ((bigX A) ^ (2 * q)) = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, 2 * q = p + 1 := ⟨2 * q - 1, by omega⟩
  have hodd : Odd p := ⟨q - 1, by omega⟩
  rw [hp, pow_bigX, trace_sum]
  set f : (Fin (p + 1) → Fin m) → ExteriorAlgebra R (Fin m → R) := fun w =>
    trace (ExteriorAlgebra.ιMulti R (p + 1) (fun i => (Pi.single (w i) (1 : R) : Fin m → R)) •
        ((List.ofFn fun i => A (w i)).prod).map (algebraMap R _)) with hf
  have hrot : ∀ w, f (w ∘ finRotate (p + 1)) = - f w := by
    intro w
    simp only [hf, trace_smul, smul_eq_mul]
    have h1 : (fun i => (Pi.single ((w ∘ finRotate (p + 1)) i) (1 : R) : Fin m → R)) =
        (fun i => (Pi.single (w i) (1 : R) : Fin m → R)) ∘ finRotate (p + 1) := rfl
    rw [h1, AlternatingMap.map_perm, sign_finRotate, Nat.add_sub_cancel, hodd.neg_one_pow]
    rw [← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace]
    simp only [Function.comp_apply]
    rw [trace_ofFn_finRotate p (fun i => A (w i))]
    simp [Units.smul_def]
  have hS : ∑ w, f w = - ∑ w, f w := by
    conv_lhs => rw [← (Equiv.arrowCongr (finRotate (p + 1)).symm (Equiv.refl (Fin m))).sum_comp]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← hrot]
    rfl
  have h2E : IsUnit (2 : ExteriorAlgebra R (Fin m → R)) := by
    simpa only [map_ofNat] using h2.map (algebraMap R (ExteriorAlgebra R (Fin m → R)))
  have h3 : (2 : ExteriorAlgebra R (Fin m → R)) * ∑ w, f w = 0 := by
    rw [two_mul]
    nth_rewrite 1 [hS]
    rw [neg_add_cancel]
  exact h2E.mul_right_eq_zero.mp h3

theorem gen_anticomm (k l : Fin m) : gen R k * gen R l = -(gen R l * gen R k) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

theorem gen_pair_commute (i j k : Fin m) : Commute (gen R i * gen R j) (gen R k) := by
  show gen R i * gen R j * gen R k = gen R k * (gen R i * gen R j)
  rw [mul_assoc, gen_anticomm j k, mul_neg, ← mul_assoc, gen_anticomm i k, neg_mul, neg_neg,
    mul_assoc]

theorem gen_pairs_comm :
    ∀ a ∈ Set.range (fun p : Fin m × Fin m => gen R p.1 * gen R p.2),
    ∀ b ∈ Set.range (fun p : Fin m × Fin m => gen R p.1 * gen R p.2), a * b = b * a := by
  rintro _ ⟨⟨i, j⟩, rfl⟩ _ ⟨⟨k, l⟩, rfl⟩
  exact ((gen_pair_commute i j k).mul_right (gen_pair_commute i j l)).eq

theorem bigX_apply (A : Fin m → Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    bigX A i j = ∑ k, gen R k * algebraMap R _ (A k i j) := by
  simp [bigX, Matrix.sum_apply]

theorem bigX_sq_mem (A : Fin m → Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (bigX A * bigX A) i j ∈
      Algebra.adjoin R (Set.range (fun p : Fin m × Fin m => gen R p.1 * gen R p.2)) := by
  rw [Matrix.mul_apply]
  refine Subalgebra.sum_mem _ fun l _ => ?_
  rw [bigX_apply, bigX_apply, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun k _ => ?_
  rw [Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun k' _ => ?_
  have h : gen R k * algebraMap R _ (A k i l) * (gen R k' * algebraMap R _ (A k' l j)) =
      algebraMap R _ (A k i l * A k' l j) * (gen R k * gen R k') := by
    have e1 : gen R k * algebraMap R (ExteriorAlgebra R (Fin m → R)) (A k i l) =
        algebraMap R _ (A k i l) * gen R k := (Algebra.commutes _ _).symm
    have e2 : gen R k * gen R k' * algebraMap R (ExteriorAlgebra R (Fin m → R)) (A k' l j) =
        algebraMap R _ (A k' l j) * (gen R k * gen R k') := (Algebra.commutes _ _).symm
    rw [map_mul, e1, mul_assoc, ← mul_assoc (gen R k), e2, ← mul_assoc]
  rw [h]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Algebra.subset_adjoin ⟨(k, k'), rfl⟩)

theorem eq_zero_of_mul_ιMulti (s : R)
    (h : algebraMap R (ExteriorAlgebra R (Fin m → R)) s *
      ExteriorAlgebra.ιMulti R m (fun i => (Pi.single i (1 : R) : Fin m → R)) = 0) : s = 0 := by
  have h' : s • exteriorPower.ιMulti R m (fun i => (Pi.single i (1 : R) : Fin m → R)) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_smul, exteriorPower.ιMulti_apply_coe, Algebra.smul_def, h]
    rfl
  have h2 := congrArg
    (exteriorPower.alternatingMapToDual R (Fin m → R) m (fun j => LinearMap.proj j)) h'
  rw [map_smul, exteriorPower.alternatingMapToDual_apply_ιMulti, map_zero] at h2
  have hdet : (Matrix.of fun i j =>
      (LinearMap.proj j : (Fin m → R) →ₗ[R] R) (Pi.single i (1 : R))) = 1 := by
    ext i j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hdet, Matrix.det_one, smul_eq_mul, mul_one] at h2
  exact h2

end Rosset

theorem AL_rat {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ)
    (A : Fin (2 * n) → Matrix (Fin n) (Fin n) R) : std (2 * n) A = 0 := by
  have hunitR : ∀ k : ℕ, k ≠ 0 → IsUnit (k : R) := by
    intro k hk
    have : IsUnit ((k : ℚ)) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hk)
    simpa only [map_natCast] using this.map (algebraMap ℚ R)
  set S := Algebra.adjoin R
      (Set.range (fun p : Fin (2 * n) × Fin (2 * n) => gen R p.1 * gen R p.2)) with hSdef
  have hSc : ∀ a b : S, a * b = b * a := fun a b =>
    (Algebra.isMulCommutative_adjoin R gen_pairs_comm).is_comm.comm a b
  letI instS : CommRing S := { S.toRing with mul_comm := hSc }
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin n) (Fin n) S,
      S.val.toRingHom.mapMatrix Y = bigX A * bigX A :=
    ⟨Matrix.of fun i j => ⟨(bigX A * bigX A) i j, bigX_sq_mem A i j⟩, by ext i j; rfl⟩
  have htrY : ∀ k : ℕ, 1 ≤ k → trace (Y ^ k) = 0 := by
    intro k hk
    apply Subtype.val_injective
    have h1 : S.val (trace (Y ^ k)) = trace ((S.val.toRingHom.mapMatrix Y) ^ k) := by
      rw [← map_pow, RingHom.mapMatrix_apply, AddMonoidHom.map_trace S.val]
      rfl
    have h2 : trace ((S.val.toRingHom.mapMatrix Y) ^ k) = 0 := by
      rw [hY, ← sq, ← pow_mul, trace_pow_bigX_eq_zero A (hunitR 2 (by norm_num)) k hk]
    exact h1.trans (h2.trans (map_zero S.val).symm)
  have hinv : ∀ k : ℕ, 1 ≤ k → k ≤ n → IsUnit (k : S) := by
    intro k hk _
    simpa only [map_natCast] using (hunitR k (by omega)).map (algebraMap R S)
  have hYn := pow_eq_zero_of_trace_pow Y hinv htrY
  have hX : bigX A ^ (2 * n) = 0 := by
    rw [pow_mul, sq, ← hY, ← map_pow, hYn, map_zero]
  rw [pow_bigX_top] at hX
  ext i j
  apply eq_zero_of_mul_ιMulti
  have h := congrFun (congrFun hX i) j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.zero_apply] at h
  rw [Algebra.commutes]
  exact h

theorem std_map {R S : Type*} [CommRing R] [CommRing S] {n m : ℕ} (f : R →+* S)
    (B : Fin m → Matrix (Fin n) (Fin n) R) :
    f.mapMatrix (std m B) = std m (fun k => f.mapMatrix (B k)) := by
  simp only [std, map_sum, map_zsmul, map_list_prod, List.map_ofFn]
  rfl

theorem AL_comm (K : Type*) [CommRing K] (n : ℕ) (A : Fin (2 * n) → Matrix (Fin n) (Fin n) K) :
    std (2 * n) A = 0 := by
  let G : Fin (2 * n) → Matrix (Fin n) (Fin n) (MvPolynomial (Fin (2 * n) × Fin n × Fin n) ℤ) :=
    fun k => Matrix.of fun i j => MvPolynomial.X (k, i, j)
  have hinj : Function.Injective (MvPolynomial.map (Int.castRingHom ℚ) :
      MvPolynomial (Fin (2 * n) × Fin n × Fin n) ℤ →
        MvPolynomial (Fin (2 * n) × Fin n × Fin n) ℚ) :=
    MvPolynomial.map_injective _ Int.cast_injective
  have hG : std (2 * n) G = 0 := by
    have h1 := AL_rat n (fun k => (MvPolynomial.map (Int.castRingHom ℚ)).mapMatrix (G k))
    rw [← std_map] at h1
    refine Matrix.ext fun i j => ?_
    have h2 := congrFun (congrFun h1 i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply] at h2
    exact hinj (h2.trans (map_zero _).symm)
  have hA : A = fun k => (MvPolynomial.eval₂Hom (Int.castRingHom K)
      (fun p : Fin (2 * n) × Fin n × Fin n => A p.1 p.2.1 p.2.2)).mapMatrix (G k) := by
    funext k; ext i j; simp [G]
  rw [hA, ← std_map, hG, map_zero]

theorem lift_standardPoly (K : Type) [Field K] (n : ℕ) (f : ℕ → Matrix (Fin n) (Fin n) K)
    (m : ℕ) : FreeAlgebra.lift K f (PIT.standardPoly K m) = std m (fun i => f i) := by
  simp only [PIT.standardPoly, std, map_sum, map_smul, map_list_prod, List.map_map]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Int.cast_smul_eq_zsmul, List.ofFn_eq_map]
  congr 2
  congr 1
  funext i
  simp

end P2M_6f9d5186

theorem solution (K : Type) [Field K] (n : ℕ) :
    IsPolynomialIdentity K (Matrix (Fin n) (Fin n) K) (standardPoly K (2 * n)) := by
  intro f
  rw [P2M_6f9d5186.lift_standardPoly]
  exact P2M_6f9d5186.AL_comm K n _
