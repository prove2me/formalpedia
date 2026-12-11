-- Prove2me | solution 1 for Golovanov2026ParallelSum.cyclic_rank_one_nilpotent
-- status  : ACCEPTED   (prove)
-- author  : @intro_user0204
-- created : 2026-12-11T16:22:40.518149+00:00
-- url     : https://prove2.me/submissions/abd8508f-0f09-4585-b80d-08375f6ee29c

import Mathlib

/-!
# Rank-one correction to a nilpotent matrix (Golovanov, Theorem 3.1, cyclic case)

This file proves the "cyclic characteristic-polynomial prescription" step of the proof of
Theorem 3.1 in

Y. Golovanov, *Parallel sums of nilpotent elements: exact realization and structured
eigenvalue splitting*, arXiv:2611.33877 (2026), Section 3.

Let `A` be a `k × k` matrix over a field `F` and `v` a cyclic column: the vectors
`v, Av, …, A^{k-1}v` are linearly independent.  Then there is a row `ξ` such that
`A + v ξ` is nilpotent.  The proof follows the paper:

* the vector `w = adj(X·1 − A) · v` of polynomials satisfies `(X·1 − A) w = χ_A v`;
* the columns of `w` in descending powers of `X` are `v, (A+a₁)v, …,`
  a triangular change from `v, Av, …, A^{k-1}v`; hence `ξ ↦ ξ ⬝ w` is an isomorphism
  onto the polynomials of degree `< k`;
* the rank-one determinant identity
  `det (B + vecMulVec u w) = det B + w ⬝ᵥ (adjugate B *ᵥ u)`
  (proved here for an arbitrary commutative ring and finite index type) then gives
  `det (X·1 − A − v ξ) = χ_A − ξ ⬝ w = X^k`;
* Cayley–Hamilton gives `(A + v ξ)^k = 0`.

The theorem is stated over an arbitrary field (in particular, no `Infinite F` hypothesis is
needed) and is independent of the mission's `Definitions` module.
-/

open Matrix Polynomial
open scoped BigOperators

namespace Golovanov2026ParallelSum

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-! ### The rank-one determinant identity

`det (M + u wᵀ) = det M + w ⬝ adj(M) u`, for an arbitrary commutative ring.  Mathlib has
this only under the extra hypothesis that `M.det` is a unit (see
`Matrix.det_add_replicateCol_mul_replicateRow`); the proof below uses the first-order
expansion of the determinant as a multilinear map in the rows. -/

theorem det_add_vecMulVec (M : Matrix n n R) (u w : n → R) :
    (M + vecMulVec u w).det = M.det + w ⬝ᵥ (M.adjugate *ᵥ u) := by
  classical
  let f : MultilinearMap R (fun _ : n => (n → R)) R :=
    (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).toMultilinearMap
  have hf : ∀ rows : n → (n → R), f rows = (Matrix.of rows).det := fun rows => rfl
  let x : n → (n → R) := fun i => M i
  let h : n → (n → R) := fun i => u i • w
  have hx : Matrix.of (x + h) = M + vecMulVec u w := by
    ext i j
    simp [x, h, vecMulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hgoal : (M + vecMulVec u w).det = f (x + h) := by
    rw [← hx, hf]
  rw [hgoal]
  have hmain := MultilinearMap.map_add_eq_map_add_linearDeriv_add f x h
  rw [hmain]
  have hxdet : f x = M.det := by
    rw [hf]
    rfl
  have hsecond : (f.linearDeriv x) h = ∑ i, u i * (M.updateRow i w).det := by
    rw [MultilinearMap.linearDeriv_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hupd : Matrix.of (Function.update x i (h i)) = M.updateRow i (u i • w) := by
      ext a b
      by_cases ha : a = i
      · subst ha; simp [x, h, Function.update, Matrix.updateRow]
      · simp [x, h, Function.update, Matrix.updateRow, ha]
    rw [hf, hupd, Matrix.det_updateRow_smul]
  have hthird : (∑ s ∈ (Finset.univ : Finset (Finset n)).filter (fun s => 2 ≤ s.card), f (s.piecewise h x)) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    rw [Finset.mem_filter] at hs
    obtain ⟨-, hs2⟩ := hs
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    have hfac : f (s.piecewise h x) =
        (∏ i ∈ s, u i) • f (s.piecewise (fun _ => w) x) := by
      have := MultilinearMap.map_piecewise_smul f u (s.piecewise (fun _ => w) x) s
      convert this using 2
      ext k
      by_cases hk : k ∈ s
      · simp [h, hk]
      · simp [h, hk]
    rw [hfac]
    have hzero : f (s.piecewise (fun _ => w) x) = 0 := by
      rw [hf]
      apply Matrix.det_zero_of_row_eq hij
      funext k
      simp only [Matrix.of_apply]
      rw [Finset.piecewise_eq_of_mem s (fun _ => w) x hi,
        Finset.piecewise_eq_of_mem s (fun _ => w) x hj]
    rw [hzero, smul_zero]
  have hsum2 : ∑ i, u i * (M.updateRow i w).det = w ⬝ᵥ (M.adjugate *ᵥ u) := by
    have hrow : ∀ i, (M.updateRow i w).det = ∑ j, M.adjugate j i * w j := by
      intro i
      rw [← Matrix.cramer_transpose_apply]
      rw [Matrix.cramer_eq_adjugate_mulVec]
      have h : Mᵀ.adjugate = M.adjugateᵀ := (Matrix.adjugate_transpose M).symm
      rw [h]
      simp [mulVec, dotProduct, mul_comm]
    simp_rw [hrow]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hxdet, hsecond, hthird, hsum2]
  abel

variable {F : Type*} [Field F] {k : ℕ}

/-! ### The adjugate vector and its coefficient map -/

/-- The vector `adj(X·1 - A) · v`, whose coefficients in `X` are the triangular
transforms of `v, Av, …, A^{k-1}v`. -/
noncomputable def cyclicVector (A : Matrix (Fin k) (Fin k) F) (v : Fin k → F) : Fin k → F[X] :=
  (charmatrix A).adjugate *ᵥ (fun i => Polynomial.C (v i))

lemma charmatrix_mulVec_cyclicVector (A : Matrix (Fin k) (Fin k) F) (v : Fin k → F) :
    (charmatrix A) *ᵥ (cyclicVector A v) = charpoly A • (fun i => Polynomial.C (v i)) := by
  rw [cyclicVector, Matrix.mulVec_mulVec, Matrix.mul_adjugate]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

lemma X_mul_cyclicVector (A : Matrix (Fin k) (Fin k) F) (v : Fin k → F) :
    (fun i => Polynomial.X * cyclicVector A v i) =
      A.map Polynomial.C *ᵥ (cyclicVector A v) + charpoly A • (fun i => Polynomial.C (v i)) := by
  have hB := charmatrix_mulVec_cyclicVector A v
  have hB' : (Matrix.scalar (Fin k) (Polynomial.X : F[X]) - (Polynomial.C : F →+* F[X]).mapMatrix A) *ᵥ (cyclicVector A v)
      = charpoly A • (fun i => Polynomial.C (v i)) := hB
  rw [Matrix.sub_mulVec] at hB'
  have hScalar : (Matrix.scalar (Fin k) (Polynomial.X : F[X])) *ᵥ (cyclicVector A v) = fun i => Polynomial.X * cyclicVector A v i := by
    funext i
    rw [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have hMap : (Polynomial.C : F →+* F[X]).mapMatrix A = A.map Polynomial.C := by
    rw [RingHom.mapMatrix_apply]
  rw [hScalar, hMap, sub_eq_iff_eq_add, add_comm] at hB'
  exact hB'

lemma natDegree_cyclicVector_lt (A : Matrix (Fin k) (Fin k) F) (v : Fin k → F) (hk : 1 ≤ k) :
    ∀ i, (cyclicVector A v i).natDegree < k := by
  classical
  by_contra hcon
  simp only [not_forall, not_lt] at hcon
  obtain ⟨i₁, hi₁⟩ := hcon
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k)) Finset.univ_nonempty
    (fun i => (cyclicVector A v i).natDegree)
  set D := (cyclicVector A v i₀).natDegree with hD
  have hsup : (Finset.univ.sup fun i => (cyclicVector A v i).natDegree) = D := by
    rw [hD]
    exact hi₀
  have hDk : k ≤ D := by
    rw [← hsup]
    exact le_trans hi₁ (Finset.le_sup (f := fun i => (cyclicVector A v i).natDegree) (Finset.mem_univ i₁))
  have hDmem : ∀ j, (cyclicVector A v j).natDegree ≤ D := by
    intro j
    rw [← hsup]
    exact Finset.le_sup (f := fun i => (cyclicVector A v i).natDegree) (Finset.mem_univ j)
  have hcoeff := congrArg (fun p : Fin k → F[X] => (p i₀).coeff (D+1)) (X_mul_cyclicVector A v)
  have hLHS : ((fun i => Polynomial.X * cyclicVector A v i) i₀).coeff (D+1) = (cyclicVector A v i₀).leadingCoeff := by
    show (Polynomial.X * cyclicVector A v i₀).coeff (D+1) = _
    rw [Polynomial.coeff_X_mul, hD, Polynomial.coeff_natDegree]
  have h1 : ((A.map Polynomial.C *ᵥ (cyclicVector A v)) i₀).coeff (D+1) = 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    rw [Polynomial.coeff_C_mul]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (hDmem j) (Nat.lt_succ_self D)), mul_zero]
  have h2 : ((charpoly A • (fun i => Polynomial.C (v i))) i₀).coeff (D+1) = 0 := by
    rw [Pi.smul_apply, smul_eq_mul, Polynomial.coeff_eq_zero_of_natDegree_lt]
    calc (charpoly A * Polynomial.C (v i₀)).natDegree
        ≤ (charpoly A).natDegree + (Polynomial.C (v i₀)).natDegree := Polynomial.natDegree_mul_le
      _ = k := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Polynomial.natDegree_C, add_zero]
      _ ≤ D := hDk
      _ < D + 1 := Nat.lt_succ_self D
  have hRHS : ((A.map Polynomial.C *ᵥ (cyclicVector A v) + charpoly A • (fun i => Polynomial.C (v i))) i₀).coeff (D+1) = 0 := by
    rw [Pi.add_apply, Polynomial.coeff_add, h1, h2, add_zero]
  rw [hLHS, hRHS] at hcoeff
  have hne : cyclicVector A v i₀ ≠ 0 := by
    intro hzero
    rw [hzero] at hD
    simp at hD
    omega
  exact (Polynomial.leadingCoeff_ne_zero.mpr hne) hcoeff

/-- The linear functional `ξ ↦ ξ ⬝ᵥ adj(X·1 − A)v`. -/
noncomputable def Lmap (A : Matrix (Fin k) (Fin k) F) (v : Fin k → F) (ξ : Fin k → F) : F[X] :=
  ∑ i, Polynomial.C (ξ i) * cyclicVector A v i

lemma Lmap_eq_dot (A : Matrix (Fin k) (Fin k) F) (v : Fin k → F) (ξ : Fin k → F) :
    Lmap A v ξ = (fun i => Polynomial.C (ξ i)) ⬝ᵥ cyclicVector A v := by
  simp [Lmap, dotProduct]

lemma Lmap_X (A : Matrix (Fin k) (Fin k) F) (v : Fin k → F) (ξ : Fin k → F) :
    Polynomial.X * Lmap A v ξ = Lmap A v (Aᵀ *ᵥ ξ) + charpoly A * Polynomial.C (ξ ⬝ᵥ v) := by
  have hvec : (fun i => Polynomial.C (ξ i)) ᵥ* (A.map Polynomial.C)
      = (A.map Polynomial.C)ᵀ *ᵥ (fun i => Polynomial.C (ξ i)) := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hmapvec : (fun i => Polynomial.C ((Aᵀ *ᵥ ξ) i)) = (A.map Polynomial.C)ᵀ *ᵥ (fun i => Polynomial.C (ξ i)) := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]
    simp only [← Polynomial.C_mul]
    rw [← map_sum]
  have hdotX : (Polynomial.X : F[X]) * ((fun i => Polynomial.C (ξ i)) ⬝ᵥ cyclicVector A v)
      = (fun i => Polynomial.C (ξ i)) ⬝ᵥ (fun i => Polynomial.X * cyclicVector A v i) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hdotC : (fun i => Polynomial.C (ξ i)) ⬝ᵥ (fun i => Polynomial.C (v i)) = Polynomial.C (ξ ⬝ᵥ v) := by
    simp only [dotProduct]
    simp only [← Polynomial.C_mul]
    rw [← map_sum]
  have hdotsmul : (fun i => Polynomial.C (ξ i)) ⬝ᵥ ((charpoly A) • (fun i => Polynomial.C (v i)))
      = charpoly A * ((fun i => Polynomial.C (ξ i)) ⬝ᵥ (fun i => Polynomial.C (v i))) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc Polynomial.X * Lmap A v ξ
      = Polynomial.X * ((fun i => Polynomial.C (ξ i)) ⬝ᵥ cyclicVector A v) := by rw [Lmap_eq_dot]
    _ = (fun i => Polynomial.C (ξ i)) ⬝ᵥ (fun i => Polynomial.X * cyclicVector A v i) := hdotX
    _ = (fun i => Polynomial.C (ξ i)) ⬝ᵥ (A.map Polynomial.C *ᵥ (cyclicVector A v) + charpoly A • (fun i => Polynomial.C (v i))) := by rw [X_mul_cyclicVector]
    _ = (fun i => Polynomial.C (ξ i)) ⬝ᵥ (A.map Polynomial.C *ᵥ (cyclicVector A v)) + (fun i => Polynomial.C (ξ i)) ⬝ᵥ (charpoly A • (fun i => Polynomial.C (v i))) := by rw [dotProduct_add]
    _ = ((fun i => Polynomial.C (ξ i)) ᵥ* (A.map Polynomial.C)) ⬝ᵥ cyclicVector A v + charpoly A * ((fun i => Polynomial.C (ξ i)) ⬝ᵥ (fun i => Polynomial.C (v i))) := by rw [Matrix.dotProduct_mulVec, hdotsmul]
    _ = ((A.map Polynomial.C)ᵀ *ᵥ (fun i => Polynomial.C (ξ i))) ⬝ᵥ cyclicVector A v + charpoly A * Polynomial.C (ξ ⬝ᵥ v) := by rw [hvec, hdotC]
    _ = (fun i => Polynomial.C ((Aᵀ *ᵥ ξ) i)) ⬝ᵥ cyclicVector A v + charpoly A * Polynomial.C (ξ ⬝ᵥ v) := by rw [← hmapvec]
    _ = Lmap A v (Aᵀ *ᵥ ξ) + charpoly A * Polynomial.C (ξ ⬝ᵥ v) := by rw [← Lmap_eq_dot]

lemma natDegree_Lmap_lt (A : Matrix (Fin k) (Fin k) F) (v : Fin k → F) (hk : 1 ≤ k)
    (ξ : Fin k → F) : (Lmap A v ξ).natDegree < k := by
  have hmem : Lmap A v ξ ∈ Polynomial.degreeLT F k := by
    rw [Lmap]
    apply Submodule.sum_mem
    intro i _
    rw [show Polynomial.C (ξ i) * cyclicVector A v i = ξ i • cyclicVector A v i from
      (Polynomial.smul_eq_C_mul (ξ i)).symm]
    apply Submodule.smul_mem
    rw [Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast natDegree_cyclicVector_lt A v hk i)
  rcases eq_or_ne (Lmap A v ξ) 0 with h | h
  · rw [h]
    simp only [Polynomial.natDegree_zero]
    omega
  · exact (Polynomial.natDegree_lt_iff_degree_lt h).mpr (Polynomial.mem_degreeLT.mp hmem)

variable {F : Type*} [Field F] {k : ℕ}

/-! ### Injectivity of the coefficient map -/

lemma injective_Lmap (A : Matrix (Fin k) (Fin k) F) (v : Fin k → F) (hk : 1 ≤ k)
    (hv : LinearIndependent F (fun i : Fin k => A ^ (i : ℕ) *ᵥ v)) :
    ∀ ξ : Fin k → F, Lmap A v ξ = 0 → ξ = 0 := by
  intro ξ hξ
  have hstep : ∀ x : Fin k → F, Lmap A v x = 0 →
      Lmap A v (Aᵀ *ᵥ x) = 0 ∧ x ⬝ᵥ v = 0 := by
    intro x hx
    have h := Lmap_X A v x
    rw [hx, mul_zero] at h
    have hc : x ⬝ᵥ v = 0 := by
      by_contra hc
      have hchar : (charpoly A * Polynomial.C (x ⬝ᵥ v)).natDegree = k := by
        rw [Polynomial.natDegree_mul_C (p := charpoly A) (a := x ⬝ᵥ v) hc,
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hneg : Lmap A v (Aᵀ *ᵥ x) = -(charpoly A * Polynomial.C (x ⬝ᵥ v)) := by
        rw [eq_neg_iff_add_eq_zero]
        exact h.symm
      have hlt := natDegree_Lmap_lt A v hk (Aᵀ *ᵥ x)
      rw [hneg, Polynomial.natDegree_neg, hchar] at hlt
      exact absurd hlt (lt_irrefl k)
    constructor
    · rw [hc, map_zero, mul_zero, add_zero] at h
      exact h.symm
    · exact hc
  have hiter : ∀ t : ℕ, Lmap A v ((Aᵀ)^t *ᵥ ξ) = 0 ∧ ((Aᵀ)^t *ᵥ ξ) ⬝ᵥ v = 0 := by
    intro t
    induction t with
    | zero => simpa using And.intro hξ (hstep ξ hξ).2
    | succ t ih =>
        have hL : Lmap A v ((Aᵀ)^(t+1) *ᵥ ξ) = 0 := by
          have hh := (hstep ((Aᵀ)^t *ᵥ ξ) ih.1).1
          simpa [pow_succ', Matrix.mulVec_mulVec] using hh
        exact And.intro hL ((hstep ((Aᵀ)^(t+1) *ᵥ ξ) hL).2)
  have hrel : ∀ (t : ℕ) (w : Fin k → F), ((Aᵀ)^t *ᵥ ξ) ⬝ᵥ w = ξ ⬝ᵥ (A^t *ᵥ w) := by
    intro t
    induction t with
    | zero => intro w; simp
    | succ t ih =>
        intro w
        have hstep' : ((Aᵀ)^(t+1) *ᵥ ξ) = Aᵀ *ᵥ ((Aᵀ)^t *ᵥ ξ) := by
          rw [pow_succ', Matrix.mulVec_mulVec]
        rw [hstep']
        calc (Aᵀ *ᵥ ((Aᵀ)^t *ᵥ ξ)) ⬝ᵥ w
            = w ⬝ᵥ (Aᵀ *ᵥ ((Aᵀ)^t *ᵥ ξ)) := dotProduct_comm _ _
          _ = (w ᵥ* Aᵀ) ⬝ᵥ ((Aᵀ)^t *ᵥ ξ) := Matrix.dotProduct_mulVec _ _ _
          _ = (A *ᵥ w) ⬝ᵥ ((Aᵀ)^t *ᵥ ξ) := by rw [Matrix.vecMul_transpose]
          _ = ((Aᵀ)^t *ᵥ ξ) ⬝ᵥ (A *ᵥ w) := dotProduct_comm _ _
          _ = ξ ⬝ᵥ (A^t *ᵥ (A *ᵥ w)) := ih (A *ᵥ w)
          _ = ξ ⬝ᵥ (A^(t+1) *ᵥ w) := by rw [pow_succ, ← Matrix.mulVec_mulVec]
  have hvan : ∀ i : Fin k, ξ ⬝ᵥ (A ^ (i:ℕ) *ᵥ v) = 0 := by
    intro i
    rw [← hrel (i:ℕ) v]
    exact (hiter (i:ℕ)).2
  have hne : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hspan : Submodule.span F (Set.range (fun i : Fin k => A ^ (i:ℕ) *ᵥ v)) = ⊤ :=
    hv.span_eq_top_of_card_eq_finrank (by simp)
  let φ : (Fin k → F) →ₗ[F] F :=
    { toFun := fun x => ξ ⬝ᵥ x
      map_add' := by
        intro x y
        simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [RingHom.id_apply]
        ring }
  have hφ : φ = 0 := by
    apply LinearMap.ext_on hspan
    rintro y ⟨i, rfl⟩
    exact hvan i
  funext i
  have h1 := LinearMap.congr_fun hφ (Pi.single i 1)
  simpa [φ, dotProduct, Pi.single_apply] using h1

variable {F : Type*} [Field F] {k : ℕ}

/-! ### The target polynomial `χ_A - X^k` -/

lemma charpoly_sub_X_pow_mem_degreeLT (A : Matrix (Fin k) (Fin k) F) :
    charpoly A - Polynomial.X ^ k ∈ Polynomial.degreeLT F k := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  have hk' : (charpoly A).natDegree = k := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
  rcases eq_or_lt_of_le hm with h | h
  · subst h
    have hck : (charpoly A).coeff k = 1 := by
      have hh := (Matrix.charpoly_monic A).coeff_natDegree
      rwa [hk'] at hh
    rw [if_pos rfl, hck, sub_self]
  · rw [if_neg (ne_of_gt h), Polynomial.coeff_eq_zero_of_natDegree_lt, sub_zero]
    rw [hk']
    exact h

end Golovanov2026ParallelSum

open Golovanov2026ParallelSum

theorem solution {F : Type*} [Field F]
    {k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin k) (Fin k) F) (v : Fin k → F)
    (hv : LinearIndependent F (fun i : Fin k => A ^ (i : ℕ) *ᵥ v)) :
    ∃ ξ : Fin k → F, IsNilpotent (A + Matrix.vecMulVec v ξ) := by
  classical
  let L : (Fin k → F) →ₗ[F] F[X] :=
    { toFun := fun ξ => Lmap A v ξ
      map_add' := by
        intro x y
        simp only [Lmap, Pi.add_apply, Polynomial.C_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Lmap, Pi.smul_apply, Polynomial.C_mul, Polynomial.smul_eq_C_mul, smul_eq_mul,
          RingHom.id_apply]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  have hL_apply : ∀ ξ : Fin k → F, L ξ = Lmap A v ξ := fun ξ => rfl
  have hLmem : ∀ ξ : Fin k → F, L ξ ∈ Polynomial.degreeLT F k := by
    intro ξ
    rw [hL_apply]
    exact Polynomial.mem_degreeLT.mpr (by
      rcases eq_or_ne (Lmap A v ξ) 0 with h | h
      · rw [h]; simp
      · exact (Polynomial.natDegree_lt_iff_degree_lt h).mp (natDegree_Lmap_lt A v hk ξ))
  let L' : (Fin k → F) →ₗ[F] Polynomial.degreeLT F k := L.codRestrict _ hLmem
  have hinj : Function.Injective L' := by
    intro x y hxy
    have h1 : L x = L y := by
      have hh := congrArg Subtype.val hxy
      simpa [L'] using hh
    have h2 : L (x - y) = 0 := by
      rw [map_sub, h1, sub_self]
    have h3 : Lmap A v (x - y) = 0 := by simpa [hL_apply] using h2
    have h4 := injective_Lmap A v hk hv (x - y) h3
    exact sub_eq_zero.mp h4
  have hfin : Module.finrank F (Fin k → F) = Module.finrank F (Polynomial.degreeLT F k) :=
    (LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv F k)).symm
  have hsurj : Function.Surjective L' :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  obtain ⟨ξ, hξ⟩ := hsurj ⟨charpoly A - Polynomial.X ^ k, charpoly_sub_X_pow_mem_degreeLT A⟩
  have hLξ : Lmap A v ξ = charpoly A - Polynomial.X ^ k := by
    have hh := congrArg Subtype.val hξ
    simpa [L', hL_apply] using hh
  refine ⟨ξ, k, ?_⟩
  have hchar : charpoly (A + Matrix.vecMulVec v ξ) = Polynomial.X ^ k := by
    set B : Matrix (Fin k) (Fin k) F[X] := charmatrix A with hB
    set v' : Fin k → F[X] := fun i => Polynomial.C (v i) with hv'
    set ξ' : Fin k → F[X] := fun i => Polynomial.C (ξ i) with hξ'
    have hmap : (Matrix.vecMulVec v ξ).map Polynomial.C = Matrix.vecMulVec v' ξ' := by
      ext i j
      simp [Matrix.vecMulVec, v', ξ', Polynomial.C_mul]
    have hdecomp : charmatrix (A + Matrix.vecMulVec v ξ)
        = B - (Matrix.vecMulVec v ξ).map Polynomial.C := by
      rw [hB]
      ext i j
      simp only [Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
        Matrix.add_apply, Polynomial.C_add]
      ring_nf
    have hneg : Matrix.vecMulVec (-v') ξ' = -(Matrix.vecMulVec v' ξ') := Matrix.neg_vecMulVec _ _
    have hBdet : B.det = charpoly A := by rw [hB]; rfl
    have hW : B.adjugate *ᵥ v' = cyclicVector A v := by
      rw [cyclicVector, hB, hv']
    calc (charmatrix (A + Matrix.vecMulVec v ξ)).det
        = (B + Matrix.vecMulVec (-v') ξ').det := by
            rw [hdecomp, hmap, hneg, sub_eq_add_neg]
      _ = B.det + ξ' ⬝ᵥ (B.adjugate *ᵥ (-v')) := det_add_vecMulVec B (-v') ξ'
      _ = charpoly A - ξ' ⬝ᵥ (B.adjugate *ᵥ v') := by
            rw [Matrix.mulVec_neg, dotProduct_neg, hBdet]
            ring
      _ = charpoly A - Lmap A v ξ := by
            rw [hW, ← Lmap_eq_dot]
      _ = Polynomial.X ^ k := by
            rw [hLξ]
            ring
  have hnil : (A + Matrix.vecMulVec v ξ) ^ k = 0 := by
    have h := Matrix.aeval_self_charpoly (A + Matrix.vecMulVec v ξ)
    rw [hchar, map_pow, Polynomial.aeval_X] at h
    exact h
  exact hnil

