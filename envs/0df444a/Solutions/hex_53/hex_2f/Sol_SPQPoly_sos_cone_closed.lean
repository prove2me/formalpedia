-- Prove2me | solution 1 for SPQPoly.sos_cone_closed
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T05:30:57.768737+00:00
-- url     : https://prove2.me/submissions/89404b9a-d296-4802-a896-eab47c260e31

import Theorems.hex_a8.hex_e1.Thm_SemialgebraicSDP_Psatz_isSumSq_exists_gram

open MvPolynomial SemialgebraicSDP.Psatz Filter Topology
open scoped MatrixOrder

private abbrev RealMvPoly (n : ℕ) := MvPolynomial (Fin n) ℝ

-- A row of a Gram factor is a polynomial with coefficients in the monomial basis.
private noncomputable def rowPoly {n D : ℕ} (v : Mon n D → ℝ) : RealMvPoly n :=
  ∑ a, C (v a) * monVec n D a

private noncomputable def rowEval (n D : ℕ) :
    (Mon n D → ℝ) →ₗ[ℝ] ((Fin n → ℝ) → ℝ) where
  toFun v x := ∑ a, v a * eval x (monVec n D a)
  map_add' v w := by ext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' t v := by ext x; simp [Finset.mul_sum, mul_assoc]

private theorem eval_rowPoly {n D : ℕ} (v : Mon n D → ℝ) (x : Fin n → ℝ) :
    eval x (rowPoly v) = rowEval n D v x := by
  simp [rowPoly, rowEval]

private theorem rowEval_injective (n D : ℕ) : Function.Injective (rowEval n D) := by
  classical
  have hi : Function.Injective (Mon.toFinsupp (n := n) (D := D)) := by
    intro a b h
    apply Subtype.ext
    funext i
    exact Fin.ext (congrArg (fun e : Fin n →₀ ℕ => e i) h)
  have hcoeff (v : Mon n D → ℝ) (i : Mon n D) : coeff i.toFinsupp (rowPoly v) = v i := by
    simp [rowPoly, monVec, C_mul_monomial, coeff_sum, coeff_monomial, hi.eq_iff]
  intro a b h
  have hab : rowPoly a = rowPoly b := MvPolynomial.funext fun x => by
    simpa only [eval_rowPoly] using congrFun h x
  exact funext fun i => by simpa only [hcoeff] using congrArg (coeff i.toFinsupp) hab

-- A positive Gram matrix supplies a fixed number of square factors, even as the
-- polynomial varies. We only need their values at real points.
private theorem gram_rows {n D : ℕ} (p : RealMvPoly n) (hp : IsSumSq p)
    (hd : p.totalDegree ≤ 2 * D) :
    ∃ B : Mon n D → Mon n D → ℝ, ∀ x, eval x p = ∑ i, (rowEval n D (B i) x)^2 := by
  classical
  obtain ⟨Q, hQ, rfl⟩ := isSumSq_exists_gram p hp hd
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  refine ⟨B, fun x => ?_⟩
  simp only [gramPoly, map_sum, map_mul, eval_C, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial,
    rowEval, LinearMap.coe_mk, AddHom.coe_mk, pow_two, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

-- Evaluations bound each row in a compact set of coefficient vectors:
-- the evaluation map is a closed embedding from a finite-dimensional space.
private theorem limit_sos {n D : ℕ} (s : ℕ → RealMvPoly n) (p : RealMvPoly n)
    (hdeg : ∀ k, (s k).totalDegree ≤ 2 * D) (hsos : ∀ k, IsSumSq (s k))
    (hlim : ∀ x, Tendsto (fun k => eval x (s k)) atTop (𝓝 (eval x p))) : IsSumSq p := by
  classical
  choose B hB using fun k => gram_rows (s k) (hsos k) (hdeg k)
  have upper (x) : ∃ M : ℝ, ∀ k, eval x (s k) ≤ M := by
    obtain ⟨M, hM⟩ := (hlim x).bddAbove_range
    exact ⟨M, fun k => hM ⟨k, rfl⟩⟩
  choose M hM using upper
  let box := Set.pi Set.univ (fun x : Fin n → ℝ => Set.Icc (-(|M x| + 1)) (|M x| + 1))
  let K := (rowEval n D) ⁻¹' box
  have hK : IsCompact K :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr (rowEval_injective n D))).isCompact_preimage
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hmem (k : ℕ) (i : Mon n D) : B k i ∈ K := by
    intro x _
    have hs := Finset.single_le_sum (f := fun j => (rowEval n D (B k j) x)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← hB k x] at hs
    have hbound := hs.trans ((hM x k).trans (le_abs_self _))
    constructor <;> nlinarith only [hbound, sq_nonneg (rowEval n D (B k i) x - 1/2),
      sq_nonneg (rowEval n D (B k i) x + 1/2)]
  obtain ⟨L, _, φ, hφ, hL⟩ := (isCompact_univ_pi (fun _ : Mon n D => hK)).tendsto_subseq
    (fun k i _ => hmem k i)
  have heq : p = ∑ i, rowPoly (L i) ^ 2 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, map_pow, eval_rowPoly]
    apply tendsto_nhds_unique ((hlim x).comp hφ.tendsto_atTop)
    simp only [Function.comp_def, hB]
    apply tendsto_finsetSum
    intro i _
    have hvi := (tendsto_pi_nhds.mp hL) i
    have hv := ((rowEval n D).continuous_of_finiteDimensional.continuousAt.tendsto.comp hvi)
    exact ((tendsto_pi_nhds.mp hv) x).pow 2
  rw [heq]
  exact IsSumSq.sum_sq Finset.univ _


private theorem bounded_eval {n D : ℕ} (P : ℕ → RealMvPoly n) (p : RealMvPoly n)
    (hdeg : ∀ k, (P k).totalDegree ≤ D)
    (hlim : ∀ m : Fin n →₀ ℕ, Tendsto (fun k => (P k).coeff m) atTop (𝓝 (p.coeff m)))
    (x : Fin n → ℝ) : Tendsto (fun k => eval x (P k)) atTop (𝓝 (eval x p)) := by
  classical
  let S : Finset (Fin n →₀ ℕ) := Finset.univ.image
    (fun a : Fin n → Fin (D + 1) => Finsupp.equivFunOnFinite.symm (fun i => (a i : ℕ)))
  have hS (q : RealMvPoly n) (hq : q.totalDegree ≤ D) : q.support ⊆ S := by
    intro m hm
    have hsum := (MvPolynomial.le_totalDegree hm).trans hq
    have hcoord (i : Fin n) : m i ≤ D := by
      have h' : m i ≤ ∑ j ∈ m.support, m j := by
        by_cases hi : i ∈ m.support
        · exact Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) hi
        · rw [Finsupp.notMem_support_iff.mp hi]
          exact Nat.zero_le _
      exact h'.trans hsum
    refine Finset.mem_image.mpr ⟨fun i => ⟨m i, Nat.lt_succ_of_le (hcoord i)⟩,
      Finset.mem_univ _, ?_⟩
    ext i
    simp
  have hpS : p.support ⊆ S := by
    intro m hm
    by_contra h
    have hz (k : ℕ) : (P k).coeff m = 0 :=
      notMem_support_iff.mp (fun hk => h (hS (P k) (hdeg k) hk))
    have hzero : Tendsto (fun k => (P k).coeff m) atTop (𝓝 (0 : ℝ)) := by
      simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    exact (mem_support_iff.mp hm) (tendsto_nhds_unique (hlim m) hzero)
  have heval (q : RealMvPoly n) (hq : q.support ⊆ S) :
      eval x q = ∑ m ∈ S, q.coeff m * ∏ i ∈ m.support, x i ^ m i := by
    conv_lhs => rw [q.as_sum]
    simp only [map_sum, eval_monomial]
    apply Finset.sum_subset hq
    intro m _ hm
    simp [notMem_support_iff.mp hm]
  simp only [heval p hpS, heval (P _) (hS (P _) (hdeg _))]
  exact tendsto_finsetSum S (fun m _ => (hlim m).mul_const _)

theorem solution {n D : ℕ} (P : ℕ → MvPolynomial (Fin n) ℝ) (p : MvPolynomial (Fin n) ℝ)
    (hdeg : ∀ k, (P k).totalDegree ≤ D) (hsos : ∀ k, IsSumSq (P k))
    (hlim : ∀ m : Fin n →₀ ℕ, Tendsto (fun k => (P k).coeff m) atTop (𝓝 (p.coeff m))) :
    IsSumSq p :=
  limit_sos (D := D) P p (fun k => (hdeg k).trans (by omega)) hsos (bounded_eval P p hdeg hlim)

