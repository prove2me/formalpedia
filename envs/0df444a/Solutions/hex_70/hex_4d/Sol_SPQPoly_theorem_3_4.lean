-- Prove2me | solution 1 for SPQPoly.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T09:14:11.403099+00:00
-- url     : https://prove2.me/submissions/d30f543e-be1c-47fb-922c-53ec582e8715

import Definitions.hex_75.hex_05.Def_SPQPoly_NSPQle
import Definitions.hex_ad.hex_05.Def_SPQPoly_SigmaSPQle
import Theorems.hex_12.hex_2e.Thm_SPQPoly_theorem_3_2
import Theorems.hex_63.hex_3a.Thm_SPQPoly_theorem_3_3
import Theorems.hex_a8.hex_e1.Thm_SemialgebraicSDP_Psatz_isSumSq_exists_gram

open MvPolynomial SPQPoly SemialgebraicSDP.Psatz Filter Topology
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

private def Counter {n : ℕ} (p : RealMvPoly n) : Prop :=
  IsSPQ p ∧ (∀ x : Fin n → ℝ, 0 ≤ eval x p) ∧ ¬ IsSumSq p

private theorem rename_sos {n m : ℕ} (f : Fin n → Fin m) {p : RealMvPoly n} (hp : IsSumSq p) :
    IsSumSq (rename f p) := by
  induction hp with
  | zero => simp
  | sq_add a _ ih => simpa only [map_add, map_mul] using IsSumSq.sq_add (rename f a) ih

-- Adjoin one unused variable. A retraction on indices recovers the original
-- polynomial from any hypothetical sum of squares in the larger ring.
private theorem extra_variable {n : ℕ} (i : Fin n) {p : RealMvPoly n} (hp : Counter p) :
    Counter (rename Fin.succ p) ∧ (rename Fin.succ p).totalDegree = p.totalDegree := by
  classical
  let back : Fin (n+1) → Fin n := Fin.cases i id
  have comp : back ∘ Fin.succ = id := by funext j; simp [back]
  have retract : rename back (rename Fin.succ p) = p := by simp [rename_rename, comp]
  refine ⟨⟨?_, fun x => ?_, fun h => ?_⟩, ?_⟩
  · obtain ⟨s, q, ⟨u, hu⟩, hq, he⟩ := hp.1
    refine ⟨rename Fin.succ s, rename Fin.succ q, ⟨Fin.cons 0 u, ?_⟩,
      (totalDegree_rename_le _ _).trans hq, by rw [he, map_add]⟩
    rw [hu, map_sum, Fin.sum_univ_succ]
    simp [← Polynomial.aeval_algHom_apply]
  · simpa only [eval_rename] using hp.2.1 (x ∘ Fin.succ)
  · exact hp.2.2 (retract ▸ rename_sos back h)
  · apply (totalDegree_rename_le _ _).antisymm
    simpa only [retract] using totalDegree_rename_le back (rename Fin.succ p)

private theorem lift_example {m n e : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (base : (NSPQ m e \ SigmaSPQ m e).Nonempty) :
    ∃ p : RealMvPoly n, Counter p ∧ p.totalDegree = e := by
  induction n, hmn using Nat.le_induction with
  | base =>
    obtain ⟨p, h, hn⟩ := base
    exact ⟨p, ⟨h.1, h.2.2, fun hs => hn ⟨h.1, h.2.1, hs⟩⟩, h.2.1⟩
  | succ n hmn ih =>
    obtain ⟨p, hp, he⟩ := ih
    obtain ⟨hq, hd⟩ := extra_variable (⟨0, by omega⟩ : Fin n) hp
    exact ⟨rename Fin.succ p, hq, hd.trans he⟩

private theorem perturb_spq {n d : ℕ} {p : RealMvPoly n} (hp : IsSPQ p) (i : Fin n) (t : ℝ) :
    IsSPQ (p + C t * X i ^ d) := by
  classical
  obtain ⟨s, q, ⟨u, hu⟩, hq, he⟩ := hp
  refine ⟨s + C t * X i ^ d, q, ?_, hq, by rw [he]; ring⟩
  refine ⟨fun j => u j + if j = i then Polynomial.C t * Polynomial.X ^ d else 0, ?_⟩
  simp only [hu, map_add, Finset.sum_add_distrib]
  simp [apply_ite]

private theorem perturb_degree {n d : ℕ} {p : RealMvPoly n} (hd : p.totalDegree < d) (i : Fin n)
    {t : ℝ} (ht : 0 < t) : (p + C t * X i ^ d).totalDegree = d := by
  have h : (C t * X i ^ d : RealMvPoly n).totalDegree = d := by
    rw [C_mul_X_pow_eq_monomial, totalDegree_monomial _ ht.ne']
    simp
  exact (totalDegree_add_eq_right_of_totalDegree_lt (hd.trans_eq h.symm)).trans h

private theorem raise_degree {n d : ℕ} {p : RealMvPoly n} (hp : Counter p)
    (hd : p.totalDegree < d) (even : Even d) (i : Fin n) :
    ∃ q : RealMvPoly n, Counter q ∧ q.totalDegree = d := by
  classical
  have outside : ∃ t : ℝ, 0 < t ∧ ¬ IsSumSq (p + C t * X i ^ d) := by
    by_contra! inside
    apply hp.2.2
    let t (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
    have ht (k : ℕ) : 0 < t k := by dsimp [t]; positivity
    apply limit_sos (D := d) (fun k => p + C (t k) * X i ^ d) p
    · intro k
      rw [perturb_degree hd i (ht k)]
      omega
    · intro k
      exact inside _ (ht k)
    · intro x
      simp only [map_add, map_mul, eval_C, map_pow, eval_X]
      have hzero : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := eval x p)).add (hzero.mul_const (x i ^ d))
  obtain ⟨t, ht, hs⟩ := outside
  refine ⟨p + C t * X i ^ d, ⟨perturb_spq hp.1 i t, ?_, hs⟩, perturb_degree hd i ht⟩
  intro x
  simpa only [map_add, map_mul, eval_C, map_pow, eval_X] using
    add_nonneg (hp.2.1 x) (mul_nonneg ht.le (even.pow_nonneg (x i)))

theorem solution (n d : ℕ) (h : (2 ≤ n ∧ 6 ≤ d) ∨ (3 ≤ n ∧ 4 ≤ d)) :
    (Even d → (NSPQ n d \ SigmaSPQ n d).Nonempty) ∧
      (NSPQle n d \ SigmaSPQle n d).Nonempty := by
  have hn : 0 < n := by omega
  have base : ∃ p : RealMvPoly n, Counter p ∧ p.totalDegree ≤ d := by
    rcases h with ⟨hn2, hd⟩ | ⟨hn3, hd⟩
    · obtain ⟨p, hp, he⟩ := lift_example (by decide : 0 < 2) hn2 ⟨p32, theorem_3_2⟩
      exact ⟨p, hp, he.le.trans hd⟩
    · obtain ⟨p, hp, he⟩ := lift_example (by decide : 0 < 3) hn3 ⟨p33, theorem_3_3⟩
      exact ⟨p, hp, he.le.trans hd⟩
  obtain ⟨p, hp, hd⟩ := base
  refine ⟨fun even => ?_, ⟨p, ⟨hp.1, hd, hp.2.1⟩, fun hq => hp.2.2 hq.2.2⟩⟩
  obtain ⟨q, hq, he⟩ : ∃ q : RealMvPoly n, Counter q ∧ q.totalDegree = d := by
    rcases hd.eq_or_lt with h | h
    · exact ⟨p, hp, h⟩
    · exact raise_degree hp h even ⟨0, hn⟩
  exact ⟨q, ⟨hq.1, he, hq.2.1⟩, fun hs => hq.2.2 hs.2.2⟩
