-- Prove2me | solution 1 for FermiLindbladLearn.lemma_6_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:24:29.403484+00:00
-- url     : https://prove2.me/submissions/c81def7f-eda4-4c7d-9c06-529cf9b27408

import Mathlib
import Definitions.hex_c0.hex_20.Def_FermiLindbladLearn_Basic

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

open FermiLindbladLearn
open MeasureTheory

namespace L64

open LindbladTolerant.Testing

lemma psd_entry_le {N : Type} [Fintype N] [DecidableEq N] (A : Matrix N N ℂ) (hA : A.PosSemidef)
    (a b : N) : ‖A a b‖ ≤ (A.trace).re := by
  have hdiag : ∀ c, 0 ≤ A c c := fun c => hA.diag_nonneg
  have hre : ∀ c, 0 ≤ (A c c).re := fun c => (Complex.nonneg_iff.1 (hdiag c)).1
  have him : ∀ c, (A c c).im = 0 := fun c => ((Complex.nonneg_iff.1 (hdiag c)).2).symm
  have htr : (A.trace).re = ∑ c, (A c c).re := by
    simp [Matrix.trace, Complex.re_sum]
  have hdeq : ∀ c, A c c = ((A c c).re : ℂ) := fun c => Complex.ext (by simp) (by simp [him c])
  by_cases hab : a = b
  · subst hab
    rw [hdeq a, Complex.norm_of_nonneg (hre a), htr]
    exact Finset.single_le_sum (fun c _ => hre c) (Finset.mem_univ a)
  · have h2 : (A a a).re + (A b b).re ≤ (A.trace).re := by
      rw [htr, ← Finset.sum_pair (f := fun c => (A c c).re) hab]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => hre c)
    set z := A a b with hz
    by_cases hz0 : z = 0
    · rw [hz0, norm_zero]; linarith [hre a, hre b]
    have hzn : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz0
    set w : ℂ := -(star z) / (‖z‖ : ℂ) with hw
    have hherm : A b a = star z := by
      have := hA.isHermitian
      rw [hz]
      have h := congrFun (congrFun this a) b
      simp only [Matrix.conjTranspose_apply] at h
      rw [← h, star_star]
    set v : N → ℂ := Pi.single a 1 + w • Pi.single b 1 with hv
    have hq := hA.dotProduct_mulVec_nonneg v
    have key : star v ⬝ᵥ (A *ᵥ v) = A a a + w * z + star w * star z + star w * w * A b b := by
      simp only [hv, star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, hherm, hz]
      ring
    have hsz : star z * z = ((‖z‖ : ℂ)) ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul']
    have hzc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hzn.ne'
    have hwz : w * z = -(‖z‖ : ℂ) := by
      rw [hw, div_mul_eq_mul_div, neg_mul, hsz]
      field_simp
    have hww : star w * w = 1 := by
      rw [hw]
      simp only [star_div₀, star_neg, star_star, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_conj]
      rw [show (-z) / (‖z‖ : ℂ) * (-(starRingEnd ℂ) z / (‖z‖ : ℂ)) =
          ((starRingEnd ℂ) z * z) / ((‖z‖ : ℂ) ^ 2) by ring]
      rw [Complex.conj_mul']
      field_simp
    have hwz' : star w * star z = -(‖z‖ : ℂ) := by
      rw [← star_mul, mul_comm, hwz]; simp [Complex.star_def, Complex.conj_ofReal]
    rw [key, hwz, hwz', hww, one_mul] at hq
    have hq' := (Complex.nonneg_iff.1 hq).1
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hq'
    have htr0 : 0 ≤ (A.trace).re := by linarith [hre a, hre b]
    linarith


lemma prod_expand {N : Type} [Fintype N] [DecidableEq N] {q : ℕ} (X : Fin q → Matrix N N ℂ) :
    (List.ofFn X).prod = ∑ r : Fin q → N × N, (∏ i, X i (r i).1 (r i).2) •
      (List.ofFn (fun i => Matrix.single (r i).1 (r i).2 (1 : ℂ))).prod := by
  have hX : ∀ i, X i = ∑ p : N × N, X i p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ) := by
    intro i
    conv_lhs => rw [Matrix.matrix_eq_sum_single (X i)]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have e1 : (List.ofFn X).prod = MultilinearMap.mkPiAlgebraFin ℂ q (Matrix N N ℂ) X := rfl
  rw [e1]
  conv_lhs => rw [show X = fun i => ∑ p : N × N, X i p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ)
    from funext hX]
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [MultilinearMap.map_smul_univ]
  rfl

/-- `app Φ` as a linear map. -/
def appL {m : ℕ} (Φ : SOp m) : MOp m →ₗ[ℂ] MOp m where
  toFun := app Φ
  map_add' X Y := by
    ext a b
    simp only [applySuper, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext a b
    simp only [applySuper, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro s _
    ring

lemma trace_expand {m q : ℕ} (M : MOp m) (Φ : SOp m) (c : ℂ) (X : Fin q → MOp m) :
    (M * app Φ (c • (List.ofFn X).prod)).trace =
      ∑ r : Fin q → Fock m × Fock m, (∏ i, X i (r i).1 (r i).2) *
        (M * app Φ (c • (List.ofFn (fun i => Matrix.single (r i).1 (r i).2 (1 : ℂ))).prod)).trace := by
  rw [prod_expand X, Finset.smul_sum]
  have h1 : app Φ (∑ r : Fin q → Fock m × Fock m, c • ((∏ i, X i (r i).1 (r i).2) •
      (List.ofFn (fun i => Matrix.single (r i).1 (r i).2 (1 : ℂ))).prod)) =
      ∑ r : Fin q → Fock m × Fock m, (∏ i, X i (r i).1 (r i).2) •
        app Φ (c • (List.ofFn (fun i => Matrix.single (r i).1 (r i).2 (1 : ℂ))).prod) := by
    have := map_sum (appL Φ) (fun r : Fin q → Fock m × Fock m => c • ((∏ i, X i (r i).1 (r i).2) •
      (List.ofFn (fun i => Matrix.single (r i).1 (r i).2 (1 : ℂ))).prod)) Finset.univ
    simp only [appL, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this]
    apply Finset.sum_congr rfl; intro r _
    rw [smul_comm]
    exact (appL Φ).map_smul _ _
  rw [h1, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl; intro r _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end L64

open L64 LindbladTolerant.Testing in
theorem sol64 {m q : ℕ} (U : Fin q → Finset (Fin m))
    (hU : Pairwise fun i i' => Disjoint (U i) (U i'))
    {Ω : Fin q → Type} [∀ i, MeasurableSpace (Ω i)] (μ : (i : Fin q) → Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (ρ : (i : Fin q) → Ω i → MOp m)
    (hρmeas : ∀ i (a b : Fock m), Measurable (fun ω => ρ i ω a b))
    (hρalg : ∀ i ω, InAlg (U i) (ρ i ω)) (hρeven : ∀ i ω, IsEven (ρ i ω))
    (hρpsd : ∀ i ω, (ρ i ω).PosSemidef) (hρtr : ∀ i ω, (ρ i ω).trace = (2 : ℂ) ^ (m - (U i).card))
    (hρavg : ∀ i (a b : Fock m),
      ∫ ω, ρ i ω a b ∂(μ i) = (((2 : ℂ) ^ (U i).card)⁻¹ • (1 : MOp m)) a b)
    (Φ : SOp m) (hΦ : IsChannel Φ) (hcov : IsParityCov Φ) (j : Fin q)
    {Y : Type} [Fintype Y] (Mpovm : Y → MOp m) (hMalg : ∀ y, InAlg (U j) (Mpovm y))
    (hMpsd : ∀ y, (Mpovm y).PosSemidef) (hMsum : ∑ y, Mpovm y = 1) (f : Ω j → Y → ℝ)
    (hfmeas : ∀ y, Integrable (fun ω => f ω y) (μ j)) :
    let c : ℂ := ((2 : ℂ) ^ (m - ∑ i, (U i).card))⁻¹
    ∫ ω, ∑ y, f (ω j) y *
        (Mpovm y * app Φ (c • (List.ofFn (fun i => ρ i (ω i))).prod)).trace.re ∂(Measure.pi μ) =
      ∫ ωj, ∑ y, f ωj y *
        (Mpovm y * app Φ (c • (List.ofFn (fun i => if i = j then ρ j ωj
          else ((2 : ℂ) ^ (U i).card)⁻¹ • (1 : MOp m))).prod)).trace.re ∂(μ j) := by
  intro c
  set A : Fin q → MOp m := fun i => ((2 : ℂ) ^ (U i).card)⁻¹ • (1 : MOp m) with hA
  set K : Y → (Fin q → Fock m × Fock m) → ℂ := fun y r =>
    (Mpovm y * app Φ (c • (List.ofFn (fun i => Matrix.single (r i).1 (r i).2 (1 : ℂ))).prod)).trace
    with hK
  -- uniform bound on the entries
  have hbd : ∀ i ω (a b : Fock m), ‖ρ i ω a b‖ ≤ ((2 : ℂ) ^ (m - (U i).card)).re := by
    intro i ω a b
    have := psd_entry_le (ρ i ω) (hρpsd i ω) a b
    rwa [hρtr i ω] at this
  set g : Y → (Fin q → Fock m × Fock m) → (i : Fin q) → Ω i → ℂ := fun y r i ω =>
    if h : i = j then ((f (cast (congrArg Ω h) ω) y : ℝ) : ℂ) * ρ i ω (r i).1 (r i).2
    else ρ i ω (r i).1 (r i).2 with hg
  have gj : ∀ y r ω, g y r j ω = ((f ω y : ℝ) : ℂ) * ρ j ω (r j).1 (r j).2 := by
    intro y r ω; simp [hg]
  have gi : ∀ y r i ω, i ≠ j → g y r i ω = ρ i ω (r i).1 (r i).2 := by
    intro y r i ω h; simp [hg, h]
  have F1 : ∀ y r (ω : (i : Fin q) → Ω i), ∏ i, g y r i (ω i) =
      ((f (ω j) y : ℝ) : ℂ) * ∏ i, ρ i (ω i) (r i).1 (r i).2 := by
    intro y r ω
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i => ρ i (ω i) (r i).1 (r i).2) (Finset.mem_univ j)]
    rw [gj, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro i hi
    exact gi y r i (ω i) (Finset.ne_of_mem_erase hi)
  have F2 : ∀ y r i, Integrable (g y r i) (μ i) := by
    intro y r i
    rcases eq_or_ne i j with h | h
    · subst h
      have e : g y r i = fun ω => ((f ω y : ℝ) : ℂ) * ρ i ω (r i).1 (r i).2 := funext (gj y r)
      rw [e]
      exact (hfmeas y).ofReal.mul_bdd (hρmeas i _ _).aestronglyMeasurable
        (ae_of_all _ (fun ω => hbd i ω _ _))
    · have e : g y r i = fun ω => ρ i ω (r i).1 (r i).2 := funext (fun ω => gi y r i ω h)
      rw [e]
      exact Integrable.of_bound (hρmeas i _ _).aestronglyMeasurable _
        (ae_of_all _ (fun ω => hbd i ω _ _))
  have F4 : ∀ y r i, i ≠ j → ∫ ω, g y r i ω ∂(μ i) = A i (r i).1 (r i).2 := by
    intro y r i h
    have e : g y r i = fun ω => ρ i ω (r i).1 (r i).2 := funext (fun ω => gi y r i ω h)
    rw [e, hρavg]
  set P : (Fin q → Fock m × Fock m) → ℂ := fun r =>
    ∏ i ∈ Finset.univ.erase j, A i (r i).1 (r i).2 with hP
  have hKdef : ∀ y r, K y r =
      (Mpovm y * app Φ (c • (List.ofFn (fun i => Matrix.single (r i).1 (r i).2 (1 : ℂ))).prod)).trace :=
    fun y r => rfl
  have hInt : ∀ y r, Integrable (fun ω : (i : Fin q) → Ω i => K y r * ∏ i, g y r i (ω i))
      (Measure.pi μ) := fun y r => (Integrable.fintype_prod_dep (F2 y r)).const_mul (K y r)
  have hIntR : ∀ y r, Integrable (fun ω => (K y r * P r) * g y r j ω) (μ j) :=
    fun y r => (F2 y r j).const_mul (K y r * P r)
  -- pointwise expansion of the left integrand
  have hL : ∀ ω : (i : Fin q) → Ω i, (∑ y, f (ω j) y *
      (Mpovm y * app Φ (c • (List.ofFn (fun i => ρ i (ω i))).prod)).trace.re) =
      ∑ y, ∑ r, (K y r * ∏ i, g y r i (ω i)).re := by
    intro ω
    apply Finset.sum_congr rfl; intro y _
    rw [trace_expand, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [F1, hKdef]
    rw [show (Mpovm y * app Φ (c • (List.ofFn fun i => Matrix.single (r i).1 (r i).2 (1 : ℂ)).prod)).trace *
        (((f (ω j) y : ℝ) : ℂ) * ∏ i, ρ i (ω i) (r i).1 (r i).2) =
        ((f (ω j) y : ℝ) : ℂ) * ((∏ i, ρ i (ω i) (r i).1 (r i).2) *
          (Mpovm y * app Φ (c • (List.ofFn fun i => Matrix.single (r i).1 (r i).2 (1 : ℂ)).prod)).trace)
        by ring]
    rw [Complex.re_ofReal_mul]
  -- pointwise expansion of the right integrand
  have hR : ∀ ωj : Ω j, (∑ y, f ωj y *
      (Mpovm y * app Φ (c • (List.ofFn (fun i => if i = j then ρ j ωj
        else ((2 : ℂ) ^ (U i).card)⁻¹ • (1 : MOp m))).prod)).trace.re) =
      ∑ y, ∑ r, ((K y r * P r) * g y r j ωj).re := by
    intro ωj
    apply Finset.sum_congr rfl; intro y _
    rw [trace_expand, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    have hprod : ∏ i, (if i = j then ρ j ωj else ((2 : ℂ) ^ (U i).card)⁻¹ • (1 : MOp m))
        (r i).1 (r i).2 =
        ρ j ωj (r j).1 (r j).2 * P r := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [if_pos rfl]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [if_neg (Finset.ne_of_mem_erase hi)]
    rw [hprod, gj, hKdef]
    rw [show ρ j ωj (r j).1 (r j).2 * P r *
        (Mpovm y * app Φ (c • (List.ofFn fun i => Matrix.single (r i).1 (r i).2 (1 : ℂ)).prod)).trace =
        ((Mpovm y * app Φ (c • (List.ofFn fun i => Matrix.single (r i).1 (r i).2 (1 : ℂ)).prod)).trace *
          P r) * ρ j ωj (r j).1 (r j).2 by ring]
    rw [show (Mpovm y * app Φ (c • (List.ofFn fun i => Matrix.single (r i).1 (r i).2 (1 : ℂ)).prod)).trace *
        P r * (((f ωj y : ℝ) : ℂ) * ρ j ωj (r j).1 (r j).2) =
        ((f ωj y : ℝ) : ℂ) * ((Mpovm y * app Φ (c • (List.ofFn fun i =>
          Matrix.single (r i).1 (r i).2 (1 : ℂ)).prod)).trace * P r * ρ j ωj (r j).1 (r j).2) by ring]
    rw [Complex.re_ofReal_mul]
  have hI1 : ∀ y r, Integrable (fun ω : (i : Fin q) → Ω i => (K y r * ∏ i, g y r i (ω i)).re)
      (Measure.pi μ) := fun y r => (hInt y r).re
  have hI2 : ∀ y r, Integrable (fun ω => ((K y r * P r) * g y r j ω).re) (μ j) :=
    fun y r => (hIntR y r).re
  simp only [hL, hR]
  rw [integral_finset_sum _ (fun y _ => integrable_finset_sum _ (fun r _ => hI1 y r)),
    integral_finset_sum _ (fun y _ => integrable_finset_sum _ (fun r _ => hI2 y r))]
  apply Finset.sum_congr rfl; intro y _
  rw [integral_finset_sum _ (fun r _ => hI1 y r),
    integral_finset_sum _ (fun r _ => hI2 y r)]
  apply Finset.sum_congr rfl; intro r _
  have e1 := integral_re (hInt y r)
  have e2 := integral_re (hIntR y r)
  simp only [RCLike.re_to_complex] at e1 e2
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_fintype_prod_eq_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hPr : ∏ i ∈ Finset.univ.erase j, ∫ ω, g y r i ω ∂(μ i) = P r := by
    apply Finset.prod_congr rfl
    intro i hi
    exact F4 y r i (Finset.ne_of_mem_erase hi)
  rw [hPr]
  congr 1
  ring

/-- Lemma 6.4 (Parallel even-block marginalization), arXiv:2610.00448v1, p. 20. Let
`U₁, …, U_q` be pairwise disjoint mode sets and `ρ_i(ω_i)` independently sampled (laws `μ_i`) even
input states on `U_i` (operators in `A_{U_i}`, i.e. `σ_i ⊗ 1` with `tr = 2^{m−|U_i|}`) with
`E_{ω_i} ρ_i(ω_i) = 2^{−|U_i|} 1_{U_i}`. Fix `j` and compare (i) preparing `ρ_i(ω_i)` on every
`U_i` with (ii) preparing `ρ_j(ω_j)` on `U_j` and every other `U_i` maximally mixed; in both cases
the complement is maximally mixed and the same parity-covariant channel `Φ` and local measurement
`{M_y}` on `U_j` are applied. Any (integrable) estimator `f(ω_j, y)` of the preparation and
measurement records on `U_j` has the same expectation in (i) and (ii). -/
theorem solution {m q : ℕ} (U : Fin q → Finset (Fin m))
    (hU : Pairwise fun i i' => Disjoint (U i) (U i'))
    {Ω : Fin q → Type} [∀ i, MeasurableSpace (Ω i)] (μ : (i : Fin q) → Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (ρ : (i : Fin q) → Ω i → MOp m)
    (hρmeas : ∀ i (a b : Fock m), Measurable (fun ω => ρ i ω a b))
    (hρalg : ∀ i ω, InAlg (U i) (ρ i ω)) (hρeven : ∀ i ω, IsEven (ρ i ω))
    (hρpsd : ∀ i ω, (ρ i ω).PosSemidef) (hρtr : ∀ i ω, (ρ i ω).trace = (2 : ℂ) ^ (m - (U i).card))
    (hρavg : ∀ i (a b : Fock m),
      ∫ ω, ρ i ω a b ∂(μ i) = (((2 : ℂ) ^ (U i).card)⁻¹ • (1 : MOp m)) a b)
    (Φ : SOp m) (hΦ : IsChannel Φ) (hcov : IsParityCov Φ) (j : Fin q)
    {Y : Type} [Fintype Y] (Mpovm : Y → MOp m) (hMalg : ∀ y, InAlg (U j) (Mpovm y))
    (hMpsd : ∀ y, (Mpovm y).PosSemidef) (hMsum : ∑ y, Mpovm y = 1) (f : Ω j → Y → ℝ)
    (hfmeas : ∀ y, Integrable (fun ω => f ω y) (μ j)) :
    let c : ℂ := ((2 : ℂ) ^ (m - ∑ i, (U i).card))⁻¹
    ∫ ω, ∑ y, f (ω j) y *
        (Mpovm y * app Φ (c • (List.ofFn (fun i => ρ i (ω i))).prod)).trace.re ∂(Measure.pi μ) =
      ∫ ωj, ∑ y, f ωj y *
        (Mpovm y * app Φ (c • (List.ofFn (fun i => if i = j then ρ j ωj
          else ((2 : ℂ) ^ (U i).card)⁻¹ • (1 : MOp m))).prod)).trace.re ∂(μ j) :=
  sol64 U hU μ ρ hρmeas hρalg hρeven hρpsd hρtr hρavg Φ hΦ hcov j Mpovm hMalg hMpsd hMsum f hfmeas
