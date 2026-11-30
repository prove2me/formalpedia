-- Prove2me | solution 1 for SparseRatInterp.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T13:41:32.365911+00:00
-- url     : https://prove2.me/submissions/dc9e1b85-aef8-46fc-bc6f-0161ea7b7b49

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_b5.hex_8c.Def_SparseLowFactors_BoundedDeg_Normalization
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes

open MvPolynomial SparseLowFactors.BoundedDeg

section -- Claim32Replay

set_option maxHeartbeats 1000000

open MvPolynomial SparseLowFactors.BoundedDeg
namespace SparseRatInterp

theorem _root_.SparseRatInterp.replayed_claim32 {K : Type} [Field K] (N δ : ℕ) (f : Fin N → Polynomial K)
    (hgcd : ∀ c : Polynomial K, (∀ j, c ∣ f j) → IsUnit c)
    (hδ : δ = Finset.univ.sup fun j => (f j).natDegree) (hδ1 : 1 ≤ δ) :
    (Matrix.of fun (r : Fin (2 * δ)) (c : Fin N × Fin δ) =>
        (Polynomial.X ^ (c.2 : ℕ) * f c.1).coeff r).rank = 2 * δ  := by
  classical
  set M := (Matrix.of fun (r : Fin (2 * δ)) (c : Fin N × Fin δ) => (Polynomial.X ^ (c.2 : ℕ) * f c.1).coeff r) with hM
  -- a member of maximal degree
  have Npos : 0 < N := by
    by_contra h
    have : N = 0 := by omega
    subst this
    rw [Finset.univ_eq_empty, Finset.sup_empty] at hδ
    simp at hδ; omega
  obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin N)) ⟨⟨0, Npos⟩, Finset.mem_univ _⟩ (fun j => (f j).natDegree)
  have degg : (f j0).natDegree = δ := by rw [hδ]; exact hj0.symm
  set g := f j0 with hg
  have g0 : g ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at degg; omega
  have degle : ∀ j, (f j).natDegree ≤ δ := fun j => by
    rw [hδ]; exact Finset.le_sup (f := fun j => (f j).natDegree) (Finset.mem_univ j)
  -- Bezout
  have bez : ∃ a : Fin N → Polynomial K, ∑ j, a j * f j = 1 := by
    set I : Ideal (Polynomial K) := Ideal.span (Set.range f) with hI
    obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal I).principal
    have du : IsUnit d := by
      refine hgcd d (fun j => ?_)
      have : f j ∈ I := Ideal.subset_span ⟨j, rfl⟩
      rw [hd] at this
      exact Ideal.mem_span_singleton.1 this
    have one : (1 : Polynomial K) ∈ I := by
      have : I = ⊤ := by
        rw [hd]; exact Ideal.span_singleton_eq_top.2 du
      rw [this]; exact Submodule.mem_top
    exact Ideal.mem_span_range_iff_exists_fun.1 one
  obtain ⟨a, ha⟩ := bez
  have surj : ∀ h : Polynomial K, h.degree < ((2*δ : ℕ) : WithBot ℕ) →
      ∃ b : Fin N → Polynomial K, (∀ j, (b j).degree < (δ : WithBot ℕ)) ∧ ∑ j, b j * f j = h := by
    intro h hh
    set r : Fin N → Polynomial K := fun j => (h * a j) % g with hr
    set q : Fin N → Polynomial K := fun j => (h * a j) / g with hq
    have gdeg : g.degree = (δ : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree g0, degg]
    have rdeg : ∀ j, (r j).degree < (δ : WithBot ℕ) := fun j => by
      rw [← gdeg]; exact Polynomial.degree_mod_lt _ g0
    set r' : Fin N → Polynomial K := Function.update r j0 0 with hr'
    set T := ∑ j, r' j * f j with hT
    set Q := (∑ j, q j * f j) + r j0 with hQ
    have id : h = Q * g + T := by
      have e1 : h = ∑ j, (h * a j) * f j := by
        conv_lhs => rw [← mul_one h, ← ha, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have e2 : ∀ j, (h * a j) * f j = (q j * f j) * g + r j * f j := by
        intro j
        have := EuclideanDomain.div_add_mod (h * a j) g
        conv_lhs => rw [← this]
        simp only [hq, hr]; ring
      have e3 : ∑ j, r j * f j = T + r j0 * g := by
        rw [hT, ← Finset.sum_erase_add _ _ (Finset.mem_univ j0), ← Finset.sum_erase_add _ (fun j => r' j * f j) (Finset.mem_univ j0)]
        have : ∑ x ∈ Finset.univ.erase j0, r x * f x = ∑ x ∈ Finset.univ.erase j0, r' x * f x :=
          Finset.sum_congr rfl (fun x hx => by rw [hr', Function.update_of_ne (Finset.ne_of_mem_erase hx)])
        rw [this, hr', Function.update_self, zero_mul, add_zero]
      conv_lhs => rw [e1, Finset.sum_congr rfl (fun j _ => e2 j), Finset.sum_add_distrib, ← Finset.sum_mul, e3]
      rw [hQ]; ring
    have r'deg : ∀ j, (r' j).degree < (δ : WithBot ℕ) := by
      intro j
      by_cases hj : j = j0
      · rw [hr', hj, Function.update_self, Polynomial.degree_zero]; exact WithBot.bot_lt_coe δ
      · rw [hr', Function.update_of_ne hj]; exact rdeg j
    have Tdeg : T.degree < ((2*δ : ℕ) : WithBot ℕ) := by
      rw [hT]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 (fun j _ => ?_))
      rcases eq_or_ne (r' j) 0 with h0 | h0
      · rw [h0, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      have h1 : (r' j).natDegree < δ := (Polynomial.natDegree_lt_iff_degree_lt h0).2 (r'deg j)
      have h2 : (r' j * f j).natDegree < 2*δ := by
        have := (Polynomial.natDegree_mul_le (p := r' j) (q := f j))
        have := degle j
        omega
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.2 h2)
    have Qdeg : Q.degree < (δ : WithBot ℕ) := by
      rcases eq_or_ne Q 0 with h0 | h0
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      have prod : (Q * g).degree < ((2*δ : ℕ) : WithBot ℕ) := by
        have : Q * g = h - T := by rw [id]; ring
        rw [this]
        exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hh Tdeg)
      have nd : (Q * g).natDegree < 2*δ := (Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero h0 g0)).2 prod
      rw [Polynomial.natDegree_mul h0 g0, degg] at nd
      exact (Polynomial.natDegree_lt_iff_degree_lt h0).1 (by omega)
    refine ⟨Function.update r' j0 Q, fun j => ?_, ?_⟩
    · by_cases hj : j = j0
      · rw [hj, Function.update_self]; exact Qdeg
      · rw [Function.update_of_ne hj]; exact r'deg j
    · have : ∑ j, Function.update r' j0 Q j * f j = T + Q * g := by
        rw [hT, ← Finset.sum_erase_add _ _ (Finset.mem_univ j0), ← Finset.sum_erase_add _ (fun j => r' j * f j) (Finset.mem_univ j0)]
        have : ∑ x ∈ Finset.univ.erase j0, Function.update r' j0 Q x * f x = ∑ x ∈ Finset.univ.erase j0, r' x * f x :=
          Finset.sum_congr rfl (fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)])
        rw [this, Function.update_self, hr', Function.update_self, zero_mul, add_zero]
      rw [this, id, add_comm]
  have range : LinearMap.range M.mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro v _
    set h : Polynomial K := ∑ i : Fin (2*δ), Polynomial.monomial (i:ℕ) (v i) with hh
    have hdeg : h.degree < ((2*δ : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 (fun i _ => ?_))
      exact lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) (WithBot.coe_lt_coe.2 i.2)
    obtain ⟨b, bd, bs⟩ := surj h hdeg
    refine ⟨fun c => (b c.1).coeff c.2, ?_⟩
    funext i
    have expand : ∀ j, b j = ∑ k : Fin δ, Polynomial.C ((b j).coeff k) * Polynomial.X ^ (k:ℕ) := by
      intro j
      rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.C ((b j).coeff k) * Polynomial.X ^ k)]
      rcases eq_or_ne (b j) 0 with h0 | h0
      · rw [h0]; simp
      exact (b j).as_sum_range_C_mul_X_pow' ((Polynomial.natDegree_lt_iff_degree_lt h0).2 (bd j))
    have vi : h.coeff i = v i := by
      rw [hh, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single i]
      · rw [Polynomial.coeff_monomial, if_pos rfl]
      · intro k _ hk
        rw [Polynomial.coeff_monomial, if_neg (fun e => hk (Fin.ext e))]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [← vi, ← bs, Polynomial.finsetSum_coeff]
    show ∑ c : Fin N × Fin δ, M i c * (b c.1).coeff c.2 = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    conv_rhs => rw [expand j, Finset.sum_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm]
    rfl
  unfold Matrix.rank
  rw [range, finrank_top, Module.finrank_fin_fun]


end SparseRatInterp

end

section -- SparseDeterminant


set_option autoImplicit false

open scoped BigOperators
open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

/-- One exponent choice per column accounts for all determinant monomials. -/
theorem claim_3_3_minor_bounds {F : Type} [Field F] (n a b s d : ℕ)
    (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin n) F))
    (hcol : ∀ j : Fin b, ∃ A : Finset (Fin n →₀ ℕ), A.card ≤ s ∧
      (∀ μ ∈ A, ∀ i, μ i ≤ d) ∧ ∀ r : Fin a, (M r j).support ⊆ A) :
    ∀ (k : ℕ) (ρ : Fin k → Fin a) (κ : Fin k → Fin b),
      IsSparse (s ^ k) (M.submatrix ρ κ).det ∧ IndDegLE (k * d) (M.submatrix ρ κ).det := by
  classical
  intro k ρ κ
  choose A hAcard hAdeg hAsupport using hcol
  let B : Fin k → Finset (Fin n →₀ ℕ) := fun j => A (κ j)
  let N := M.submatrix ρ κ
  let rowTerm (j : Fin k) (e : Fin n →₀ ℕ) (i : Fin k) : MvPolynomial (Fin n) F :=
    monomial e (coeff e (M (ρ i) (κ j)))
  let Q (μ : Fin k → Fin n →₀ ℕ) : Matrix (Fin k) (Fin k) F :=
    Matrix.of fun j i => coeff (μ j) (M (ρ i) (κ j))
  have hrows : N.transpose = (fun j => ∑ e ∈ B j, rowTerm j e) := by
    apply Matrix.ext
    intro j i
    change M (ρ i) (κ j) = (∑ e ∈ B j, rowTerm j e) i
    rw [Finset.sum_apply]
    refine (MvPolynomial.as_sum _).trans (Finset.sum_subset (hAsupport (κ j) (ρ i)) ?_)
    intro e _ he
    change monomial e (coeff e (M (ρ i) (κ j))) = 0
    rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
  have hfactor (μ : Fin k → Fin n →₀ ℕ) :
      (Matrix.of fun j => rowTerm j (μ j)).det = monomial (∑ j, μ j) (Q μ).det := by
    let R : F →+* MvPolynomial (Fin n) F := MvPolynomial.C
    have hM : (Matrix.of fun j => rowTerm j (μ j)) =
        Matrix.of (fun j i => monomial (μ j) (1 : F) * (R.mapMatrix (Q μ)) j i) := by
      apply Matrix.ext
      intro j i
      change monomial (μ j) (coeff (μ j) (M (ρ i) (κ j))) =
        monomial (μ j) (1 : F) * C (coeff (μ j) (M (ρ i) (κ j)))
      rw [mul_comm, C_mul_monomial, mul_one]
    rw [hM, Matrix.det_mul_column, ← R.map_det, mul_comm]
    exact (monomial_sum_index Finset.univ μ (Q μ).det).symm
  have hexpand : N.det =
      ∑ μ ∈ Fintype.piFinset B, monomial (∑ j, μ j) (Q μ).det := by
    rw [← Matrix.det_transpose N]
    change Matrix.detRowAlternating.toMultilinearMap N.transpose = _
    rw [hrows, MultilinearMap.map_sum_finset]
    exact Finset.sum_congr rfl (fun μ _ => hfactor μ)
  have hsupport : N.det.support ⊆ (Fintype.piFinset B).image (fun μ => ∑ j, μ j) := by
    rw [hexpand]
    intro e he
    obtain ⟨μ, hμ, heμ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
    have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset heμ)
    exact Finset.mem_image.mpr ⟨μ, hμ, heq.symm⟩
  refine ⟨?_, ?_⟩
  · change N.det.support.card ≤ s ^ k
    calc
      N.det.support.card ≤ ((Fintype.piFinset B).image (fun μ => ∑ j, μ j)).card :=
        Finset.card_le_card hsupport
      _ ≤ (Fintype.piFinset B).card := Finset.card_image_le
      _ = ∏ j : Fin k, (B j).card := Fintype.card_piFinset _
      _ ≤ ∏ _j : Fin k, s := Finset.prod_le_prod' (fun j _ => hAcard (κ j))
      _ = s ^ k := by simp
  · intro i
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro e he
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp (hsupport he)
    rw [Finsupp.finsetSum_apply]
    calc
      (∑ j : Fin k, μ j i) ≤ ∑ _j : Fin k, d :=
        Finset.sum_le_sum (fun j _ => hAdeg (κ j) (μ j) (Fintype.mem_piFinset.mp hμ j) i)
      _ = k * d := by simp

#print axioms claim_3_3_minor_bounds

end SparseRatInterp

end

section -- SparseRankCertificate


set_option autoImplicit false

private theorem sparseRank_selectLinearIndependent
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite ι]
    (v : ι → V) {r : ℕ}
    (h : Module.finrank K (Submodule.span K (Set.range v)) = r) :
    ∃ f : Fin r → ι, LinearIndependent K (v ∘ f) := by
  obtain ⟨ι', f, hf, hspan, hind⟩ := exists_linearIndependent' K v
  letI : Finite ι' := Finite.of_injective f hf
  letI : Fintype ι' := Fintype.ofFinite ι'
  have hcard : Fintype.card ι' = r := by
    rw [← finrank_span_eq_card hind, hspan, h]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨f ∘ e, hind.comp e e.injective⟩

private theorem sparseRank_existsNonzeroMinor
    {K : Type*} [Field K] {a b r : ℕ} (A : Matrix (Fin a) (Fin b) K) (hr : A.rank = r) :
    ∃ (ρ : Fin r → Fin a) (κ : Fin r → Fin b), (A.submatrix ρ κ).det ≠ 0 := by
  obtain ⟨κ, hk⟩ := sparseRank_selectLinearIndependent A.col
    ((Matrix.rank_eq_finrank_span_cols A).symm.trans hr)
  let C := A.submatrix (id : Fin a → Fin a) κ
  have hcol : LinearIndependent K C.col := hk
  have hc : C.rank = r := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcol, Fintype.card_fin]
  obtain ⟨ρ, hρ⟩ := sparseRank_selectLinearIndependent C.row
    ((Matrix.rank_eq_finrank_span_row C).symm.trans hc)
  have hrow : LinearIndependent K (A.submatrix ρ κ).row := hρ
  exact ⟨ρ, κ, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrow)).ne_zero⟩

private theorem sparseRank_det_map
    {R S : Type*} [CommRing R] [CommRing S] {a b k : ℕ}
    (M : Matrix (Fin a) (Fin b) R) (f : R →+* S)
    (ρ : Fin k → Fin a) (κ : Fin k → Fin b) :
    ((M.map f).submatrix ρ κ).det = f (M.submatrix ρ κ).det :=
  (f.map_det (M.submatrix ρ κ)).symm

/-- A maximal nonzero minor over a domain certifies the fraction-field rank at every
specialization to a field in which the minor stays nonzero. -/
theorem sparseRank_certificate
    {R : Type*} [CommRing R] [IsDomain R] {a b r : ℕ}
    (M : Matrix (Fin a) (Fin b) R)
    (hr : (M.map (algebraMap R (FractionRing R))).rank = r) :
    ∃ (ρ : Fin r → Fin a) (κ : Fin r → Fin b),
      (M.submatrix ρ κ).det ≠ 0 ∧
      ∀ (L : Type*) [Field L] (σ : R →+* L),
        σ (M.submatrix ρ κ).det ≠ 0 → (M.map σ).rank = r := by
  let i := algebraMap R (FractionRing R)
  obtain ⟨ρ, κ, hnz⟩ := sparseRank_existsNonzeroMinor (M.map i) hr
  refine ⟨ρ, κ, ?_, ?_⟩
  · intro h
    exact hnz (by rw [sparseRank_det_map, h, map_zero])
  intro L _ σ hσ
  have hdet : ((M.map σ).submatrix ρ κ).det ≠ 0 := by
    rwa [sparseRank_det_map]
  have hlower := Matrix.rank_submatrix_le (M.map σ) ρ κ
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hlower
  refine le_antisymm ?_ hlower
  obtain ⟨ρ', κ', hs⟩ := sparseRank_existsNonzeroMinor (M.map σ) rfl
  have hraw : (M.submatrix ρ' κ').det ≠ 0 := by
    intro h
    exact hs (by rw [sparseRank_det_map, h, map_zero])
  have hfrac : ((M.map i).submatrix ρ' κ').det ≠ 0 := by
    rw [sparseRank_det_map]
    exact fun h => hraw (IsFractionRing.to_map_eq_zero_iff.mp h)
  have hle := Matrix.rank_submatrix_le (M.map i) ρ' κ'
  have hi : (M.map i).rank = r := hr
  rwa [Matrix.rank_of_det_ne_zero hfrac, Fintype.card_fin, hi] at hle

#print axioms sparseRank_certificate

end

section -- SparseRankCoprime


set_option autoImplicit false

namespace SparseRatInterp

/-- Full row rank of the shifted coefficient matrix expresses the constant polynomial
as a linear combination of the shifts, so every common divisor is a unit. -/
theorem joint_coprime_of_coeff_rank
    {K : Type*} [Field K] {N δ : ℕ}
    (f : Fin N → Polynomial K) (hδ : 1 ≤ δ)
    (hdeg : ∀ j, (f j).natDegree ≤ δ)
    (hr : (Matrix.of (fun (r : Fin (2 * δ)) (c : Fin N × Fin δ) =>
      (Polynomial.X ^ (c.2 : ℕ) * f c.1).coeff (r : ℕ))).rank = 2 * δ) :
    ∀ c : Polynomial K, (∀ j, c ∣ f j) → IsUnit c := by
  let q (c : Fin N × Fin δ) : Polynomial K := Polynomial.X ^ (c.2 : ℕ) * f c.1
  let B : Matrix (Fin (2 * δ)) (Fin N × Fin δ) K :=
    Matrix.of fun r c => (q c).coeff (r : ℕ)
  have hrange : LinearMap.range B.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change B.rank = Module.finrank K (Fin (2 * δ) → K)
    rw [Module.finrank_pi, Fintype.card_fin]
    exact hr
  obtain ⟨u, hu⟩ := (LinearMap.range_eq_top.mp hrange)
    (fun r : Fin (2 * δ) => (1 : Polynomial K).coeff (r : ℕ))
  have hrepresentation :
      ∑ c : Fin N × Fin δ, Polynomial.C (u c) * q c = 1 := by
    apply Polynomial.ext
    intro i
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul]
    by_cases hi : i < 2 * δ
    · have hui := congrFun hu ⟨i, hi⟩
      simpa only [B, Matrix.coe_mulVecLin, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm]
        using hui
    · have hzero (c : Fin N × Fin δ) : (q c).coeff i = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine Polynomial.natDegree_mul_le.trans_lt ?_
        have hc := c.2.isLt
        rw [Polynomial.natDegree_X_pow]
        have hj := hdeg c.1
        omega
      have hone : (1 : Polynomial K).coeff i = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [Polynomial.natDegree_one]
        omega
      simp only [hzero, hone, mul_zero, Finset.sum_const_zero]
  intro c hc
  apply isUnit_of_dvd_one
  rw [← hrepresentation]
  apply Finset.dvd_sum
  intro j _
  exact dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (hc j.1) (Polynomial.X ^ (j.2 : ℕ))) (Polynomial.C (u j))

#print axioms joint_coprime_of_coeff_rank

end SparseRatInterp

end

section -- SparseSylvester


set_option autoImplicit false

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

/-- All shifted univariate coefficients of one input use the same set of tail exponents. -/
theorem sylvester_columns_support {E : Type} [Field E] (n s d N : ℕ)
    (f : Fin N → MvPolynomial (Fin (n + 1)) E) (hf : ∀ j, InP s d (f j)) :
    ∀ j : Fin N, ∃ A : Finset (Fin n →₀ ℕ), A.card ≤ s ∧
      (∀ μ ∈ A, ∀ i, μ i ≤ d) ∧
      ∀ k r : ℕ, ((Polynomial.X ^ k * finSuccEquiv E n (f j)).coeff r).support ⊆ A := by
  classical
  intro j
  refine ⟨(f j).support.image Finsupp.tail, Finset.card_image_le.trans (hf j).1, ?_, ?_⟩
  · intro μ hμ i
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hμ
    exact (monomial_le_degreeOf i.succ ha).trans ((hf j).2 i.succ)
  · intro k r
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hkr
    · intro μ hμ
      have hmem : μ.cons (r - k) ∈ (f j).support :=
        mem_support_coeff_finSuccEquiv.mp hμ
      exact Finset.mem_image.mpr ⟨μ.cons (r - k), hmem, Finsupp.tail_cons (r - k) μ⟩
    · simp

#print axioms sylvester_columns_support

end SparseRatInterp

end

section -- SparseLemma31


namespace SparseRatInterp

open MvPolynomial SparseLowFactors.BoundedDeg

theorem lemma31_checked {E : Type} [Field E] (n s d N : ℕ)
    (f : Fin N → MvPolynomial (Fin (n + 1)) E) (hf : ∀ j, InP s d (f j))
    (hgcd : ∀ c : Polynomial (FractionRing (MvPolynomial (Fin n) E)),
      (∀ j, c ∣ (finSuccEquiv E n (f j)).map
        (algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)))) →
      IsUnit c)
    (δ : ℕ) (hδ : δ = Finset.univ.sup fun j => (finSuccEquiv E n (f j)).natDegree)
    (hδ1 : 1 ≤ δ) :
    ∃ Φ : MvPolynomial (Fin n) E, Φ ≠ 0 ∧ IsSparse (s ^ (2 * δ)) Φ ∧ IndDegLE (2 * δ * d) Φ ∧
      ∀ (L : Type) [Field L] (σ : MvPolynomial (Fin n) E →+* L), σ Φ ≠ 0 →
        ∀ c : Polynomial L, (∀ j, c ∣ (finSuccEquiv E n (f j)).map σ) → IsUnit c := by
  let R := MvPolynomial (Fin n) E
  let p (j : Fin N) : Polynomial R := finSuccEquiv E n (f j)
  let jIndex : Fin (N * δ) ≃ Fin N × Fin δ := finProdFinEquiv.symm
  let M : Matrix (Fin (2 * δ)) (Fin (N * δ)) R :=
    Matrix.of fun i j => (Polynomial.X ^ ((jIndex j).2 : ℕ) * p (jIndex j).1).coeff i
  have hmapping {L : Type} [Field L] (σ : R →+* L) :
      (M.map σ).rank = (Matrix.of fun (i : Fin (2 * δ)) (j : Fin N × Fin δ) =>
        (Polynomial.X ^ (j.2 : ℕ) * (p j.1).map σ).coeff i).rank := by
    let B : Matrix (Fin (2 * δ)) (Fin N × Fin δ) L :=
      Matrix.of fun i j => (Polynomial.X ^ (j.2 : ℕ) * (p j.1).map σ).coeff i
    have he : M.map σ = B.submatrix (Equiv.refl _) jIndex := by
      ext i j
      change σ ((Polynomial.X ^ ((jIndex j).2 : ℕ) * p (jIndex j).1).coeff i) =
        (Polynomial.X ^ ((jIndex j).2 : ℕ) * (p (jIndex j).1).map σ).coeff i
      rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    rw [he, Matrix.rank_submatrix]
  have hδmap : δ = Finset.univ.sup fun j =>
      ((p j).map (algebraMap R (FractionRing R))).natDegree := by
    simpa only [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R (FractionRing R)),
      p, R] using hδ
  have hR : (M.map (algebraMap R (FractionRing R))).rank = 2 * δ :=
    (hmapping _).trans (replayed_claim32 N δ (fun j => (p j).map (algebraMap R (FractionRing R))) hgcd hδmap hδ1)
  have hcol : ∀ j : Fin (N * δ), ∃ A : Finset (Fin n →₀ ℕ), A.card ≤ s ∧
      (∀ μ ∈ A, ∀ i, μ i ≤ d) ∧ ∀ i : Fin (2 * δ), (M i j).support ⊆ A := by
    intro j
    obtain ⟨A, hA, hD, hsupport⟩ := sylvester_columns_support n s d N f hf (jIndex j).1
    exact ⟨A, hA, hD, fun i => hsupport (jIndex j).2 i⟩
  obtain ⟨ρ, κ, hne, hcert⟩ := sparseRank_certificate M hR
  obtain ⟨hs, hd⟩ := claim_3_3_minor_bounds n (2 * δ) (N * δ) s d M hcol (2 * δ) ρ κ
  refine ⟨(M.submatrix ρ κ).det, hne, hs, hd, ?_⟩
  intro L _ σ hσ
  have hdeg (j : Fin N) : (p j).natDegree ≤ δ := by
    rw [hδ]
    exact Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ j)
  have hσrank := (hmapping σ).symm.trans (hcert L σ hσ)
  exact joint_coprime_of_coeff_rank (fun j => (p j).map σ) hδ1
    (fun j => Polynomial.natDegree_map_le.trans (hdeg j)) hσrank

end SparseRatInterp

#print axioms SparseRatInterp.lemma31_checked

end

namespace SparseRatInterp

theorem _root_.solution {E : Type} [Field E] (n s d N : ℕ)
    (f : Fin N → MvPolynomial (Fin (n + 1)) E) (hf : ∀ j, InP s d (f j))
    (hgcd : ∀ c : Polynomial (FractionRing (MvPolynomial (Fin n) E)),
      (∀ j, c ∣ (finSuccEquiv E n (f j)).map
        (algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)))) →
      IsUnit c)
    (δ : ℕ) (hδ : δ = Finset.univ.sup fun j => (finSuccEquiv E n (f j)).natDegree)
    (hδ1 : 1 ≤ δ) :
    ∃ Φ : MvPolynomial (Fin n) E, Φ ≠ 0 ∧ IsSparse (s ^ (2 * δ)) Φ ∧ IndDegLE (2 * δ * d) Φ ∧
      ∀ (L : Type) [Field L] (σ : MvPolynomial (Fin n) E →+* L), σ Φ ≠ 0 →
        ∀ c : Polynomial L, (∀ j, c ∣ (finSuccEquiv E n (f j)).map σ) → IsUnit c := lemma31_checked n s d N f hf hgcd δ hδ hδ1

end SparseRatInterp
