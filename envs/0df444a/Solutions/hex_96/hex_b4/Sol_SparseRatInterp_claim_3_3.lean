-- Prove2me | solution 1 for SparseRatInterp.claim_3_3
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T13:37:43.164766+00:00
-- url     : https://prove2.me/submissions/7fe3c435-a00d-44ea-a81f-abc94082bf81

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_b5.hex_8c.Def_SparseLowFactors_BoundedDeg_Normalization
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes

open MvPolynomial SparseLowFactors.BoundedDeg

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
    simp only [rowTerm, MvPolynomial.notMem_support_iff.mp he, map_zero]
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

section -- SparseClaim33


namespace SparseRatInterp

open MvPolynomial SparseLowFactors.BoundedDeg

theorem claim33_checked {F : Type} [Field F] (n a b s d : ℕ)
    (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin n) F))
    (hcol : ∀ j : Fin b, ∃ A : Finset (Fin n →₀ ℕ), A.card ≤ s ∧ (∀ μ ∈ A, ∀ i, μ i ≤ d) ∧
      ∀ r : Fin a, (M r j).support ⊆ A) :
    (∀ (k : ℕ) (ρ : Fin k → Fin a) (κ : Fin k → Fin b),
      IsSparse (s ^ k) (M.submatrix ρ κ).det ∧ IndDegLE (k * d) (M.submatrix ρ κ).det) ∧
    ∀ r : ℕ, 1 ≤ r →
      (M.map (algebraMap (MvPolynomial (Fin n) F)
        (FractionRing (MvPolynomial (Fin n) F)))).rank = r →
      ∃ Φ : MvPolynomial (Fin n) F, Φ ≠ 0 ∧ IsSparse (s ^ r) Φ ∧ IndDegLE (r * d) Φ ∧
        ∀ (L : Type) [Field L] [Algebra F L] (σ : MvPolynomial (Fin n) F →ₐ[F] L),
          σ Φ ≠ 0 → (M.map σ).rank = r := by
  have hbounds := claim_3_3_minor_bounds n a b s d M hcol
  refine ⟨hbounds, ?_⟩
  intro r _ hrank
  obtain ⟨ρ, κ, hnz, hpres⟩ := sparseRank_certificate M hrank
  obtain ⟨hs, hd⟩ := hbounds r ρ κ
  refine ⟨(M.submatrix ρ κ).det, hnz, hs, hd, ?_⟩
  intro L _ _ σ hσ
  exact hpres L σ.toRingHom hσ

end SparseRatInterp

#print axioms SparseRatInterp.claim33_checked

end

namespace SparseRatInterp

theorem _root_.solution {F : Type} [Field F] (n a b s d : ℕ)
    (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin n) F))
    (hcol : ∀ j : Fin b, ∃ A : Finset (Fin n →₀ ℕ), A.card ≤ s ∧ (∀ μ ∈ A, ∀ i, μ i ≤ d) ∧
      ∀ r : Fin a, (M r j).support ⊆ A) :
    (∀ (k : ℕ) (ρ : Fin k → Fin a) (κ : Fin k → Fin b),
      IsSparse (s ^ k) (M.submatrix ρ κ).det ∧ IndDegLE (k * d) (M.submatrix ρ κ).det) ∧
    ∀ r : ℕ, 1 ≤ r →
      (M.map (algebraMap (MvPolynomial (Fin n) F)
        (FractionRing (MvPolynomial (Fin n) F)))).rank = r →
      ∃ Φ : MvPolynomial (Fin n) F, Φ ≠ 0 ∧ IsSparse (s ^ r) Φ ∧ IndDegLE (r * d) Φ ∧
        ∀ (L : Type) [Field L] [Algebra F L] (σ : MvPolynomial (Fin n) F →ₐ[F] L),
          σ Φ ≠ 0 → (M.map σ).rank = r := claim33_checked n a b s d M hcol

end SparseRatInterp
