-- Prove2me | solution 1 for BorderD4.proposition_4_13
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:38:38.298116+00:00
-- url     : https://prove2.me/submissions/603b8cca-7a13-4074-8f11-127296afde29

import Mathlib
set_option autoImplicit false

open MvPolynomial
open scoped PowerSeries

namespace P2M_b4a2c305

/-- Generic bound on the total degree of a determinant with entrywise degree bounds. -/
theorem det_totalDegree_le {σ R : Type*} [CommRing R] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (MvPolynomial σ R)) (r c : Fin N → ℕ)
    (h : ∀ i j, M i j ≠ 0 → (M i j).totalDegree + r i ≤ c j) :
    M.det.totalDegree ≤ (∑ j, c j) - ∑ i, r i := by
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun τ _ => ?_
  have hterm : (Equiv.Perm.sign τ • ∏ i, M (τ i) i).totalDegree =
      (∏ i, M (τ i) i).totalDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1
    · rw [h1, one_smul]
    · rw [h1, Units.neg_smul, one_smul, MvPolynomial.totalDegree_neg]
  rw [hterm]
  by_cases hz : ∃ i, M (τ i) i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [Finset.prod_eq_zero (f := fun j => M (τ j) j) (Finset.mem_univ i) hi,
      MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  · push Not at hz
    have h1 : (∏ i, M (τ i) i).totalDegree ≤ ∑ i, (M (τ i) i).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    have h2 : ∑ i, ((M (τ i) i).totalDegree + r (τ i)) ≤ ∑ i, c i :=
      Finset.sum_le_sum fun i _ => h (τ i) i (hz i)
    have h3 : ∑ i, r (τ i) = ∑ i, r i := Equiv.sum_comp τ r
    rw [Finset.sum_add_distrib, h3] at h2
    omega

theorem sylvester_entry_bound {σ R : Type*} [CommRing R] (f g : Polynomial (MvPolynomial σ R))
    (m n A B : ℕ)
    (hf : ∀ k, f.coeff k ≠ 0 → (f.coeff k).totalDegree + k ≤ A)
    (hg : ∀ k, g.coeff k ≠ 0 → (g.coeff k).totalDegree + k ≤ B)
    (i j : Fin (m + n)) (hij : Polynomial.sylvester f g m n i j ≠ 0) :
    (Polynomial.sylvester f g m n i j).totalDegree + (i : ℕ) ≤
      Fin.addCases (motive := fun _ => ℕ) (fun j₁ : Fin m => B + j₁) (fun j₁ : Fin n => A + j₁) j := by
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left] at hij ⊢
    split_ifs at hij ⊢ with hmem
    · have := hg _ hij
      rw [Set.mem_Icc] at hmem
      omega
    · exact absurd rfl hij
  | right j₁ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right] at hij ⊢
    split_ifs at hij ⊢ with hmem
    · have := hf _ hij
      rw [Set.mem_Icc] at hmem
      omega
    · exact absurd rfl hij

theorem resultant_totalDegree_le {σ R : Type*} [CommRing R] (f g : Polynomial (MvPolynomial σ R))
    (m n A B : ℕ)
    (hf : ∀ k, f.coeff k ≠ 0 → (f.coeff k).totalDegree + k ≤ A)
    (hg : ∀ k, g.coeff k ≠ 0 → (g.coeff k).totalDegree + k ≤ B) :
    (Polynomial.resultant f g m n).totalDegree ≤ m * B + n * A - m * n := by
  have key := det_totalDegree_le (Polynomial.sylvester f g m n) (fun i => (i : ℕ))
    (fun j => Fin.addCases (motive := fun _ => ℕ) (fun j₁ : Fin m => B + j₁)
      (fun j₁ : Fin n => A + j₁) j)
    (fun i j hij => sylvester_entry_bound f g m n A B hf hg i j hij)
  unfold Polynomial.resultant
  refine key.trans (le_of_eq ?_)
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Nat.mul_comm n m]
  omega

theorem arith (d D : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ D) :
    d * (D - 1) + (d - 1) * D - d * (d - 1) ≤ D * (D - 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, d = a + 1 := ⟨d - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, D = a + 1 + b := ⟨D - (a + 1), by omega⟩
  have e1 : a + 1 + b - 1 = a + b := by omega
  have e2 : a + 1 - 1 = a := by omega
  rw [e1, e2, tsub_le_iff_right]
  nlinarith [sq_nonneg b]

end P2M_b4a2c305

open P2M_b4a2c305 in
theorem solution {L σ : Type*} [Field L] [CharZero L] [Fintype σ] [Nonempty σ]
    (f : Polynomial (MvPolynomial σ L)) (hf : Irreducible f) (hd : 1 ≤ f.natDegree) {D : ℕ}
    (hD : ∀ i ∈ f.support, (f.coeff i).totalDegree + i ≤ D) :
    Polynomial.resultant f (Polynomial.derivative f) ≠ 0 ∧
    (Polynomial.resultant f (Polynomial.derivative f)).totalDegree ≤ D * (D - 1) ∧
    (∀ (c : σ → L) (γ : L), (f.map (eval c)).eval γ = 0 →
      eval c (Polynomial.resultant f (Polynomial.derivative f)) ≠ 0 →
        ((Polynomial.derivative f).map (eval c)).eval γ ≠ 0) ∧
    (∀ c : σ → L, eval c (Polynomial.resultant f (Polynomial.derivative f)) ≠ 0 →
      eval c f.leadingCoeff ≠ 0 ∧ (f.map (eval c)).natDegree = f.natDegree) := by
  have hf0 : f ≠ 0 := hf.ne_zero
  have hdD : f.natDegree ≤ D := by
    have hmem : f.natDegree ∈ f.support := Polynomial.natDegree_mem_support_of_nonzero hf0
    have := hD _ hmem
    omega
  have hRes : Polynomial.resultant f (Polynomial.derivative f) =
      Polynomial.resultant f (Polynomial.derivative f) f.natDegree (f.natDegree - 1) := by
    rw [Polynomial.natDegree_derivative]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- nonvanishing via the fraction field
    have hprim : f.IsPrimitive := hf.isPrimitive (by omega)
    have hinj : Function.Injective (algebraMap (MvPolynomial σ L) (FractionRing (MvPolynomial σ L))) :=
      IsFractionRing.injective _ _
    have hirrK : Irreducible (f.map (algebraMap (MvPolynomial σ L) (FractionRing (MvPolynomial σ L)))) :=
      (hprim.irreducible_iff_irreducible_map_fraction_map).mp hf
    have hsep := hirrK.separable
    have hne := Polynomial.resultant_ne_zero _ _ hsep
    rw [Polynomial.derivative_map, Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.resultant_map_map] at hne
    intro h0
    apply hne
    rw [h0, map_zero]
  · -- degree bound
    have hfb : ∀ k, f.coeff k ≠ 0 → (f.coeff k).totalDegree + k ≤ D := fun k hk =>
      hD k (Polynomial.mem_support_iff.mpr hk)
    have hgb : ∀ k, (Polynomial.derivative f).coeff k ≠ 0 →
        ((Polynomial.derivative f).coeff k).totalDegree + k ≤ D - 1 := by
      intro k hk
      rw [Polynomial.coeff_derivative] at hk ⊢
      have hk1 : f.coeff (k + 1) ≠ 0 := by
        intro h; apply hk; rw [h, zero_mul]
      have h1 := hfb (k + 1) hk1
      have h2 : (f.coeff (k + 1) * ((k : MvPolynomial σ L) + 1)).totalDegree ≤
          (f.coeff (k + 1)).totalDegree := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have : ((k : MvPolynomial σ L) + 1) = MvPolynomial.C ((k : L) + 1) := by simp
        rw [this, MvPolynomial.totalDegree_C, add_zero]
      omega
    have := resultant_totalDegree_le f (Polynomial.derivative f) f.natDegree (f.natDegree - 1)
      D (D - 1) hfb hgb
    rw [hRes]
    exact this.trans (arith _ _ hd hdD)
  · intro c γ hfγ hres hf'γ
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
      (m := f.natDegree) (n := (Polynomial.derivative f).natDegree) f (Polynomial.derivative f)
      le_rfl le_rfl (Or.inl (by omega))
    apply hres
    have := congrArg (fun P => (P.map (eval c)).eval γ) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.map_C, Polynomial.eval_C] at this
    rw [hfγ, hf'γ] at this
    rw [← this]
    ring
  · intro c hres
    have hdeg : 0 < f.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
    have hR := Polynomial.resultant_deriv hdeg
    rw [hRes, hR, map_mul, map_mul] at hres
    have hl : eval c f.leadingCoeff ≠ 0 := fun h => hres (by rw [h]; ring)
    exact ⟨hl, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hl⟩
