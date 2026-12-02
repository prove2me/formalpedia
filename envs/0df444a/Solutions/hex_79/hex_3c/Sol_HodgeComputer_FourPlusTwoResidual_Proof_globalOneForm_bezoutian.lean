-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_bezoutian
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T15:56:07.198162+00:00
-- url     : https://prove2.me/submissions/105a10f9-1764-4317-8a73-57b754195cce

import Definitions.hex_57.hex_43.Def_HodgeComputerFPT_GlobalOneForm_Bezoutian
import Definitions.hex_58.hex_46.Def_HodgeComputerFormal_ExteriorAlgebraCompat

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial BigOperators

namespace FptGlobalOneForm

/-! ## Part 1: Scheja–Storch `n`-Variable Bezoutian & Frobenius Trace Theorem -/

section SchejaStorch

/-! ### 1.1 Dimension-Free Determinant Identity for `det(diag Δ + E)` with `E *ᵥ e = 0` -/

section DetDiagAdd

/-- Permutations of `Fin n` fixing every element of `T : Finset (Fin n)` are in bijection with
`Equiv.Perm {i : Fin n // i ∉ T}` via `Equiv.Perm.ofSubtype`. -/
private lemma det_diag_add_expand {R : Type*} [CommRing R] {n : ℕ}
    (Δ : Fin n → R) (E : Matrix (Fin n) (Fin n) R) :
    (Matrix.diagonal Δ + E).det =
      ∑ T : Finset (Fin n), (∏ i ∈ T, Δ i) *
        (E.submatrix (Subtype.val : {i : Fin n // i ∉ T} → Fin n) Subtype.val).det := by
  classical
  rw [Matrix.det_apply]
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, (Matrix.diagonal Δ + E) (σ i) i =
        ∑ T : Finset (Fin n),
          (∏ i ∈ T, Matrix.diagonal Δ (σ i) i) * (∏ i ∈ Finset.univ \ T, E (σ i) i) := by
    intro σ
    have h1 : ∏ i : Fin n, (Matrix.diagonal Δ + E) (σ i) i =
        ∏ i ∈ (Finset.univ : Finset (Fin n)), (Matrix.diagonal Δ (σ i) i + E (σ i) i) := by
      rfl
    rw [h1, Finset.prod_add, Finset.powerset_univ]
  simp_rw [hprod, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  -- Only permutations `σ` fixing every `i ∈ T` have nonzero `∏ i ∈ T, diagonal Δ (σ i) i`!
  let fixesT : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun σ => ∀ i ∈ T, σ i = i)
  have hfilt : ∑ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • ((∏ i ∈ T, Matrix.diagonal Δ (σ i) i) * ∏ i ∈ Finset.univ \ T, E (σ i) i) =
      ∑ σ ∈ fixesT, (∏ i ∈ T, Δ i) * (Equiv.Perm.sign σ • ∏ i ∈ Finset.univ \ T, E (σ i) i) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun σ : Equiv.Perm (Fin n) => ∀ i ∈ T, σ i = i) Finset.univ)]
    · refine Finset.sum_congr rfl fun σ hσ => ?_
      have hfix : ∀ i ∈ T, σ i = i := (Finset.mem_filter.mp hσ).2
      have hd : ∏ i ∈ T, Matrix.diagonal Δ (σ i) i = ∏ i ∈ T, Δ i :=
        Finset.prod_congr rfl fun i hi => by rw [hfix i hi, Matrix.diagonal_apply_eq]
      rw [hd, ← mul_smul_comm]
    · intro σ _ hnot
      have hnotfix : ¬ ∀ i ∈ T, σ i = i := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      push Not at hnotfix
      obtain ⟨i₀, hi₀, hne⟩ := hnotfix
      have hzero : ∏ i ∈ T, Matrix.diagonal Δ (σ i) i = 0 :=
        Finset.prod_eq_zero hi₀ (Matrix.diagonal_apply_ne Δ hne)
      rw [hzero, zero_mul, smul_zero]
  change ∑ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • ((∏ i ∈ T, Matrix.diagonal Δ (σ i) i) * ∏ i ∈ Finset.univ \ T, E (σ i) i) = _
  rw [hfilt, ← Finset.mul_sum, Matrix.det_apply]
  congr 1
  -- Biject `Equiv.Perm {i : Fin n // i ∉ T}` with `fixesT` via `Equiv.Perm.ofSubtype`:
  refine (Finset.sum_bij (fun τ _ => Equiv.Perm.ofSubtype τ) ?_ ?_ ?_ ?_).symm
  · intro τ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    exact Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not.mpr hi)
  · intro τ₁ _ τ₂ _ h
    exact Equiv.Perm.ofSubtype_injective h
  · intro σ hσ
    have hfix : ∀ i ∈ T, σ i = i := (Finset.mem_filter.mp hσ).2
    have hmem : ∀ i : Fin n, σ i ∉ T ↔ i ∉ T := fun i => by
      constructor
      · intro hσi hi
        exact hσi (by rwa [hfix i hi])
      · intro hi hσi
        have h1 : σ (σ i) = σ i := hfix (σ i) hσi
        exact hi (by rwa [σ.injective h1] at hσi)
    refine ⟨σ.subtypePerm hmem, Finset.mem_univ _, ?_⟩
    apply Equiv.ext; intro i
    by_cases hi : i ∈ T
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (σ.subtypePerm hmem) (show ¬ (i ∉ T) from not_not.mpr hi), hfix i hi]
    · rw [Equiv.Perm.ofSubtype_apply_of_mem (σ.subtypePerm hmem) hi]
      rfl
  · intro τ _
    rw [Equiv.Perm.sign_ofSubtype]
    congr 1
    refine Finset.prod_bij (fun (i : {i : Fin n // i ∉ T}) _ => i.1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, i.2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro i hi; exact ⟨⟨i, (Finset.mem_sdiff.mp hi).2⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      change E (τ i).1 i.1 = E (Equiv.Perm.ofSubtype τ i.1) i.1
      rw [Equiv.Perm.ofSubtype_apply_of_mem τ i.2]

/-- Kernel of the projection `MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R` killing `X i` for
`i ∈ T` is contained in `Ideal.span {X i | i ∈ T}`. -/
private lemma ker_killSubset_le {R : Type*} [CommRing R] {n : ℕ} (T : Finset (Fin n))
    (p : MvPolynomial (Fin n) R)
    (hp : MvPolynomial.aeval (fun i : Fin n => if i ∈ T then (0 : MvPolynomial (Fin n) R) else MvPolynomial.X i) p = 0) :
    p ∈ Ideal.span (Set.range fun i : T => (MvPolynomial.X i.1 : MvPolynomial (Fin n) R)) := by
  classical
  let φ : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
    MvPolynomial.aeval (fun i : Fin n => if i ∈ T then (0 : MvPolynomial (Fin n) R) else MvPolynomial.X i)
  let I : Ideal (MvPolynomial (Fin n) R) :=
    Ideal.span (Set.range fun i : T => (MvPolynomial.X i.1 : MvPolynomial (Fin n) R))
  have hmon_zero : ∀ (m : Fin n →₀ ℕ) (c : R), (∃ i ∈ T, m i ≠ 0) →
      φ (MvPolynomial.monomial m c) = 0 ∧ MvPolynomial.monomial m c ∈ I := by
    intro m c ⟨i₀, hi₀T, hmi₀⟩
    have hi₀supp : i₀ ∈ m.support := Finsupp.mem_support_iff.mpr hmi₀
    constructor
    · rw [MvPolynomial.aeval_monomial, Finsupp.prod]
      have hprod0 : ∏ i ∈ m.support, (if i ∈ T then (0 : MvPolynomial (Fin n) R) else MvPolynomial.X i) ^ m i = 0 :=
        Finset.prod_eq_zero hi₀supp (by simp [hi₀T, zero_pow hmi₀])
      rw [hprod0, mul_zero]
    · rw [MvPolynomial.monomial_eq, Finsupp.prod]
      have hfactor : ∏ i ∈ m.support, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ m i =
          (∏ i ∈ m.support.erase i₀, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ m i) *
            ((MvPolynomial.X i₀ : MvPolynomial (Fin n) R) ^ (m i₀ - 1) * MvPolynomial.X i₀) := by
        rw [← Finset.prod_erase_mul m.support _ hi₀supp, ← pow_succ,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hmi₀)]
      rw [hfactor, ← mul_assoc, ← mul_assoc]
      exact I.mul_mem_left _ (Ideal.subset_span ⟨⟨i₀, hi₀T⟩, rfl⟩)
  have hmon_fix : ∀ (m : Fin n →₀ ℕ) (c : R), (∀ i ∈ T, m i = 0) →
      φ (MvPolynomial.monomial m c) = MvPolynomial.monomial m c := by
    intro m c hfree
    rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hiT : i ∉ T := fun h => Finsupp.mem_support_iff.mp hi (hfree i h)
    simp [hiT]
  -- Split `p = p_free + p_ideal`: `φ p = p_free = 0`, hence `p = p_ideal ∈ I`!
  let Sfree : Finset (Fin n →₀ ℕ) := p.support.filter (fun m => ∀ i ∈ T, m i = 0)
  let Sideal : Finset (Fin n →₀ ℕ) := p.support.filter (fun m => ¬ ∀ i ∈ T, m i = 0)
  have hsplit : p = (∑ m ∈ Sfree, MvPolynomial.monomial m (p.coeff m)) +
      (∑ m ∈ Sideal, MvPolynomial.monomial m (p.coeff m)) := by
    conv_lhs => rw [p.as_sum]
    exact (Finset.sum_filter_add_sum_filter_not p.support _ _).symm
  have hφ_free : φ (∑ m ∈ Sfree, MvPolynomial.monomial m (p.coeff m)) =
      ∑ m ∈ Sfree, MvPolynomial.monomial m (p.coeff m) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun m hm => hmon_fix m (p.coeff m) (Finset.mem_filter.mp hm).2
  have hφ_ideal : φ (∑ m ∈ Sideal, MvPolynomial.monomial m (p.coeff m)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hnot := (Finset.mem_filter.mp hm).2
    push Not at hnot
    exact (hmon_zero m (p.coeff m) hnot).1
  have hp_free_zero : ∑ m ∈ Sfree, MvPolynomial.monomial m (p.coeff m) = 0 := by
    have h0 : φ p = 0 := hp
    rw [hsplit, map_add, hφ_free, hφ_ideal, add_zero] at h0
    exact h0
  rw [hsplit, hp_free_zero, zero_add]
  refine I.sum_mem fun m hm => ?_
  have hnot := (Finset.mem_filter.mp hm).2
  push Not at hnot
  exact (hmon_zero m (p.coeff m) hnot).2

/-- **Dimension-Free Determinant Lemma (`det_diag_add_sub_prod_mem`):**
Over ANY integral domain `R` and `S = R[e₀, …, eₙ₋₁]`, if `E : Mₙ(S)` annihilates the variable
vector `e = (X 0, …, X (n-1))`, then for ANY `Δ : Fin n → S`,
`det(diag Δ + E) - ∏ i, Δ i ∈ Ideal.span {X i * Δ i | i : Fin n}`. -/
theorem det_diag_add_sub_prod_mem {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (Δ : Fin n → MvPolynomial (Fin n) R)
    (E : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R))
    (hEe : ∀ r : Fin n, ∑ j : Fin n, E r j * MvPolynomial.X j = 0) :
    (Matrix.diagonal Δ + E).det - ∏ i : Fin n, Δ i ∈
      Ideal.span (Set.range fun i : Fin n => MvPolynomial.X i * Δ i) := by
  classical
  let S := MvPolynomial (Fin n) R
  let J : Ideal S := Ideal.span (Set.range fun i : Fin n => MvPolynomial.X i * Δ i)
  rw [det_diag_add_expand]
  -- Pull out the `T = Finset.univ` summand, where `submatrix` is `0 × 0` with det `1`:
  have huniv : (∏ i ∈ (Finset.univ : Finset (Fin n)), Δ i) *
      (E.submatrix (Subtype.val : {i : Fin n // i ∉ (Finset.univ : Finset (Fin n))} → Fin n)
        Subtype.val).det = ∏ i : Fin n, Δ i := by
    have hempty : IsEmpty {i : Fin n // i ∉ (Finset.univ : Finset (Fin n))} :=
      ⟨fun x => x.2 (Finset.mem_univ x.1)⟩
    rw [Matrix.det_isEmpty, mul_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin n))), huniv,
    add_sub_cancel_left]
  refine J.sum_mem fun T hT => ?_
  have hTne : T ≠ Finset.univ := (Finset.mem_erase.mp hT).1
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, j ∉ T := by
    by_contra hall; push Not at hall
    exact hTne (Finset.eq_univ_iff_forall.mpr hall)
  let φ : S →+* S :=
    (MvPolynomial.aeval (fun i : Fin n => if i ∈ T then (0 : S) else MvPolynomial.X i)).toRingHom
  let Esub : Matrix {i : Fin n // i ∉ T} {i : Fin n // i ∉ T} S :=
    E.submatrix Subtype.val Subtype.val
  have hMmul : (φ.mapMatrix Esub).mulVec (fun j : {i : Fin n // i ∉ T} => (MvPolynomial.X j.1 : S)) = 0 := by
    funext r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.submatrix_apply, Esub]
    have hr := congrArg φ (hEe r.1)
    rw [map_sum, map_zero] at hr
    rw [← hr]
    symm
    have hsplit : ∑ j : Fin n, φ (E r.1 j * MvPolynomial.X j) =
        ∑ j ∈ (Finset.univ \ T), φ (E r.1 j) * MvPolynomial.X j := by
      rw [← Finset.sum_subset (Finset.sdiff_subset (s := Finset.univ) (t := T))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjT : j ∉ T := (Finset.mem_sdiff.mp hj).2
        rw [map_mul]
        congr 1
        change MvPolynomial.aeval _ (MvPolynomial.X j) = MvPolynomial.X j
        simp [hjT]
      · intro j _ hnot
        have hjT : j ∈ T := by
          by_contra h
          exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        rw [map_mul]
        have hX0 : φ (MvPolynomial.X j) = 0 := by
          change MvPolynomial.aeval _ (MvPolynomial.X j) = 0
          simp [hjT]
        rw [hX0, mul_zero]
    rw [hsplit]
    exact Finset.sum_subtype (Finset.univ \ T) (p := fun j => j ∉ T) (fun j => by simp)
      (fun j => φ (E r.1 j) * MvPolynomial.X j)
  have hdet0 : φ Esub.det = 0 := by
    have h1 := congrArg (fun v => (φ.mapMatrix Esub).adjugate.mulVec v) hMmul
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    have h2 := congrFun h1 ⟨j₀, hj₀⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
    have hXne : (MvPolynomial.X j₀ : S) ≠ 0 := MvPolynomial.X_ne_zero j₀
    have hdetM : (φ.mapMatrix Esub).det = 0 := (mul_eq_zero.mp h2).resolve_right hXne
    rwa [← RingHom.map_det] at hdetM
  have hmemI : Esub.det ∈ Ideal.span (Set.range fun i : T => (MvPolynomial.X i.1 : S)) :=
    ker_killSubset_le T Esub.det hdet0
  -- Multiply by `∏ i ∈ T, Δ i`: every generator `X i` (`i ∈ T`) picks up `Δ i`!
  refine Submodule.span_induction (p := fun x _ => (∏ i ∈ T, Δ i) * x ∈ J) ?_ ?_ ?_ ?_ hmemI
  · rintro _ ⟨⟨i, hiT⟩, rfl⟩
    have hprod_eq : (∏ k ∈ T, Δ k) * MvPolynomial.X i =
        (∏ k ∈ T.erase i, Δ k) * (MvPolynomial.X i * Δ i) := by
      rw [← Finset.prod_erase_mul T Δ hiT]; ring
    rw [hprod_eq]
    exact J.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [mul_zero]; exact J.zero_mem
  · intro x y _ _ hx hy; rw [mul_add]; exact J.add_mem hx hy
  · intro a x _ hx
    rw [smul_eq_mul, mul_left_comm]
    exact J.mul_mem_left a hx

end DetDiagAdd

/-! ### 1.2 Univariate Bezoutian & Reproducing Property -/

section UnivariateBezout

/-- Univariate Bezoutian `Δ₁(p) = (p(w) - p(t)) / (w - t) ∈ R[t] ⊗_R R[w]`. -/
def uniBezout {R : Type*} [CommRing R] (p : Polynomial R) :
    Polynomial R ⊗[R] Polynomial R :=
  ∑ k ∈ Finset.range (p.natDegree + 1),
    p.coeff k • ∑ j ∈ Finset.range k,
      (Polynomial.X ^ j : Polynomial R) ⊗ₜ[R] (Polynomial.X ^ (k - 1 - j) : Polynomial R)

/-- Fundamental Bezoutian identity `(1 ⊗ X - X ⊗ 1) · Δ₁(p) = 1 ⊗ p - p ⊗ 1`. -/
theorem uniBezout_mul_sub {R : Type*} [CommRing R] (p : Polynomial R) :
    ((1 : Polynomial R) ⊗ₜ[R] Polynomial.X - Polynomial.X ⊗ₜ[R] (1 : Polynomial R)) *
      uniBezout p =
    (1 : Polynomial R) ⊗ₜ[R] p - p ⊗ₜ[R] (1 : Polynomial R) := by
  unfold uniBezout
  rw [Finset.mul_sum]
  have hterm : ∀ k : ℕ,
      ((1 : Polynomial R) ⊗ₜ[R] Polynomial.X - Polynomial.X ⊗ₜ[R] (1 : Polynomial R)) *
        (p.coeff k • ∑ j ∈ Finset.range k,
          (Polynomial.X ^ j : Polynomial R) ⊗ₜ[R] (Polynomial.X ^ (k - 1 - j) : Polynomial R)) =
      p.coeff k • ((1 : Polynomial R) ⊗ₜ[R] (Polynomial.X ^ k : Polynomial R) -
        (Polynomial.X ^ k : Polynomial R) ⊗ₜ[R] (1 : Polynomial R)) := by
    intro k
    rw [mul_smul_comm]
    congr 1
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hstep : ∀ j ∈ Finset.range m,
          ((Polynomial.X ^ j : Polynomial R) ⊗ₜ[R] (Polynomial.X ^ (m - j) : Polynomial R)) =
          ((Polynomial.X ^ j : Polynomial R) ⊗ₜ[R] (Polynomial.X ^ (m - 1 - j) : Polynomial R)) *
            ((1 : Polynomial R) ⊗ₜ[R] Polynomial.X) := by
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_succ,
          show m - 1 - j + 1 = m - j by omega]
      have h1 : ∑ j ∈ Finset.range m,
          (Polynomial.X ^ j : Polynomial R) ⊗ₜ[R] (Polynomial.X ^ (m - j) : Polynomial R) =
          (∑ j ∈ Finset.range m,
            (Polynomial.X ^ j : Polynomial R) ⊗ₜ[R] (Polynomial.X ^ (m - 1 - j) : Polynomial R)) *
            ((1 : Polynomial R) ⊗ₜ[R] Polynomial.X) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl hstep
      have hlast :
          ((1 : Polynomial R) ⊗ₜ[R] Polynomial.X - Polynomial.X ⊗ₜ[R] (1 : Polynomial R)) *
            ((Polynomial.X ^ m : Polynomial R) ⊗ₜ[R] (1 : Polynomial R)) =
          (Polynomial.X ^ m : Polynomial R) ⊗ₜ[R] Polynomial.X -
            (Polynomial.X ^ (m + 1) : Polynomial R) ⊗ₜ[R] (1 : Polynomial R) := by
        rw [sub_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one, mul_one, ← pow_succ']
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
      rw [h1, ← mul_assoc, ih, hlast, sub_mul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, one_mul, ← pow_succ]
      abel
  have hp_eq : ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • (Polynomial.X ^ k : Polynomial R) = p := by
    conv_rhs => rw [Polynomial.as_sum_range p]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
  simp_rw [hterm, smul_sub, Finset.sum_sub_distrib]
  have hL : ∑ k ∈ Finset.range (p.natDegree + 1),
      p.coeff k • ((1 : Polynomial R) ⊗ₜ[R] (Polynomial.X ^ k : Polynomial R)) =
      (1 : Polynomial R) ⊗ₜ[R] p := by
    simp_rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum]
    congr 1
  have hR : ∑ k ∈ Finset.range (p.natDegree + 1),
      p.coeff k • ((Polynomial.X ^ k : Polynomial R) ⊗ₜ[R] (1 : Polynomial R)) =
      p ⊗ₜ[R] (1 : Polynomial R) := by
    simp_rw [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
    congr 1
  rw [hL, hR]

lemma uniMu_X_pow_lt {F : Type*} [Field F] {p : Polynomial F} (hp : p.Monic)
    (_hpos : 0 < p.natDegree) {j : ℕ} (hj : j < p.natDegree) :
    uniMu p (Polynomial.X ^ j) = if j = p.natDegree - 1 then 1 else 0 := by
  change ((Polynomial.X ^ j : Polynomial F) %ₘ p).coeff (p.natDegree - 1) = _
  have hdeg : (Polynomial.X ^ j : Polynomial F).degree < p.degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hp.ne_zero]
    exact_mod_cast hj
  rw [Polynomial.modByMonic_eq_self_iff hp |>.mpr hdeg, Polynomial.coeff_X_pow]
  by_cases h : j = p.natDegree - 1
  · simp [h]
  · simp [h, Ne.symm h]

/-- **5-Line Univariate Bezoutian Reproducing Theorem:**
For any monic `p : F[X]` of positive degree and any `g : F[X]`, applying `(uniMu p ⊗ id)` to
`(g ⊗ 1) · uniBezout p` equals `g` modulo `p`. -/
theorem uniBezout_reproducing {F : Type*} [Field F] {p : Polynomial F}
    (hp : p.Monic) (hpos : 0 < p.natDegree) (g : Polynomial F) :
    let q : Polynomial F →ₐ[F] Polynomial F ⧸ Ideal.span ({p} : Set (Polynomial F)) :=
      Ideal.Quotient.mkₐ F _
    let evalL : Polynomial F ⊗[F] Polynomial F →ₗ[F]
        Polynomial F ⧸ Ideal.span ({p} : Set (Polynomial F)) :=
      TensorProduct.lift
        { toFun := fun a =>
            { toFun := fun b => uniMu p a • q b
              map_add' := fun b₁ b₂ => by rw [map_add, smul_add]
              map_smul' := fun c b => by
                rw [map_smul, smul_comm]; rfl }
          map_add' := fun a₁ a₂ => by ext b; simp [map_add, add_smul]
          map_smul' := fun c a => by
            ext b; simp only [map_smul, smul_eq_mul, mul_smul]; rfl }
    evalL ((g ⊗ₜ[F] (1 : Polynomial F)) * uniBezout p) = q g := by
  intro q evalL
  have heval_tmul : ∀ a b : Polynomial F, evalL (a ⊗ₜ[F] b) = uniMu p a • q b := fun _ _ => rfl
  have heval_mul_right : ∀ (z : Polynomial F ⊗[F] Polynomial F) (b : Polynomial F),
      evalL (z * ((1 : Polynomial F) ⊗ₜ[F] b)) = evalL z * q b := by
    intro z b
    induction z using TensorProduct.inductionOn with
    | tmul a c =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, heval_tmul, heval_tmul, map_mul, smul_mul_assoc]
    | add z₁ z₂ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂, add_mul]
  have hX_step : ∀ (a : Polynomial F),
      evalL (((Polynomial.X * a) ⊗ₜ[F] (1 : Polynomial F)) * uniBezout p) =
      q Polynomial.X * evalL ((a ⊗ₜ[F] (1 : Polynomial F)) * uniBezout p) := by
    intro a
    have hdiff :
        (((1 : Polynomial F) ⊗ₜ[F] Polynomial.X) - (Polynomial.X ⊗ₜ[F] (1 : Polynomial F))) *
          ((a ⊗ₜ[F] (1 : Polynomial F)) * uniBezout p) =
        (a ⊗ₜ[F] p) - ((a * p) ⊗ₜ[F] (1 : Polynomial F)) := by
      have hcomm : ((1 : Polynomial F) ⊗ₜ[F] Polynomial.X - Polynomial.X ⊗ₜ[F] (1 : Polynomial F)) *
          ((a ⊗ₜ[F] (1 : Polynomial F)) * uniBezout p) =
          (a ⊗ₜ[F] (1 : Polynomial F)) *
            (((1 : Polynomial F) ⊗ₜ[F] Polynomial.X - Polynomial.X ⊗ₜ[F] (1 : Polynomial F)) * uniBezout p) := by
        ring
      rw [hcomm, uniBezout_mul_sub, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one]
    have hkill : evalL ((a ⊗ₜ[F] p) - ((a * p) ⊗ₜ[F] (1 : Polynomial F))) = 0 := by
      rw [map_sub, heval_tmul, heval_tmul]
      have hqp : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have hmu : uniMu p (a * p) = 0 := uniMu_eq_zero_of_dvd hp ⟨a, mul_comm a p⟩
      rw [hqp, hmu, smul_zero, zero_smul, sub_zero]
    rw [← hdiff, sub_mul, map_sub] at hkill
    have h1 : evalL (((1 : Polynomial F) ⊗ₜ[F] Polynomial.X) *
        ((a ⊗ₜ[F] (1 : Polynomial F)) * uniBezout p)) =
        q Polynomial.X * evalL ((a ⊗ₜ[F] (1 : Polynomial F)) * uniBezout p) := by
      rw [mul_comm ((1 : Polynomial F) ⊗ₜ[F] Polynomial.X), heval_mul_right, mul_comm]
    have h2 : (Polynomial.X ⊗ₜ[F] (1 : Polynomial F)) * ((a ⊗ₜ[F] (1 : Polynomial F)) * uniBezout p) =
        ((Polynomial.X * a) ⊗ₜ[F] (1 : Polynomial F)) * uniBezout p := by
      rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [h1, h2] at hkill
    exact (sub_eq_zero.mp hkill).symm
  -- Base case `g = 1`:
  have hone : evalL (((1 : Polynomial F) ⊗ₜ[F] (1 : Polynomial F)) * uniBezout p) = 1 := by
    have h1_id : ((1 : Polynomial F) ⊗ₜ[F] (1 : Polynomial F)) * uniBezout p = uniBezout p := one_mul _
    rw [h1_id]
    unfold uniBezout
    rw [map_sum]
    rw [Finset.sum_eq_single p.natDegree]
    · rw [hp.coeff_natDegree, one_smul, map_sum]
      rw [Finset.sum_eq_single (p.natDegree - 1)]
      · rw [heval_tmul, uniMu_X_pow_lt hp hpos (by omega)]
        simp only [↓reduceIte, one_smul, Nat.sub_self, pow_zero, map_one]
      · intro j hj hne
        rw [heval_tmul, uniMu_X_pow_lt hp hpos (Finset.mem_range.mp hj)]
        simp only [hne, ↓reduceIte, zero_smul]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · intro k hk hkne
      have hklt : k < p.natDegree := by
        have := Finset.mem_range.mp hk; omega
      rw [map_smul, map_sum]
      have h0 : ∑ j ∈ Finset.range k,
          evalL ((Polynomial.X ^ j : Polynomial F) ⊗ₜ[F] (Polynomial.X ^ (k - 1 - j) : Polynomial F)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rw [heval_tmul, uniMu_X_pow_lt hp hpos (lt_trans hjk hklt)]
        simp only [show j ≠ p.natDegree - 1 by omega, ↓reduceIte, zero_smul]
      rw [h0, smul_zero]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
  -- Induct on `g : Polynomial F`:
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂ =>
    rw [TensorProduct.add_tmul, add_mul, map_add, map_add, h₁, h₂]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul,
      ← TensorProduct.smul_tmul', smul_mul_assoc, map_smul, map_smul]
    congr 1
    induction k with
    | zero => simpa using hone
    | succ m ih =>
      rw [pow_succ', hX_step, ih, map_mul]

end UnivariateBezout

/-! ### 1.3 `n`-Variable Polynomial Difference Quotients & Bezoutian Matrix -/

section MvDiffQuot

/-- Left embedding `x_i ↦ X (Sum.inl i)` into `R[x₀..xₙ₋₁, y₀..yₙ₋₁]`. -/
def inlPoly {R : Type*} [CommRing R] {n : ℕ} :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n ⊕ Fin n) R :=
  MvPolynomial.rename Sum.inl

/-- Right embedding `y_i ↦ X (Sum.inr i)` into `R[x₀..xₙ₋₁, y₀..yₙ₋₁]`. -/
def inrPoly {R : Type*} [CommRing R] {n : ℕ} :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n ⊕ Fin n) R :=
  MvPolynomial.rename Sum.inr

/-- Diagonal specialization `x_i, y_i ↦ X i` from `R[x, y]` to `R[x]`. -/
def diagPoly {R : Type*} [CommRing R] {n : ℕ} :
    MvPolynomial (Fin n ⊕ Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X MvPolynomial.X)

lemma diagPoly_inl {R : Type*} [CommRing R] {n : ℕ} (f : MvPolynomial (Fin n) R) :
    diagPoly (inlPoly f) = f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [inlPoly, diagPoly]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f i hf => rw [map_mul, map_mul, hf]; simp [inlPoly, diagPoly]

lemma diagPoly_inr {R : Type*} [CommRing R] {n : ℕ} (f : MvPolynomial (Fin n) R) :
    diagPoly (inrPoly f) = f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [inrPoly, diagPoly]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f i hf => rw [map_mul, map_mul, hf]; simp [inrPoly, diagPoly]

/-- Existence of exact `n`-variable difference quotients `C : Fin n → R[x, y]` for any `f : R[x]`:
1. `f(y) - f(x) = ∑ j, C j * (y_j - x_j)`, and
2. `C j (x, x) = ∂_j f(x)`. -/
theorem exists_mvDiffQuot {R : Type*} [CommRing R] {n : ℕ} (f : MvPolynomial (Fin n) R) :
    ∃ C : Fin n → MvPolynomial (Fin n ⊕ Fin n) R,
      inrPoly f - inlPoly f =
        ∑ j : Fin n, C j * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) ∧
      ∀ j : Fin n, diagPoly (C j) = MvPolynomial.pderiv j f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0, ?_, fun j => ?_⟩
    · simp [inlPoly, inrPoly]
    · simp
  | add f g hf hg =>
    obtain ⟨Cf, hCf_eq, hCf_diag⟩ := hf
    obtain ⟨Cg, hCg_eq, hCg_diag⟩ := hg
    refine ⟨Cf + Cg, ?_, fun j => ?_⟩
    · simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hCf_eq, ← hCg_eq]
      ring
    · simp [map_add, hCf_diag j, hCg_diag j]
  | mul_X f k hf =>
    obtain ⟨Cf, hCf_eq, hCf_diag⟩ := hf
    refine ⟨fun j => Cf j * MvPolynomial.X (Sum.inr k) + if j = k then inlPoly f else 0, ?_, fun j => ?_⟩
    · simp only [add_mul, Finset.sum_add_distrib]
      have h1 : ∑ j : Fin n, Cf j * MvPolynomial.X (Sum.inr k) *
          (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) =
          (inrPoly f - inlPoly f) * MvPolynomial.X (Sum.inr k) := by
        rw [hCf_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ j : Fin n, (if j = k then inlPoly f else 0) *
          (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) =
          inlPoly f * (MvPolynomial.X (Sum.inr k) - MvPolynomial.X (Sum.inl k)) := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, h2, map_mul, map_mul]
      simp only [inlPoly, inrPoly, MvPolynomial.rename_X]
      ring
    · rw [map_add, map_mul, hCf_diag j]
      have hX : diagPoly (MvPolynomial.X (Sum.inr k) : MvPolynomial (Fin n ⊕ Fin n) R) = MvPolynomial.X k := by
        simp [diagPoly]
      rw [hX, Derivation.leibniz]
      by_cases hjk : j = k
      · subst hjk
        simp [diagPoly_inl, smul_eq_mul, add_comm, mul_comm]
      · simp [hjk, MvPolynomial.pderiv_X_of_ne (Ne.symm hjk), smul_eq_mul, mul_comm]

/-- Canonical difference-quotient matrix `C_ij(x, y)` for a tuple `f : Fin n → R[x]`,
satisfying `f_i(y) - f_i(x) = ∑_j C_ij(x, y) (y_j - x_j)` and `C_ij(x, x) = ∂_j f_i(x)`. -/
def diffQuotMat {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → MvPolynomial (Fin n) R) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) R) :=
  fun i j => Classical.choose (exists_mvDiffQuot (f i)) j

lemma diffQuotMat_spec {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R) (i : Fin n) :
    inrPoly (f i) - inlPoly (f i) =
      ∑ j : Fin n, diffQuotMat f i j * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) :=
  (Classical.choose_spec (exists_mvDiffQuot (f i))).1

lemma diffQuotMat_diag {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R) (i j : Fin n) :
    diagPoly (diffQuotMat f i j) = MvPolynomial.pderiv j (f i) :=
  (Classical.choose_spec (exists_mvDiffQuot (f i))).2 j

/-- The `n`-variable Bezoutian `Δ_B(f) = det(diffQuotMat f) ∈ R[x, y]`. -/
def mvBezoutian {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n ⊕ Fin n) R :=
  (diffQuotMat f).det

lemma diagPoly_mvBezoutian {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R) :
    diagPoly (mvBezoutian f) = (Matrix.of fun i j => MvPolynomial.pderiv j (f i)).det := by
  unfold mvBezoutian
  rw [← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  exact diffQuotMat_diag f i j

/-- Explicit univariate difference quotient in `R[x, y]` for coordinate `i`:
`Δ_i(x_i, y_i) = (p_i(y_i) - p_i(x_i)) / (y_i - x_i)`. -/
def coordBezout {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (p : Polynomial R) :
    MvPolynomial (Fin n ⊕ Fin n) R :=
  ∑ k ∈ Finset.range (p.natDegree + 1),
    MvPolynomial.C (p.coeff k) *
      ∑ j ∈ Finset.range k,
        MvPolynomial.X (Sum.inl i) ^ j * MvPolynomial.X (Sum.inr i) ^ (k - 1 - j)

lemma coordBezout_mul_sub {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (p : Polynomial R) :
    (MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl i)) * coordBezout i p =
      inrPoly (Polynomial.aeval (MvPolynomial.X i) p) - inlPoly (Polynomial.aeval (MvPolynomial.X i) p) := by
  let ψ : Polynomial R ⊗[R] Polynomial R →ₐ[R] MvPolynomial (Fin n ⊕ Fin n) R :=
    Algebra.TensorProduct.lift
      (Polynomial.aeval (MvPolynomial.X (Sum.inl i)))
      (Polynomial.aeval (MvPolynomial.X (Sum.inr i)))
      (fun _ _ => Commute.all _ _)
  have h1 : ψ ((1 : Polynomial R) ⊗ₜ[R] Polynomial.X - Polynomial.X ⊗ₜ[R] (1 : Polynomial R)) =
      MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl i) := by
    simp [ψ]
  have h2 : ψ (uniBezout p) = coordBezout i p := by
    unfold uniBezout coordBezout
    simp only [map_sum, map_smul, MvPolynomial.smul_eq_C_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ψ]
  have h3 : ψ ((1 : Polynomial R) ⊗ₜ[R] p - p ⊗ₜ[R] (1 : Polynomial R)) =
      inrPoly (Polynomial.aeval (MvPolynomial.X i) p) -
        inlPoly (Polynomial.aeval (MvPolynomial.X i) p) := by
    have hinl : Polynomial.aeval (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) R) p =
        inlPoly (Polynomial.aeval (MvPolynomial.X i) p) := by
      rw [← Polynomial.aeval_algHom_apply]; simp [inlPoly]
    have hinr : Polynomial.aeval (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) R) p =
        inrPoly (Polynomial.aeval (MvPolynomial.X i) p) := by
      rw [← Polynomial.aeval_algHom_apply]; simp [inrPoly]
    simp [ψ, hinl, hinr]
  have h := congrArg ψ (uniBezout_mul_sub p)
  rwa [map_mul, h1, h2, h3] at h

/-- **Master `n`-Variable Scheja–Storch Bezoutian Congruence (for any difference-quotient matrix `C`):**
Over ANY integral domain `F`, if `p_i(X_i) = ∑_j U_{ij}(X) f_j(X)` and `C *ᵥ (y - x) = f(y) - f(x)`,
then `det(U(x)) · det C - ∏_i Δ_i(x_i, y_i) ∈ (p_0(x_0), …, p_{n-1}(x_{n-1}), f_0(y), …, f_{n-1}(y))`. -/
theorem schejaStorch_bezoutian_congr_gen {F : Type*} [CommRing F] [IsDomain F] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) F)
    (C : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) F))
    (hC : ∀ i : Fin n, ∑ j : Fin n, C i j * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) =
      inrPoly (f i) - inlPoly (f i))
    (p : Fin n → Polynomial F)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j) :
    inlPoly U.det * C.det - ∏ i : Fin n, coordBezout i (p i) ∈
      Ideal.span (Set.range (fun i : Fin n => inlPoly (Polynomial.aeval (MvPolynomial.X i) (p i))) ∪
        Set.range (fun i : Fin n => inrPoly (f i))) := by
  classical
  let Pxy := MvPolynomial (Fin n ⊕ Fin n) F
  let Ixy : Ideal Pxy :=
    Ideal.span (Set.range (fun i : Fin n => inlPoly (Polynomial.aeval (MvPolynomial.X i) (p i))) ∪
      Set.range (fun i : Fin n => inrPoly (f i)))
  let M : Matrix (Fin n) (Fin n) Pxy := (inlPoly.toRingHom.mapMatrix U) * C
  let D : Fin n → Pxy := fun i => coordBezout i (p i)
  -- Express `U(y) - U(x)` via `diffQuotMat` to build error matrix `K` with entries in `(f(y))`:
  let K : Matrix (Fin n) (Fin n) Pxy := fun i j =>
    ∑ k : Fin n, diffQuotMat (fun r => U i r) k j * inrPoly (f k)
  have hK_mem : ∀ i j : Fin n, K i j ∈ Ixy := fun i j =>
    Ixy.sum_mem fun k _ => Ixy.mul_mem_left _ (Ideal.subset_span (Or.inr ⟨k, rfl⟩))
  have hEe : ∀ i : Fin n, ∑ j : Fin n, (M + K - Matrix.diagonal D) i j *
      (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) = 0 := by
    intro i
    have hM_i : ∑ j : Fin n, M i j * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) =
        (∑ k : Fin n, inlPoly (U i k) * inrPoly (f k)) -
          inlPoly (Polynomial.aeval (MvPolynomial.X i) (p i)) := by
      have h1 : ∑ j : Fin n, M i j * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) =
          ∑ k : Fin n, inlPoly (U i k) *
            ∑ j : Fin n, C k j * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) := by
        change ∑ j : Fin n, (∑ k : Fin n, inlPoly (U i k) * C k j) * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) = _
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [h1]
      simp_rw [hC, mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [hU i, map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_mul]
    have hK_i : ∑ j : Fin n, K i j * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) =
        ∑ k : Fin n, (inrPoly (U i k) - inlPoly (U i k)) * inrPoly (f k) := by
      have h1 : ∑ j : Fin n, K i j * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) =
          ∑ k : Fin n, (∑ j : Fin n, diffQuotMat (fun r => U i r) k j *
            (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j))) * inrPoly (f k) := by
        change ∑ j : Fin n, (∑ k : Fin n, diffQuotMat (fun r => U i r) k j * inrPoly (f k)) * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) = _
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      refine Finset.sum_congr rfl fun k _ => by rw [← diffQuotMat_spec (fun r => U i r) k]
    have hD_i : ∑ j : Fin n, Matrix.diagonal D i j *
          (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) =
        (∑ k : Fin n, inrPoly (U i k) * inrPoly (f k)) -
          inlPoly (Polynomial.aeval (MvPolynomial.X i) (p i)) := by
      rw [Finset.sum_eq_single i]
      · rw [Matrix.diagonal_apply_eq, mul_comm, coordBezout_mul_sub]
        congr 1
        rw [hU i, map_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [map_mul]
      · intro j _ hji; rw [Matrix.diagonal_apply_ne D (Ne.symm hji), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [Matrix.sub_apply, Matrix.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, hM_i, hK_i, hD_i]
    have hcomb : (∑ k : Fin n, inlPoly (U i k) * inrPoly (f k)) +
        (∑ k : Fin n, (inrPoly (U i k) - inlPoly (U i k)) * inrPoly (f k)) =
        ∑ k : Fin n, inrPoly (U i k) * inrPoly (f k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [← hcomb]
    ring
  -- Transport along the ring isomorphism `F[x, y] ≃ (F[x])[e]` sending `y_i ↦ x_i + e_i`:
  let Rx := MvPolynomial (Fin n) F
  let toXe : Pxy →+* MvPolynomial (Fin n) Rx :=
    (MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.C (MvPolynomial.X i))
      (fun i => MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i))).toRingHom
  let fromXe : MvPolynomial (Fin n) Rx →+* Pxy :=
    MvPolynomial.eval₂Hom inlPoly.toRingHom
      (fun i => MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl i))
  have hfrom_to : ∀ q : Pxy, fromXe (toXe q) = q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r =>
      have hto : toXe (MvPolynomial.C r) = MvPolynomial.C (MvPolynomial.C r) := by
        change MvPolynomial.aeval _ (MvPolynomial.C r) = _; rw [MvPolynomial.aeval_C]; rfl
      rw [hto]
      change MvPolynomial.eval₂Hom inlPoly.toRingHom _ (MvPolynomial.C (MvPolynomial.C r)) = MvPolynomial.C r
      rw [MvPolynomial.eval₂Hom_C]
      exact MvPolynomial.rename_C Sum.inl r
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mul_X a s ha =>
      rw [map_mul, map_mul, ha]
      congr 1
      cases s with
      | inl i =>
        have hto : toXe (MvPolynomial.X (Sum.inl i)) = MvPolynomial.C (MvPolynomial.X i) := by
          change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inl i)) = _; rw [MvPolynomial.aeval_X]; rfl
        rw [hto]
        change MvPolynomial.eval₂Hom inlPoly.toRingHom _ (MvPolynomial.C (MvPolynomial.X i)) = _
        rw [MvPolynomial.eval₂Hom_C]
        exact MvPolynomial.rename_X Sum.inl i
      | inr i =>
        have hto : toXe (MvPolynomial.X (Sum.inr i)) = MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i := by
          change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inr i)) = _; rw [MvPolynomial.aeval_X]; rfl
        rw [hto, map_add]
        change MvPolynomial.eval₂Hom inlPoly.toRingHom _ (MvPolynomial.C (MvPolynomial.X i)) +
          MvPolynomial.eval₂Hom inlPoly.toRingHom _ (MvPolynomial.X i) = _
        rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
        have hren : inlPoly.toRingHom (MvPolynomial.X i : Rx) = MvPolynomial.X (Sum.inl i) :=
          MvPolynomial.rename_X Sum.inl i
        rw [hren]
        abel
  -- Apply `det_diag_add_sub_prod_mem` over the domain `Rx`!
  let E_xe := toXe.mapMatrix (M + K - Matrix.diagonal D)
  let D_xe : Fin n → MvPolynomial (Fin n) Rx := fun i => toXe (D i)
  have hE_xe : ∀ r : Fin n, ∑ j : Fin n, E_xe r j * MvPolynomial.X j = 0 := by
    intro r
    have h0 := congrArg toXe (hEe r)
    rw [map_sum, map_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    congr 1
    rw [map_sub]
    have hl : toXe (MvPolynomial.X (Sum.inl j)) = MvPolynomial.C (MvPolynomial.X j) := by
      change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inl j)) = _; rw [MvPolynomial.aeval_X]; rfl
    have hr : toXe (MvPolynomial.X (Sum.inr j)) = MvPolynomial.C (MvPolynomial.X j) + MvPolynomial.X j := by
      change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inr j)) = _; rw [MvPolynomial.aeval_X]; rfl
    rw [hl, hr, add_sub_cancel_left]
  have hmem_xe := det_diag_add_sub_prod_mem D_xe E_xe hE_xe
  -- Apply `fromXe` to `hmem_xe`:
  have hdet_eq : fromXe ((Matrix.diagonal D_xe + E_xe).det - ∏ i : Fin n, D_xe i) =
      (M + K).det - ∏ i : Fin n, D i := by
    rw [map_sub, RingHom.map_det, map_prod]
    congr 1
    · congr 1; apply Matrix.ext; intro i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, E_xe, D_xe]
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal_apply_eq, map_add, map_sub, hfrom_to]
      · simp [Matrix.diagonal_apply_ne _ hij, map_add, hfrom_to]
    · refine Finset.prod_congr rfl fun i _ => hfrom_to (D i)
  have hgen_mem : ∀ i : Fin n, fromXe (MvPolynomial.X i * D_xe i) ∈ Ixy := by
    intro i
    rw [map_mul, hfrom_to]
    have hX : fromXe (MvPolynomial.X i) = MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl i) := by
      simp [fromXe]
    rw [hX]
    change (MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl i)) * coordBezout i (p i) ∈ Ixy
    rw [coordBezout_mul_sub]
    have hinr_p : inrPoly (Polynomial.aeval (MvPolynomial.X i) (p i)) ∈ Ixy := by
      rw [hU i, map_sum]
      exact Ixy.sum_mem fun k _ => by
        rw [map_mul]; exact Ixy.mul_mem_left _ (Ideal.subset_span (Or.inr ⟨k, rfl⟩))
    have hinl_p : inlPoly (Polynomial.aeval (MvPolynomial.X i) (p i)) ∈ Ixy :=
      Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    exact Ixy.sub_mem hinr_p hinl_p
  have hMK_mem : (M + K).det - ∏ i : Fin n, D i ∈ Ixy := by
    rw [← hdet_eq]
    refine Submodule.span_induction (p := fun z _ => fromXe z ∈ Ixy) ?_ ?_ ?_ ?_ hmem_xe
    · rintro _ ⟨i, rfl⟩; exact hgen_mem i
    · rw [map_zero]; exact Ixy.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact Ixy.add_mem hx hy
    · intro a x _ hx; rw [smul_eq_mul, map_mul]; exact Ixy.mul_mem_left _ hx
  -- Finally `(M + K).det - M.det ∈ Ixy` since every entry of `K` lies in `Ixy`!
  have hMK_sub_M : (M + K).det - M.det ∈ Ixy := by
    have hq : Ideal.Quotient.mk Ixy ((M + K).det - M.det) = 0 := by
      rw [map_sub, RingHom.map_det, RingHom.map_det]
      have hmat : (Ideal.Quotient.mk Ixy).mapMatrix (M + K) = (Ideal.Quotient.mk Ixy).mapMatrix M := by
        apply Matrix.ext; intro i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, map_add,
          Ideal.Quotient.eq_zero_iff_mem.mpr (hK_mem i j), add_zero]
      rw [hmat, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq
  have hMdet : M.det = inlPoly U.det * C.det := by
    simp only [M, Matrix.det_mul, ← RingHom.map_det]
    rfl
  rw [← hMdet]
  have hsum : M.det - ∏ i : Fin n, D i = ((M + K).det - ∏ i : Fin n, D i) - ((M + K).det - M.det) := by
    ring
  rw [hsum]
  exact Ixy.sub_mem hMK_mem hMK_sub_M

/-- Specialization of `schejaStorch_bezoutian_congr_gen` to `C = diffQuotMat f`. -/
theorem schejaStorch_bezoutian_congr {F : Type*} [CommRing F] [IsDomain F] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) F)
    (p : Fin n → Polynomial F)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j) :
    inlPoly U.det * mvBezoutian f - ∏ i : Fin n, coordBezout i (p i) ∈
      Ideal.span (Set.range (fun i : Fin n => inlPoly (Polynomial.aeval (MvPolynomial.X i) (p i))) ∪
        Set.range (fun i : Fin n => inrPoly (f i))) :=
  schejaStorch_bezoutian_congr_gen f (diffQuotMat f) (fun i => (diffQuotMat_spec f i).symm) p U hU

end MvDiffQuot

/-! ### 1.4 `n`-Variable Scheja–Storch Reproducing Formula, Frobenius Trace & Nondegeneracy -/

section SchejaStorchMain

private lemma finset_prod_smul_eq {ι F A : Type*} [CommRing F] [CommRing A] [Algebra F A]
    (s : Finset ι) (c : ι → F) (x : ι → A) :
    (∏ i ∈ s, c i • x i) = (∏ i ∈ s, c i) • (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih, smul_mul_smul_comm]

/-- Left and right exponent projections for a monomial in `F[x₀..xₙ₋₁, y₀..yₙ₋₁]`. -/
def expLeft {n : ℕ} (m : Fin n ⊕ Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  m.comapDomain Sum.inl Sum.inl_injective.injOn

def expRight {n : ℕ} (m : Fin n ⊕ Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  m.comapDomain Sum.inr Sum.inr_injective.injOn

lemma expLeft_apply {n : ℕ} (m : Fin n ⊕ Fin n →₀ ℕ) (i : Fin n) :
    expLeft m i = m (Sum.inl i) := rfl

lemma expRight_apply {n : ℕ} (m : Fin n ⊕ Fin n →₀ ℕ) (i : Fin n) :
    expRight m i = m (Sum.inr i) := rfl

lemma monomial_eq_inl_mul_inr {R : Type*} [CommRing R] {n : ℕ}
    (m : Fin n ⊕ Fin n →₀ ℕ) (c : R) :
    MvPolynomial.monomial m c =
      inlPoly (MvPolynomial.monomial (expLeft m) c) *
      inrPoly (MvPolynomial.monomial (expRight m) 1) := by
  simp only [inlPoly, inrPoly, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul, mul_one]
  congr 2
  apply Finsupp.ext
  intro s
  cases s with
  | inl i =>
    simp [Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective (expLeft m) i,
      Finsupp.mapDomain_of_notMem_range, expLeft_apply]
  | inr i =>
    simp [Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inr_injective (expRight m) i,
      Finsupp.mapDomain_of_notMem_range, expRight_apply]

/-- Bilinear evaluation `(μ ⊗ q) : F[x, y] →ₗ[F] A` sending `a(x) · b(y) ↦ μ(a) • q(b)`. -/
def evalLeft {F : Type*} [Field F] {n : ℕ} {A : Type*} [CommRing A] [Algebra F A]
    (μ : MvPolynomial (Fin n) F →ₗ[F] F) (q : MvPolynomial (Fin n) F →ₐ[F] A) :
    MvPolynomial (Fin n ⊕ Fin n) F →ₗ[F] A where
  toFun z := ∑ m ∈ z.support, z.coeff m • (μ (MvPolynomial.monomial (expLeft m) 1) • q (MvPolynomial.monomial (expRight m) 1))
  map_add' z₁ z₂ := by
    classical
    let S := z₁.support ∪ z₂.support
    have h12 : (z₁ + z₂).support ⊆ S := MvPolynomial.support_add
    have h1 : z₁.support ⊆ S := Finset.subset_union_left
    have h2 : z₂.support ⊆ S := Finset.subset_union_right
    rw [Finset.sum_subset h12 (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]),
      Finset.sum_subset h1 (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]),
      Finset.sum_subset h2 (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_add, add_smul]
  map_smul' r z := by
    classical
    simp only [RingHom.id_apply]
    have hsub : (r • z).support ⊆ z.support := by
      intro m hm
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [MvPolynomial.coeff_smul, smul_eq_mul] at hm
      exact right_ne_zero_of_mul hm
    rw [Finset.sum_subset hsub (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

lemma evalLeft_monomial {F : Type*} [Field F] {n : ℕ} {A : Type*} [CommRing A] [Algebra F A]
    (μ : MvPolynomial (Fin n) F →ₗ[F] F) (q : MvPolynomial (Fin n) F →ₐ[F] A)
    (m : Fin n ⊕ Fin n →₀ ℕ) (c : F) :
    evalLeft μ q (MvPolynomial.monomial m c) =
      c • (μ (MvPolynomial.monomial (expLeft m) 1) • q (MvPolynomial.monomial (expRight m) 1)) := by
  classical
  change ∑ e ∈ (MvPolynomial.monomial m c).support, _ = _
  rw [Finset.sum_subset MvPolynomial.support_monomial_subset
    (fun e _ he => by rw [MvPolynomial.notMem_support_iff.mp he, zero_smul]),
    Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]

lemma evalLeft_inl_mul_inr {F : Type*} [Field F] {n : ℕ} {A : Type*} [CommRing A] [Algebra F A]
    (μ : MvPolynomial (Fin n) F →ₗ[F] F) (q : MvPolynomial (Fin n) F →ₐ[F] A)
    (a b : MvPolynomial (Fin n) F) :
    evalLeft μ q (inlPoly a * inrPoly b) = μ a • q b := by
  induction a using MvPolynomial.induction_on' with
  | add a₁ a₂ h₁ h₂ => rw [map_add, add_mul, map_add, map_add, add_smul, h₁, h₂]
  | monomial m₁ c₁ =>
    induction b using MvPolynomial.induction_on' with
    | add b₁ b₂ h₁ h₂ => rw [map_add, mul_add, map_add, map_add, smul_add, h₁, h₂]
    | monomial m₂ c₂ =>
      simp only [inlPoly, inrPoly, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul]
      rw [evalLeft_monomial]
      have hL : expLeft (Finsupp.mapDomain Sum.inl m₁ + Finsupp.mapDomain Sum.inr m₂) = m₁ := by
        apply Finsupp.ext; intro i
        simp [expLeft_apply, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective m₁ i,
          Finsupp.mapDomain_of_notMem_range]
      have hR : expRight (Finsupp.mapDomain Sum.inl m₁ + Finsupp.mapDomain Sum.inr m₂) = m₂ := by
        apply Finsupp.ext; intro i
        simp [expRight_apply, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inr_injective m₂ i,
          Finsupp.mapDomain_of_notMem_range]
      rw [hL, hR]
      have h1 : MvPolynomial.monomial m₁ c₁ = c₁ • MvPolynomial.monomial m₁ 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have h2 : MvPolynomial.monomial m₂ c₂ = c₂ • MvPolynomial.monomial m₂ 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [h1, h2, map_smul, map_smul, smul_eq_mul, smul_smul, smul_smul]
      congr 1; ring

lemma evalLeft_mul_inl_eq_zero {F : Type*} [Field F] {n : ℕ} {A : Type*} [CommRing A] [Algebra F A]
    (μ : MvPolynomial (Fin n) F →ₗ[F] F) (q : MvPolynomial (Fin n) F →ₐ[F] A)
    {g : MvPolynomial (Fin n) F} (hg : ∀ a, μ (a * g) = 0)
    (z : MvPolynomial (Fin n ⊕ Fin n) F) :
    evalLeft μ q (z * inlPoly g) = 0 := by
  induction z using MvPolynomial.induction_on' with
  | add z₁ z₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, add_zero]
  | monomial m c =>
    rw [monomial_eq_inl_mul_inr m c]
    have hcomm : inlPoly (MvPolynomial.monomial (expLeft m) c) *
        inrPoly (MvPolynomial.monomial (expRight m) 1) * inlPoly g =
        inlPoly (MvPolynomial.monomial (expLeft m) c * g) *
        inrPoly (MvPolynomial.monomial (expRight m) 1) := by
      rw [map_mul]; ring
    rw [hcomm, evalLeft_inl_mul_inr, hg, zero_smul]

lemma evalLeft_mul_inr_eq_zero {F : Type*} [Field F] {n : ℕ} {A : Type*} [CommRing A] [Algebra F A]
    (μ : MvPolynomial (Fin n) F →ₗ[F] F) (q : MvPolynomial (Fin n) F →ₐ[F] A)
    {h : MvPolynomial (Fin n) F} (hh : q h = 0)
    (z : MvPolynomial (Fin n ⊕ Fin n) F) :
    evalLeft μ q (z * inrPoly h) = 0 := by
  induction z using MvPolynomial.induction_on' with
  | add z₁ z₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, add_zero]
  | monomial m c =>
    rw [monomial_eq_inl_mul_inr m c]
    have hcomm : inlPoly (MvPolynomial.monomial (expLeft m) c) *
        inrPoly (MvPolynomial.monomial (expRight m) 1) * inrPoly h =
        inlPoly (MvPolynomial.monomial (expLeft m) c) *
        inrPoly (MvPolynomial.monomial (expRight m) 1 * h) := by
      rw [map_mul]; ring
    rw [hcomm, evalLeft_inl_mul_inr, map_mul, hh, mul_zero, smul_zero]

/-- Product-of-univariates reproducing formula:
`evalLeft (mvMu p) q (inlPoly g * ∏ i, coordBezout i (p i)) = q g` whenever `q (p_i(X_i)) = 0`! -/
lemma evalLeft_coordBezout_prod {F : Type*} [Field F] {n : ℕ} {A : Type*} [CommRing A] [Algebra F A]
    {p : Fin n → Polynomial F} (hp : ∀ i, (p i).Monic) (hpos : ∀ i, 0 < (p i).natDegree)
    (q : MvPolynomial (Fin n) F →ₐ[F] A)
    (hq_p : ∀ i : Fin n, q (Polynomial.aeval (MvPolynomial.X i) (p i)) = 0)
    (g : MvPolynomial (Fin n) F) :
    evalLeft (mvMu p) q (inlPoly g * ∏ i : Fin n, coordBezout i (p i)) = q g := by
  classical
  -- First prove multiplicativity of `evalLeft (mvMu p) q` on `∏ i, ψ_i (u_i)` for `u_i : F[t] ⊗ F[w]`:
  let ψ : ∀ i : Fin n, Polynomial F ⊗[F] Polynomial F →ₐ[F] MvPolynomial (Fin n ⊕ Fin n) F := fun i =>
    Algebra.TensorProduct.lift
      (Polynomial.aeval (MvPolynomial.X (Sum.inl i)))
      (Polynomial.aeval (MvPolynomial.X (Sum.inr i)))
      (fun _ _ => Commute.all _ _)
  let ev1 : ∀ i : Fin n, Polynomial F ⊗[F] Polynomial F →ₗ[F] A := fun i =>
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b => uniMu (p i) a • q (Polynomial.aeval (MvPolynomial.X i) b)
            map_add' := fun b₁ b₂ => by rw [map_add, map_add, smul_add]
            map_smul' := fun c b => by rw [map_smul, map_smul, smul_comm]; rfl }
        map_add' := fun a₁ a₂ => by ext b; simp [map_add, add_smul]
        map_smul' := fun c a => by ext b; simp [map_smul, smul_eq_mul, mul_smul] }
  have hev_prod : ∀ u : Fin n → Polynomial F ⊗[F] Polynomial F,
      evalLeft (mvMu p) q (∏ i : Fin n, ψ i (u i)) = ∏ i : Fin n, ev1 i (u i) := by
    intro u
    -- Induct on each coordinate `i : Fin n` via a general statement over `S : Finset (Fin n)`:
    suffices hS : ∀ (S : Finset (Fin n)) (u : Fin n → Polynomial F ⊗[F] Polynomial F),
        (∀ i ∉ S, ∃ a b : Polynomial F, u i = a ⊗ₜ[F] b) →
        evalLeft (mvMu p) q (∏ i : Fin n, ψ i (u i)) = ∏ i : Fin n, ev1 i (u i) by
      exact hS Finset.univ u (fun _ h => (h (Finset.mem_univ _)).elim)
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro u hu
      choose a b hab using fun i : Fin n => hu i (Finset.notMem_empty i)
      have hψ_eq : ∏ i : Fin n, ψ i (u i) =
          inlPoly (∏ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (a i)) *
          inrPoly (∏ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (b i)) := by
        rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hab i]
        have ha : Polynomial.aeval (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) F) (a i) =
            inlPoly (Polynomial.aeval (MvPolynomial.X i) (a i)) := by
          rw [← Polynomial.aeval_algHom_apply]; simp [inlPoly]
        have hb : Polynomial.aeval (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) F) (b i) =
            inrPoly (Polynomial.aeval (MvPolynomial.X i) (b i)) := by
          rw [← Polynomial.aeval_algHom_apply]; simp [inrPoly]
        simp [ψ, ha, hb]
      rw [hψ_eq, evalLeft_inl_mul_inr, mvMu_prod_univar, map_prod, ← finset_prod_smul_eq]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hab i]; rfl
    | insert i₀ S hi₀ ih =>
      intro u hu
      have hsub : ∀ v : Polynomial F ⊗[F] Polynomial F,
          evalLeft (mvMu p) q (∏ i : Fin n, ψ i (Function.update u i₀ v i)) =
          ∏ i : Fin n, ev1 i (Function.update u i₀ v i) := by
        intro v
        induction v using TensorProduct.inductionOn with
        | tmul a b =>
          refine ih (Function.update u i₀ (a ⊗ₜ[F] b)) fun i hi => ?_
          by_cases h : i = i₀
          · subst h; exact ⟨a, b, by simp⟩
          · rw [Function.update_of_ne h]
            exact hu i (fun hmem => hi (Finset.mem_of_mem_insert_of_ne hmem h))
        | add v₁ v₂ h₁ h₂ =>
          have hL : (∏ i : Fin n, ψ i (Function.update u i₀ (v₁ + v₂) i)) =
              (∏ i : Fin n, ψ i (Function.update u i₀ v₁ i)) +
              (∏ i : Fin n, ψ i (Function.update u i₀ v₂ i)) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
            have hrest : ∀ v : Polynomial F ⊗[F] Polynomial F,
                ∏ i ∈ Finset.univ.erase i₀, ψ i (Function.update u i₀ v i) =
                ∏ i ∈ Finset.univ.erase i₀, ψ i (u i) := fun v =>
              Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            rw [hrest, hrest, hrest, Function.update_self, Function.update_self, Function.update_self,
              map_add, add_mul]
          have hR : (∏ i : Fin n, ev1 i (Function.update u i₀ (v₁ + v₂) i)) =
              (∏ i : Fin n, ev1 i (Function.update u i₀ v₁ i)) +
              (∏ i : Fin n, ev1 i (Function.update u i₀ v₂ i)) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
            have hrest : ∀ v : Polynomial F ⊗[F] Polynomial F,
                ∏ i ∈ Finset.univ.erase i₀, ev1 i (Function.update u i₀ v i) =
                ∏ i ∈ Finset.univ.erase i₀, ev1 i (u i) := fun v =>
              Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            rw [hrest, hrest, hrest, Function.update_self, Function.update_self, Function.update_self,
              map_add, add_mul]
          rw [hL, map_add, h₁, h₂, hR]
      simpa [Function.update_eq_self] using hsub (u i₀)
  -- For each coordinate `i`, `ev1 i ((X^k ⊗ 1) * uniBezout (p i)) = q (X i)^k` by `uniBezout_reproducing`:
  have hev1_repro : ∀ (i : Fin n) (k : ℕ),
      ev1 i (((Polynomial.X ^ k : Polynomial F) ⊗ₜ[F] (1 : Polynomial F)) * uniBezout (p i)) =
      q (MvPolynomial.X i) ^ k := by
    intro i k
    let qi : Polynomial F →ₐ[F] Polynomial F ⧸ Ideal.span ({p i} : Set (Polynomial F)) :=
      Ideal.Quotient.mkₐ F _
    let φi : Polynomial F ⧸ Ideal.span ({p i} : Set (Polynomial F)) →ₐ[F] A :=
      Ideal.Quotient.liftₐ (Ideal.span ({p i} : Set (Polynomial F)))
        (q.comp (Polynomial.aeval (MvPolynomial.X i))) fun r hr => by
          rw [Ideal.mem_span_singleton] at hr
          obtain ⟨a, rfl⟩ := hr
          simp [hq_p i]
    let evQ : Polynomial F ⊗[F] Polynomial F →ₗ[F]
        Polynomial F ⧸ Ideal.span ({p i} : Set (Polynomial F)) :=
      TensorProduct.lift
        { toFun := fun a =>
            { toFun := fun b => uniMu (p i) a • qi b
              map_add' := fun b₁ b₂ => by rw [map_add, smul_add]
              map_smul' := fun c b => by rw [map_smul, smul_comm]; rfl }
          map_add' := fun a₁ a₂ => by ext b; simp [map_add, add_smul]
          map_smul' := fun c a => by ext b; simp [map_smul, smul_eq_mul, mul_smul] }
    have hcomp : ∀ z : Polynomial F ⊗[F] Polynomial F, ev1 i z = φi (evQ z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        change uniMu (p i) a • q (Polynomial.aeval (MvPolynomial.X i) b) =
          φi (uniMu (p i) a • qi b)
        rw [map_smul]
        rfl
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    rw [hcomp, show evQ (((Polynomial.X ^ k : Polynomial F) ⊗ₜ[F] (1 : Polynomial F)) * uniBezout (p i)) =
        qi (Polynomial.X ^ k) from uniBezout_reproducing (hp i) (hpos i) (Polynomial.X ^ k)]
    change q (Polynomial.aeval (MvPolynomial.X i) (Polynomial.X ^ k)) = _
    rw [map_pow, Polynomial.aeval_X, map_pow]
  -- Now induct on `g : MvPolynomial (Fin n) F`!
  induction g using MvPolynomial.induction_on' with
  | add g₁ g₂ h₁ h₂ => rw [map_add, add_mul, map_add, map_add, h₁, h₂]
  | monomial m c =>
    have hsmul : MvPolynomial.monomial m c = c • MvPolynomial.monomial m 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, Algebra.smul_mul_assoc, map_smul, map_smul]
    congr 1
    have hmon_prod : MvPolynomial.monomial m (1 : F) = ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ m i := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    have hψ_bez : ∀ i : Fin n, ψ i (uniBezout (p i)) = coordBezout i (p i) := by
      intro i
      unfold uniBezout coordBezout
      simp only [map_sum, map_smul, MvPolynomial.smul_eq_C_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [ψ]
    have hLHS : inlPoly (MvPolynomial.monomial m (1 : F)) * ∏ i : Fin n, coordBezout i (p i) =
        ∏ i : Fin n, ψ i (((Polynomial.X ^ m i : Polynomial F) ⊗ₜ[F] (1 : Polynomial F)) * uniBezout (p i)) := by
      rw [hmon_prod, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_mul, hψ_bez i]
      congr 1
      simp [ψ, inlPoly]
    rw [hLHS, hev_prod, hmon_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hev1_repro i (m i), map_pow]

/-- Any quotient `F[x₀..xₙ₋₁] / I` containing monic univariate polynomials `p_i(X_i)` is
finite-dimensional over `F`! -/
theorem finiteDimensional_quot_of_monic_univar {F : Type*} [Field F] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) F)}
    {p : Fin n → Polynomial F} (hp : ∀ i, (p i).Monic)
    (hmem : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) ∈ I) :
    FiniteDimensional F (MvPolynomial (Fin n) F ⧸ I) := by
  classical
  let q : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F ⧸ I := Ideal.Quotient.mkₐ F I
  -- Finite spanning set of bounded-degree monomials `∏_i X_i^{e_i}` with `e_i < deg(p_i)`:
  let B : Finset (Fin n → ℕ) := Fintype.piFinset fun i => Finset.range (p i).natDegree
  let S : Submodule F (MvPolynomial (Fin n) F ⧸ I) :=
    Submodule.span F (Set.image (fun e : Fin n → ℕ => q (∏ i : Fin n, MvPolynomial.X i ^ e i)) B)
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    change q g ∈ S
    clear ‹_›
    induction g using MvPolynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ => rw [map_add]; exact S.add_mem h₁ h₂
    | monomial m c =>
      have hsmul : MvPolynomial.monomial m c = c • ∏ i : Fin n, MvPolynomial.X i ^ m i := by
        rw [MvPolynomial.monomial_eq, ← MvPolynomial.smul_eq_C_mul,
          Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      rw [hsmul, map_smul]
      refine S.smul_mem c ?_
      -- Reduce each factor `X_i^{m i}` modulo `p_i(X_i)` via `Polynomial.modByMonic`:
      have hred : ∀ i : Fin n,
          q (MvPolynomial.X i ^ m i) =
          q (Polynomial.aeval (MvPolynomial.X i) ((Polynomial.X ^ m i : Polynomial F) %ₘ p i)) := by
        intro i
        have hdiv := (Polynomial.modByMonic_add_div (Polynomial.X ^ m i : Polynomial F) (p i)).symm
        have h1 := congrArg (fun r => q (Polynomial.aeval (MvPolynomial.X i) r)) hdiv
        have hp0 : q (Polynomial.aeval (MvPolynomial.X i) (p i)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (hmem i)
        simpa [map_add, map_mul, map_pow, hp0] using h1
      rw [map_prod]
      simp_rw [hred]
      have hexp : ∀ i : Fin n,
          q (Polynomial.aeval (MvPolynomial.X i) ((Polynomial.X ^ m i : Polynomial F) %ₘ p i)) =
          ∑ k ∈ Finset.range (p i).natDegree,
            ((Polynomial.X ^ m i : Polynomial F) %ₘ p i).coeff k • q (MvPolynomial.X i ^ k) := by
        intro i
        let r := (Polynomial.X ^ m i : Polynomial F) %ₘ p i
        have hlt : r.degree < (p i).degree := Polynomial.degree_modByMonic_lt _ (hp i)
        have hsum : r = ∑ k ∈ Finset.range (p i).natDegree, r.coeff k • Polynomial.X ^ k := by
          have hsupp : r.support ⊆ Finset.range (p i).natDegree := by
            intro k hk
            rw [Finset.mem_range]
            have hle := Polynomial.le_degree_of_mem_supp k hk
            have hlt' : (k : WithBot ℕ) < ((p i).natDegree : WithBot ℕ) := by
              rw [← Polynomial.degree_eq_natDegree (hp i).ne_zero]
              exact lt_of_le_of_lt hle hlt
            exact_mod_cast hlt'
          conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow r]
          rw [Finset.sum_subset hsupp]
          · refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.smul_eq_C_mul]
          · intro k _ hk
            have hc0 : r.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
            simp [hc0]
        conv_lhs => rw [show (Polynomial.X ^ m i : Polynomial F) %ₘ p i = r from rfl, hsum]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, map_smul, map_pow, Polynomial.aeval_X]
      simp_rw [hexp]
      rw [Finset.prod_univ_sum]
      refine S.sum_mem fun e he => ?_
      rw [finset_prod_smul_eq (s := Finset.univ)
        (c := fun i => (Polynomial.X ^ m i %ₘ p i).coeff (e i))
        (x := fun i => q (MvPolynomial.X i ^ e i)), ← map_prod]
      exact S.smul_mem _ (Submodule.subset_span ⟨e, he, rfl⟩)
  have hfg : (⊤ : Submodule F (MvPolynomial (Fin n) F ⧸ I)).FG := by
    rw [← hS_top]
    exact ⟨B.image (fun e : Fin n → ℕ => q (∏ i : Fin n, MvPolynomial.X i ^ e i)), by simp [S]⟩
  exact Module.Finite.of_fg_top hfg

/-- **Scheja–Storch Reproducing Formula (`schejaStorch_reproducing`):**
For every `x ∈ A = F[x] / (f)`, expanding the Bezoutian `Δ_B(f) = ∑_m c_m x^{m_L} y^{m_R}` gives
`∑_m η(x · x^{m_L}) • (c_m • y^{m_R}) = x` in `A`! -/
theorem schejaStorch_reproducing {F : Type*} [Field F] {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) F}
    {p : Fin n → Polynomial F} (hp : ∀ i, (p i).Monic) (hpos : ∀ i, 0 < (p i).natDegree)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j)
    (x : MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)) :
    let q : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f) :=
      Ideal.Quotient.mkₐ F (Ideal.span (Set.range f))
    let ΔB := mvBezoutian f
    ∑ m ∈ ΔB.support,
      schejaStorchEta hp U hU (x * q (MvPolynomial.monomial (expLeft m) 1)) •
        (ΔB.coeff m • q (MvPolynomial.monomial (expRight m) 1)) = x := by
  intro q ΔB
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  change ∑ m ∈ ΔB.support,
      schejaStorchEta hp U hU (q g * q (MvPolynomial.monomial (expLeft m) 1)) •
        (ΔB.coeff m • q (MvPolynomial.monomial (expRight m) 1)) = q g
  have hq_f : ∀ i : Fin n, q (f i) = 0 := fun i =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  have hq_p : ∀ i : Fin n, q (Polynomial.aeval (MvPolynomial.X i) (p i)) = 0 := fun i => by
    rw [hU i, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_mul, hq_f j, mul_zero]
  -- Apply `evalLeft (mvMu p) q` to `inlPoly g * (inlPoly U.det * ΔB - ∏ coordBezout_i) ∈ Ixy`:
  have hcongr := schejaStorch_bezoutian_congr f p U hU
  have hvan : evalLeft (mvMu p) q
      (inlPoly g * (inlPoly U.det * ΔB - ∏ i : Fin n, coordBezout i (p i))) = 0 := by
    have hmem := Ideal.mul_mem_left _ (inlPoly g) hcongr
    rw [Ideal.span_union, Submodule.mem_sup] at hmem
    obtain ⟨u, hu, v, hv, huv⟩ := hmem
    rw [← huv, map_add]
    rw [Ideal.mem_span_range_iff_exists_fun] at hu hv
    obtain ⟨cu, rfl⟩ := hu
    obtain ⟨cv, rfl⟩ := hv
    rw [map_sum, map_sum]
    have h1 : ∑ i : Fin n, evalLeft (mvMu p) q (cu i * inlPoly (Polynomial.aeval (MvPolynomial.X i) (p i))) = 0 :=
      Finset.sum_eq_zero fun i _ => evalLeft_mul_inl_eq_zero (mvMu p) q
        (fun a => mvMu_mul_univar_eq_zero hp i a) (cu i)
    have h2 : ∑ i : Fin n, evalLeft (mvMu p) q (cv i * inrPoly (f i)) = 0 :=
      Finset.sum_eq_zero fun i _ => evalLeft_mul_inr_eq_zero (mvMu p) q (hq_f i) (cv i)
    rw [h1, h2, add_zero]
  rw [mul_sub, map_sub, evalLeft_coordBezout_prod hp hpos q hq_p g, sub_eq_zero] at hvan
  -- Expand `evalLeft (mvMu p) q (inlPoly g * (inlPoly U.det * ΔB))` over `ΔB.support`:
  have hexp : evalLeft (mvMu p) q (inlPoly g * (inlPoly U.det * ΔB)) =
      ∑ m ∈ ΔB.support,
        schejaStorchEta hp U hU (q g * q (MvPolynomial.monomial (expLeft m) 1)) •
          (ΔB.coeff m • q (MvPolynomial.monomial (expRight m) 1)) := by
    conv_lhs => rw [ΔB.as_sum, Finset.mul_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [monomial_eq_inl_mul_inr m (ΔB.coeff m)]
    have hmon_smul : MvPolynomial.monomial (expLeft m) (ΔB.coeff m) =
        ΔB.coeff m • MvPolynomial.monomial (expLeft m) 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon_smul, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
      map_smul, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, evalLeft_inl_mul_inr]
    change ΔB.coeff m • mvMu p (g * U.det * MvPolynomial.monomial (expLeft m) 1) •
        q (MvPolynomial.monomial (expRight m) 1) =
      schejaStorchEta hp U hU (q g * q (MvPolynomial.monomial (expLeft m) 1)) •
        (ΔB.coeff m • q (MvPolynomial.monomial (expRight m) 1))
    have heta : schejaStorchEta hp U hU (q g * q (MvPolynomial.monomial (expLeft m) 1)) =
        mvMu p (g * U.det * MvPolynomial.monomial (expLeft m) 1) := by
      rw [← map_mul]
      change mvMu p (g * MvPolynomial.monomial (expLeft m) 1 * U.det) = _
      congr 1; ring
    rw [heta, smul_comm]
  rw [← hexp]
  exact hvan

/-- **Scheja–Storch Frobenius Trace Formula (`schejaStorch_trace_eq`):**
Over ANY field `F`, for `A = F[x₀..xₙ₋₁] / (f₀, …, fₙ₋₁)` with monic univariate eliminants
`p_i(X_i) = ∑_j U_{ij} f_j` of positive degree, EVERY `x ∈ A` satisfies
`Algebra.trace F A x = η(x · det J_f)`, where `J_f = (∂_j f_i)` is the Jacobian matrix! -/
theorem schejaStorch_trace_eq {F : Type*} [Field F] {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) F}
    {p : Fin n → Polynomial F} (hp : ∀ i, (p i).Monic) (hpos : ∀ i, 0 < (p i).natDegree)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j)
    (x : MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)) :
    let A := MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)
    let q : MvPolynomial (Fin n) F →ₐ[F] A := Ideal.Quotient.mkₐ F (Ideal.span (Set.range f))
    Algebra.trace F A x =
      schejaStorchEta hp U hU (x * q (Matrix.of fun i j => MvPolynomial.pderiv j (f i)).det) := by
  intro A q
  have hmem_p : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) ∈ Ideal.span (Set.range f) := by
    intro i; rw [hU i]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have : FiniteDimensional F A := finiteDimensional_quot_of_monic_univar hp hmem_p
  let ΔB := mvBezoutian f
  let η : A →ₗ[F] F := schejaStorchEta hp U hU
  let a : (Fin n ⊕ Fin n →₀ ℕ) → A := fun m => q (MvPolynomial.monomial (expLeft m) 1)
  let b : (Fin n ⊕ Fin n →₀ ℕ) → A := fun m => ΔB.coeff m • q (MvPolynomial.monomial (expRight m) 1)
  -- Express `Algebra.lmul F A x` as a finite sum of rank-one operators `y ↦ η(x * a m * y) • b m`:
  have hlmul : Algebra.lmul F A x =
      ∑ m ∈ ΔB.support, (η.comp (Algebra.lmul F A (x * a m))).smulRight (b m) := by
    apply LinearMap.ext; intro y
    rw [LinearMap.sum_apply]
    change x * y = ∑ m ∈ ΔB.support, η (x * a m * y) • b m
    have hrep := schejaStorch_reproducing hp hpos U hU (x * y)
    rw [← hrep]
    refine Finset.sum_congr rfl fun m _ => ?_
    change η (x * y * q (MvPolynomial.monomial (expLeft m) 1)) • b m =
      η (x * a m * y) • b m
    congr 1
    congr 1
    dsimp only [a]
    ring
  rw [Algebra.trace_apply, hlmul, map_sum]
  have htr : ∑ m ∈ ΔB.support, LinearMap.trace F A ((η.comp (Algebra.lmul F A (x * a m))).smulRight (b m)) =
      η (x * ∑ m ∈ ΔB.support, a m * b m) := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [LinearMap.trace_smulRight]
    change η (x * a m * b m) = η (x * (a m * b m))
    rw [mul_assoc]
  rw [htr]
  -- Evaluate `∑ m ∈ ΔB.support, a m * b m = q (diagPoly ΔB) = q (det J_f)`!
  have hdiag : ∑ m ∈ ΔB.support, a m * b m =
      q (Matrix.of fun i j => MvPolynomial.pderiv j (f i)).det := by
    rw [← diagPoly_mvBezoutian f]
    change ∑ m ∈ ΔB.support, a m * b m = q (diagPoly ΔB)
    conv_rhs => rw [ΔB.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [monomial_eq_inl_mul_inr m (ΔB.coeff m), map_mul, diagPoly_inl, diagPoly_inr, map_mul]
    have hmon_smul : MvPolynomial.monomial (expLeft m) (ΔB.coeff m) =
        ΔB.coeff m • MvPolynomial.monomial (expLeft m) 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon_smul, map_smul]
    simp only [a, b, mul_smul_comm, smul_mul_assoc]
  rw [hdiag]

/-- **Corollary (Trace of `P / J`):** If the Jacobian determinant `J_A` is a unit in `A`, then
`Algebra.trace F A (x * J_A⁻¹) = η x`! -/
theorem schejaStorch_trace_mul_inv_eq {F : Type*} [Field F] {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) F}
    {p : Fin n → Polynomial F} (hp : ∀ i, (p i).Monic) (hpos : ∀ i, 0 < (p i).natDegree)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j)
    {Jinv : MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)}
    (hJinv : Jinv * Ideal.Quotient.mk (Ideal.span (Set.range f))
      (Matrix.of fun i j => MvPolynomial.pderiv j (f i)).det = 1)
    (x : MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)) :
    Algebra.trace F (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)) (x * Jinv) =
      schejaStorchEta hp U hU x := by
  rw [schejaStorch_trace_eq hp hpos U hU (x * Jinv), mul_assoc]
  change schejaStorchEta hp U hU (x * (Jinv * Ideal.Quotient.mk _ _)) = _
  rw [hJinv, mul_one]

/-- **Scheja–Storch Nondegeneracy:** For every nonzero `x ∈ A`, there exists `y ∈ A` with
`η(x * y) ≠ 0`! -/
theorem schejaStorch_nondegenerate {F : Type*} [Field F] {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) F}
    {p : Fin n → Polynomial F} (hp : ∀ i, (p i).Monic) (hpos : ∀ i, 0 < (p i).natDegree)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j)
    {x : MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)} (hx : x ≠ 0) :
    ∃ y : MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f),
      schejaStorchEta hp U hU (x * y) ≠ 0 := by
  by_contra hall; push Not at hall
  apply hx
  rw [← schejaStorch_reproducing hp hpos U hU x]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [hall _, zero_smul]

/-- **4-Line Reducedness from Unit Jacobian (`schejaStorch_isReduced`):**
Over ANY field `F`, if `det J_f` is a unit in `A = F[x] / (f)` (with monic univariate eliminants),
then `A` is reduced (`IsReduced A`), hence a finite product of fields by CRT! -/
theorem schejaStorch_isReduced {F : Type*} [Field F] {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) F}
    {p : Fin n → Polynomial F} (hp : ∀ i, (p i).Monic) (hpos : ∀ i, 0 < (p i).natDegree)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j)
    (hJunit : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range f))
      (Matrix.of fun i j => MvPolynomial.pderiv j (f i)).det)) :
    IsReduced (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)) := by
  let A := MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)
  let J : A := Ideal.Quotient.mk (Ideal.span (Set.range f))
    (Matrix.of fun i j => MvPolynomial.pderiv j (f i)).det
  refine ⟨fun x hx => ?_⟩
  by_contra hxne
  have hxJ_ne : x * J ≠ 0 := fun h0 => hxne (hJunit.mul_right_cancel (h0.trans (zero_mul J).symm))
  obtain ⟨y, hy⟩ := schejaStorch_nondegenerate hp hpos U hU hxJ_ne
  -- Show `x * y` is nilpotent, so `Algebra.lmul F A (x * y)` is nilpotent, hence its trace is `0`!
  have hnil_xy : IsNilpotent (x * y) := by
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, by rw [mul_pow, hk, zero_mul]⟩
  have hnil_lmul : IsNilpotent (Algebra.lmul F A (x * y)) := by
    obtain ⟨k, hk⟩ := hnil_xy
    refine ⟨k, ?_⟩
    rw [← map_pow, hk, map_zero]
  have htr0 : Algebra.trace F A (x * y) = 0 := by
    rw [Algebra.trace_apply]
    exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil_lmul).eq_zero
  rw [schejaStorch_trace_eq hp hpos U hU (x * y)] at htr0
  have heq : x * y * J = x * J * y := by ring
  exact hy (by rwa [← heq])

/-- **Specializing `mvMu` to `p_i = X^N`:** `mvMu (fun _ => X^N) g = g.coeff (N - 1, …, N - 1)`! -/
lemma mvMu_X_pow {F : Type*} [Field F] {n N : ℕ} (hN : 1 ≤ N) (g : MvPolynomial (Fin n) F) :
    mvMu (fun _ : Fin n => (Polynomial.X ^ N : Polynomial F)) g =
      g.coeff (Finsupp.equivFunOnFinite.symm fun _ => N - 1) := by
  classical
  let diag : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N - 1
  have hmon : ∀ i : Fin n, ((Polynomial.X ^ N : Polynomial F)).Monic := fun _ => Polynomial.monic_X_pow N
  have hdeg : ((Polynomial.X ^ N : Polynomial F)).natDegree = N := Polynomial.natDegree_X_pow N
  induction g using MvPolynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, ha, hb]
    exact (MvPolynomial.coeff_add diag a b).symm
  | monomial m c =>
    rw [mvMu_monomial, MvPolynomial.coeff_monomial]
    by_cases hm : m = diag
    · subst hm
      have hprod : ∏ i : Fin n, uniMu (Polynomial.X ^ N : Polynomial F) (Polynomial.X ^ diag i) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        have hi : diag i = N - 1 := rfl
        rw [hi, uniMu_X_pow_lt (hmon i) (by rw [hdeg]; omega) (by rw [hdeg]; omega), hdeg]
        simp
      rw [hprod, mul_one]
      change c = if diag = diag then c else 0
      simp
    · change c * _ = if m = diag then c else 0
      simp only [hm, ↓reduceIte]
      have hex : ∃ i : Fin n, m i ≠ N - 1 := by
        by_contra hall; push Not at hall
        exact hm (Finsupp.ext fun i => hall i)
      obtain ⟨i₀, hi₀⟩ := hex
      have h0 : uniMu (Polynomial.X ^ N : Polynomial F) (Polynomial.X ^ m i₀) = 0 := by
        by_cases hlt : m i₀ < N
        · rw [uniMu_X_pow_lt (hmon i₀) (by rw [hdeg]; omega) (by rw [hdeg]; exact hlt), hdeg]
          simp only [hi₀, ↓reduceIte]
        · exact uniMu_eq_zero_of_dvd (hmon i₀) (pow_dvd_pow Polynomial.X (not_lt.mp hlt))
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, mul_zero]

/-- **Socle Nonvanishing Theorem (`schejaStorch_socle_ne_zero`):**
Over ANY field `F`, given homogeneous polynomials `f : Fin n → F[x]` with `X_i^N = ∑_j A_{ij} f_j`
(`N ≥ 1`), if `F_soc` is homogeneous of degree `s` such that EVERY homogeneous polynomial of
degree `> s` lies in `Ideal.span (range f)` and `F_soc ∉ Ideal.span (range f)`, then
`(F_soc * A.det).coeff (N - 1, …, N - 1) ≠ 0`! -/
theorem schejaStorch_socle_ne_zero {F : Type*} [Field F] {n N s : ℕ} (hN : 1 ≤ N)
    {f : Fin n → MvPolynomial (Fin n) F}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hA : ∀ i : Fin n, (MvPolynomial.X i) ^ N = ∑ j : Fin n, A i j * f j)
    (hgt : ∀ {d : ℕ} {g : MvPolynomial (Fin n) F}, s < d → g.IsHomogeneous d →
      g ∈ Ideal.span (Set.range f))
    {Fsoc : MvPolynomial (Fin n) F} (hFhom : Fsoc.IsHomogeneous s)
    (hFnot : Fsoc ∉ Ideal.span (Set.range f)) :
    (Fsoc * A.det).coeff (Finsupp.equivFunOnFinite.symm fun _ => N - 1) ≠ 0 := by
  let p : Fin n → Polynomial F := fun _ => Polynomial.X ^ N
  let q : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f) :=
    Ideal.Quotient.mkₐ F (Ideal.span (Set.range f))
  have hp : ∀ i, (p i).Monic := fun _ => Polynomial.monic_X_pow N
  have hpos : ∀ i, 0 < (p i).natDegree := fun _ => by rw [Polynomial.natDegree_X_pow]; omega
  have hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, A i j * f j := by
    intro i; simp only [p, map_pow, Polynomial.aeval_X]; exact hA i
  have hne : q Fsoc ≠ 0 :=
    fun h0 => hFnot (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨y, hy⟩ := schejaStorch_nondegenerate hp hpos A hU hne
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  -- Decompose `g = C (g.coeff 0) + g_pos`, where `Fsoc * g_pos ∈ Ideal.span (range f)`!
  have hmul_eq : q Fsoc * q g = g.coeff 0 • q Fsoc := by
    rw [← map_mul, ← map_smul]
    apply Ideal.Quotient.eq.mpr
    rw [MvPolynomial.smul_eq_C_mul]
    have hdiff : Fsoc * g - MvPolynomial.C (g.coeff 0) * Fsoc =
        Fsoc * (g - MvPolynomial.C (g.coeff 0)) := by ring
    rw [hdiff, ← MvPolynomial.sum_homogeneousComponent (g - MvPolynomial.C (g.coeff 0)), Finset.mul_sum]
    refine Ideal.sum_mem _ fun d _ => ?_
    by_cases hd0 : d = 0
    · subst hd0
      have hc0 : MvPolynomial.homogeneousComponent 0 (g - MvPolynomial.C (g.coeff 0)) = 0 := by
        ext m
        rw [MvPolynomial.coeff_homogeneousComponent]
        change (if Finsupp.degree m = 0 then _ else 0) = 0
        split_ifs with hm
        · have hm0 : m = 0 := by
            ext i
            change ∑ j ∈ m.support, m j = 0 at hm
            rw [Finset.sum_eq_zero_iff] at hm
            by_cases hi : i ∈ m.support
            · exact hm i hi
            · exact Finsupp.notMem_support_iff.mp hi
          subst hm0
          simp [MvPolynomial.coeff_C]
        · rfl
      rw [hc0, mul_zero]; exact Ideal.zero_mem _
    · exact hgt (by omega) (hFhom.mul (MvPolynomial.homogeneousComponent_isHomogeneous d _))
  change schejaStorchEta hp A hU (q Fsoc * q g) ≠ 0 at hy
  rw [hmul_eq, map_smul, smul_eq_mul] at hy
  have hη_ne : schejaStorchEta hp A hU (q Fsoc) ≠ 0 := right_ne_zero_of_mul hy
  rwa [show q Fsoc = Ideal.Quotient.mk (Ideal.span (Set.range f)) Fsoc from rfl,
    schejaStorchEta_mk, mvMu_X_pow hN] at hη_ne

/-- **Homogeneous Socle Nonvanishing Without High-Degree Membership (`schejaStorch_homog_socle_ne_zero`):**
If `X_i^N = ∑_j A_{ij} f_j` with `A_{ij}` homogeneous of degree `N - d_j` (`d_j ≤ N`, `n ≤ ∑ d_j`,
`1 ≤ N`), and `Fsoc ∉ (f)` is homogeneous of exact socle degree `(∑ d_j) - n`, then the top-monomial
coefficient `(Fsoc * det A).coeff (N-1, …, N-1)` is **NONZERO**! -/
theorem schejaStorch_homog_socle_ne_zero {F : Type*} [Field F] {n N : ℕ} (hN : 1 ≤ N)
    {d : Fin n → ℕ} (hd : ∀ j, d j ≤ N) (hsum_ge : n ≤ ∑ j : Fin n, d j)
    {f : Fin n → MvPolynomial (Fin n) F}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hA : ∀ i : Fin n, (MvPolynomial.X i) ^ N = ∑ j : Fin n, A i j * f j)
    (hA_hom : ∀ i j : Fin n, (A i j).IsHomogeneous (N - d j))
    {Fsoc : MvPolynomial (Fin n) F} (hFhom : Fsoc.IsHomogeneous ((∑ j : Fin n, d j) - n))
    (hFnot : Fsoc ∉ Ideal.span (Set.range f)) :
    (Fsoc * A.det).coeff (Finsupp.equivFunOnFinite.symm fun _ => N - 1) ≠ 0 := by
  let p : Fin n → Polynomial F := fun _ => Polynomial.X ^ N
  let q : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f) :=
    Ideal.Quotient.mkₐ F (Ideal.span (Set.range f))
  have hp : ∀ i, (p i).Monic := fun _ => Polynomial.monic_X_pow N
  have hpos : ∀ i, 0 < (p i).natDegree := fun _ => by rw [Polynomial.natDegree_X_pow]; omega
  have hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, A i j * f j := by
    intro i; simp only [p, map_pow, Polynomial.aeval_X]; exact hA i
  have hne : q Fsoc ≠ 0 := fun h0 => hFnot (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨y, hy⟩ := schejaStorch_nondegenerate hp hpos A hU hne
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  let eTop : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N - 1
  have hmul_ne : (Fsoc * g * A.det).coeff eTop ≠ 0 := by
    have hqmul : q Fsoc * Ideal.Quotient.mk (Ideal.span (Set.range f)) g =
        Ideal.Quotient.mk (Ideal.span (Set.range f)) (Fsoc * g) := rfl
    rw [hqmul, schejaStorchEta_mk, mvMu_X_pow hN] at hy
    exact hy
  have hsum_le : ∑ j : Fin n, d j ≤ n * N := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hd j
  have hdeg_det_eq : ∑ j : Fin n, (N - d j) = n * N - ∑ j : Fin n, d j := by
    have hadd : ∑ j : Fin n, (N - d j) + ∑ j : Fin n, d j = n * N := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ j : Fin n, (N - d j) + d j = N := fun j => Nat.sub_add_cancel (hd j)
      simp [h1]
    omega
  have hdet_hom : A.det.IsHomogeneous (n * N - ∑ j : Fin n, d j) := by
    rw [Matrix.det_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
    have hprod_hom : ∀ s : Finset (Fin n),
        (∏ j ∈ s, A (σ j) j).IsHomogeneous (∑ j ∈ s, (N - d j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one (Fin n) F
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact (hA_hom (σ a) a).mul ih
    have hfull : (∏ j : Fin n, A (σ j) j).IsHomogeneous (n * N - ∑ j : Fin n, d j) := by
      rw [← hdeg_det_eq]; exact hprod_hom Finset.univ
    have hsm : Equiv.Perm.sign σ • ∏ j : Fin n, A (σ j) j =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : F) * ∏ j : Fin n, A (σ j) j := by
      rw [Units.smul_def, ← MvPolynomial.smul_eq_C_mul, Int.cast_smul_eq_zsmul]
    rw [hsm]
    simpa using (MvPolynomial.isHomogeneous_C (Fin n) ((Equiv.Perm.sign σ : ℤ) : F)).mul hfull
  let gpos := g - MvPolynomial.C (g.coeff 0)
  have heTop_deg : Finsupp.degree eTop = n * (N - 1) := by
    change ∑ i ∈ eTop.support, eTop i = n * (N - 1)
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
    simp [eTop]
  have hpos_zero : (Fsoc * gpos * A.det).coeff eTop = 0 := by
    have hsum : Fsoc * gpos * A.det =
        ∑ m ∈ gpos.support, Fsoc * MvPolynomial.monomial m (gpos.coeff m) * A.det := by
      conv_lhs => rw [gpos.as_sum, Finset.mul_sum, Finset.sum_mul]
    rw [hsum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm_ne : m ≠ 0 := by
      intro hm0; subst hm0
      have hc0 : gpos.coeff 0 = 0 := by simp [gpos, MvPolynomial.coeff_C]
      exact MvPolynomial.mem_support_iff.mp hm hc0
    have hm_deg_pos : 1 ≤ Finsupp.degree m := by
      by_contra hlt
      have hd0 : Finsupp.degree m = 0 := by omega
      apply hm_ne; ext i
      change ∑ j ∈ m.support, m j = 0 at hd0
      rw [Finset.sum_eq_zero_iff] at hd0
      by_cases hi : i ∈ m.support
      · exact hd0 i hi
      · exact Finsupp.notMem_support_iff.mp hi
    have hmon_hom : (MvPolynomial.monomial m (gpos.coeff m)).IsHomogeneous (Finsupp.degree m) :=
      MvPolynomial.isHomogeneous_monomial (gpos.coeff m) rfl
    have hterm_hom : (Fsoc * MvPolynomial.monomial m (gpos.coeff m) * A.det).IsHomogeneous
        (((∑ j : Fin n, d j) - n) + Finsupp.degree m + (n * N - ∑ j : Fin n, d j)) :=
      (hFhom.mul hmon_hom).mul hdet_hom
    by_contra hc_ne
    have hwt := hterm_hom hc_ne
    have hwt_eq : Finsupp.weight (1 : Fin n → ℕ) eTop = Finsupp.degree eTop := by
      rw [Finsupp.weight_apply]
      change ∑ i ∈ eTop.support, eTop i • 1 = ∑ i ∈ eTop.support, eTop i
      simp
    rw [hwt_eq, heTop_deg] at hwt
    have hmul_sub : n * (N - 1) = n * N - n := by rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  have hsplit : Fsoc * g * A.det = MvPolynomial.C (g.coeff 0) * (Fsoc * A.det) + Fsoc * gpos * A.det := by
    simp only [gpos]; ring
  have hadd_c : (MvPolynomial.C (g.coeff 0) * (Fsoc * A.det) + Fsoc * gpos * A.det).coeff eTop =
      (MvPolynomial.C (g.coeff 0) * (Fsoc * A.det)).coeff eTop + (Fsoc * gpos * A.det).coeff eTop :=
    MvPolynomial.coeff_add eTop _ _
  rw [hsplit, hadd_c, hpos_zero, add_zero, MvPolynomial.coeff_C_mul] at hmul_ne
  exact right_ne_zero_of_mul hmul_ne

end SchejaStorchMain

end SchejaStorch

/-! ## Part 2: `algRes` Invariance, Transformation Law, `GL₄`-Equivariance & Trace Bridge -/

section AlgResAlgebra

private lemma injective_of_surjective_dual.{u} {F A : Type u} [Field F] [AddCommGroup A] [Module F A]
    [FiniteDimensional F A] (Ψ : Module.Dual F A →ₗ[F] A) (hΨ : Function.Surjective Ψ) :
    Function.Injective Ψ := by
  have hdim : Module.finrank F (Module.Dual F A) = Module.finrank F A := Subspace.dual_finrank_eq
  have hrange : LinearMap.range Ψ = ⊤ := LinearMap.range_eq_top.mpr hΨ
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [hrange, finrank_top, hdim] at hrk
  have hker0 : Module.finrank F (LinearMap.ker Ψ) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)

/-- **Uniqueness of the Scheja–Storch Functional from the Bezoutian Reproducing Identity:**
Over any field `F`, given `f` with a monic positive-degree eliminant system `(p, U)`, ANY `F`-linear
functional `λ : A →ₗ[F] F` satisfying the Bezoutian reproducing formula equals `schejaStorchEta hp U hU`! -/
theorem schejaStorchEta_eq_of_reproducing {F : Type*} [Field F] {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) F}
    {p : Fin n → Polynomial F} (hp : ∀ i, (p i).Monic) (hpos : ∀ i, 0 < (p i).natDegree)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j)
    (lam : (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)) →ₗ[F] F)
    (hlam : ∀ u : MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f),
      let q := Ideal.Quotient.mkₐ F (Ideal.span (Set.range f))
      ∑ m ∈ (mvBezoutian f).support,
        lam (u * q (MvPolynomial.monomial (expLeft m) 1)) •
          ((mvBezoutian f).coeff m • q (MvPolynomial.monomial (expRight m) 1)) = u) :
    lam = schejaStorchEta hp U hU := by
  let A := MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)
  let q : MvPolynomial (Fin n) F →ₐ[F] A := Ideal.Quotient.mkₐ F (Ideal.span (Set.range f))
  have hmem_p : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) ∈ Ideal.span (Set.range f) := by
    intro i; rw [hU i]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have : FiniteDimensional F A := finiteDimensional_quot_of_monic_univar hp hmem_p
  let ΔB := mvBezoutian f
  let Ψ : Module.Dual F A →ₗ[F] A :=
    { toFun := fun φ => ∑ m ∈ ΔB.support,
        φ (q (MvPolynomial.monomial (expLeft m) 1)) • (ΔB.coeff m • q (MvPolynomial.monomial (expRight m) 1))
      map_add' := fun φ₁ φ₂ => by
        simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c φ => by
        simp only [LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hΨ_surj : Function.Surjective Ψ := fun u => by
    refine ⟨(schejaStorchEta hp U hU).comp (Algebra.lmul F A u), ?_⟩
    exact schejaStorch_reproducing hp hpos U hU u
  have hΨ_inj : Function.Injective Ψ := injective_of_surjective_dual Ψ hΨ_surj
  have h1_lam : Ψ lam = 1 := by
    have h := hlam 1
    simp only [one_mul] at h
    exact h
  have h1_eta : Ψ (schejaStorchEta hp U hU) = 1 := by
    have h := schejaStorch_reproducing hp hpos U hU 1
    simp only [one_mul] at h
    exact h
  exact hΨ_inj (h1_lam.trans h1_eta.symm)

/-- **5-Line Independence of `schejaStorchEta` from Eliminants `(p, U)` (`schejaStorchEta_indep`):**
Any two monic positive-degree eliminant systems `(p, U)` and `(p', U')` for the SAME ideal `(f)`
define the EXACT SAME Frobenius functional `schejaStorchEta`! -/
theorem schejaStorchEta_indep {F : Type*} [Field F] {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) F}
    {p p' : Fin n → Polynomial F}
    (hp : ∀ i, (p i).Monic) (hpos : ∀ i, 0 < (p i).natDegree)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j)
    (hp' : ∀ i, (p' i).Monic) (hpos' : ∀ i, 0 < (p' i).natDegree)
    (U' : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU' : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p' i) = ∑ j : Fin n, U' i j * f j) :
    schejaStorchEta hp' U' hU' = schejaStorchEta hp U hU :=
  schejaStorchEta_eq_of_reproducing hp hpos U hU (schejaStorchEta hp' U' hU')
    (schejaStorch_reproducing hp' hpos' U' hU')

/-- **`GL_n`-Equivariance of `schejaStorchEta` (`schejaStorchEta_gl_equiv`):**
For ANY `n`, ANY field `F`, and ANY invertible `M ∈ GL_n(F)` with `f'_i = linChangeHom M (f_i)`,
we have `M.det * η'(q'(linChangeHom M g)) = η(q(g))` for ALL `g ∈ F[x]`! -/
theorem schejaStorchEta_gl_equiv {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (hM : IsUnit M.det)
    {f : Fin n → MvPolynomial (Fin n) F}
    {p p' : Fin n → Polynomial F}
    (hp : ∀ i, (p i).Monic) (hpos : ∀ i, 0 < (p i).natDegree)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j)
    (hp' : ∀ i, (p' i).Monic) (hpos' : ∀ i, 0 < (p' i).natDegree)
    (U' : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU' : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p' i) =
      ∑ j : Fin n, U' i j * linChangeHom M (f j))
    (g : MvPolynomial (Fin n) F) :
    M.det * schejaStorchEta hp' U' hU'
        (Ideal.Quotient.mk (Ideal.span (Set.range fun j => linChangeHom M (f j))) (linChangeHom M g)) =
      schejaStorchEta hp U hU (Ideal.Quotient.mk (Ideal.span (Set.range f)) g) := by
  classical
  let φ := linChangeEquiv M hM
  let f' : Fin n → MvPolynomial (Fin n) F := fun i => φ (f i)
  let I := Ideal.span (Set.range f)
  let I' := Ideal.span (Set.range f')
  let A := MvPolynomial (Fin n) F ⧸ I
  let A' := MvPolynomial (Fin n) F ⧸ I'
  let q : MvPolynomial (Fin n) F →ₐ[F] A := Ideal.Quotient.mkₐ F I
  let q' : MvPolynomial (Fin n) F →ₐ[F] A' := Ideal.Quotient.mkₐ F I'
  have hφ_C : ∀ c : F, φ (MvPolynomial.C c) = MvPolynomial.C c := fun c => linChangeHom_C M c
  -- Induced `F`-algebra equivalence `eM : A ≃ₐ[F] A'` sending `q h ↦ q' (φ h)`:
  have hmapI : I.map φ.toRingHom = I' := by
    rw [Ideal.map_span]
    congr 1; ext y; simp [f']
  have hle_fwd : I ≤ I'.comap φ.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap, hmapI]
  have hle_inv : I' ≤ I.comap φ.symm.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap, ← hmapI, Ideal.map_map]
    have hcomp : φ.symm.toRingHom.comp φ.toRingHom = RingHom.id _ :=
      RingHom.ext fun x => φ.symm_apply_apply x
    rw [hcomp, Ideal.map_id]
  let fwd : A →ₐ[F] A' := Ideal.Quotient.liftₐ I (q'.comp φ.toAlgHom) (fun a ha => by
    change q' (φ a) = 0; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle_fwd ha))
  let inv : A' →ₐ[F] A := Ideal.Quotient.liftₐ I' (q.comp φ.symm.toAlgHom) (fun a ha => by
    change q (φ.symm a) = 0; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle_inv ha))
  let eM : A ≃ₐ[F] A' := AlgEquiv.ofAlgHom fwd inv
    (by apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro i
        change q' (φ (φ.symm (MvPolynomial.X i))) = q' (MvPolynomial.X i)
        rw [φ.apply_symm_apply])
    (by apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro i
        change q (φ.symm (φ (MvPolynomial.X i))) = q (MvPolynomial.X i)
        rw [φ.symm_apply_apply])
  have heM_q : ∀ h : MvPolynomial (Fin n) F, eM (q h) = q' (φ h) := fun _ => rfl
  -- Double-variable change of coordinates `Φ : F[x, y] →ₐ[F] F[x, y]` applying `φ` to both `x` and `y`:
  let Pxy := MvPolynomial (Fin n ⊕ Fin n) F
  let Φ : Pxy →ₐ[F] Pxy := MvPolynomial.aeval
    (Sum.elim (fun i => inlPoly (φ (MvPolynomial.X i))) (fun i => inrPoly (φ (MvPolynomial.X i))))
  have hΦ_inl : ∀ h : MvPolynomial (Fin n) F, Φ (inlPoly h) = inlPoly (φ h) := fun h => by
    induction h using MvPolynomial.induction_on with
    | C c =>
      rw [inlPoly, MvPolynomial.rename_C, hφ_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.rename_C]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, map_mul, ha]
      congr 1
      rw [inlPoly, MvPolynomial.rename_X, MvPolynomial.aeval_X]
      rfl
  have hΦ_inr : ∀ h : MvPolynomial (Fin n) F, Φ (inrPoly h) = inrPoly (φ h) := fun h => by
    induction h using MvPolynomial.induction_on with
    | C c =>
      rw [inrPoly, MvPolynomial.rename_C, hφ_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.rename_C]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, map_mul, ha]
      congr 1
      rw [inrPoly, MvPolynomial.rename_X, MvPolynomial.aeval_X]
      rfl
  -- Build the pulled-back difference-quotient matrix `C₂ = Φ(diffQuotMat f) * M`:
  let C₂ : Matrix (Fin n) (Fin n) Pxy :=
    (Φ.toRingHom.mapMatrix (diffQuotMat f)) * M.map (MvPolynomial.C : F → Pxy)
  have hC₂ : ∀ i : Fin n, ∑ j : Fin n, C₂ i j * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) =
      inrPoly (f' i) - inlPoly (f' i) := by
    intro i
    have h1 : ∑ j : Fin n, C₂ i j * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) =
        ∑ k : Fin n, Φ (diffQuotMat f i k) *
          ∑ j : Fin n, MvPolynomial.C (M k j) * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) := by
      have hC2e : ∀ j : Fin n, C₂ i j = ∑ k : Fin n, Φ (diffQuotMat f i k) * MvPolynomial.C (M k j) := fun j => rfl
      calc ∑ j : Fin n, C₂ i j * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j))
          = ∑ j : Fin n, ∑ k : Fin n, Φ (diffQuotMat f i k) * (MvPolynomial.C (M k j) * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hC2e j, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
        _ = ∑ k : Fin n, ∑ j : Fin n, Φ (diffQuotMat f i k) * (MvPolynomial.C (M k j) * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j))) := Finset.sum_comm
        _ = ∑ k : Fin n, Φ (diffQuotMat f i k) * ∑ j : Fin n, MvPolynomial.C (M k j) * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) := by
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [h1]
    have hdiff_k : ∀ k : Fin n,
        ∑ j : Fin n, MvPolynomial.C (M k j) * (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j)) =
          Φ (MvPolynomial.X (Sum.inr k) - MvPolynomial.X (Sum.inl k)) := fun k => by
      rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      dsimp only [Sum.elim]
      have hφX : φ (MvPolynomial.X k) = ∑ j : Fin n, MvPolynomial.C (M k j) * MvPolynomial.X j :=
        linChangeHom_X M k
      rw [hφX, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, inrPoly, inlPoly, MvPolynomial.rename_C, MvPolynomial.rename_C,
        MvPolynomial.rename_X, MvPolynomial.rename_X, mul_sub]
    simp_rw [hdiff_k, ← map_mul, ← map_sum, ← diffQuotMat_spec f i, map_sub, hΦ_inr, hΦ_inl]
    rfl
  -- Apply `schejaStorch_bezoutian_congr_gen` to `C₂` and evaluate with `evalLeft (mvMu p') q'`:
  have hcongr := schejaStorch_bezoutian_congr_gen f' C₂ hC₂ p' U' hU'
  have hC₂_det : C₂.det = MvPolynomial.C M.det * Φ (mvBezoutian f) := by
    have hM_map : M.map (MvPolynomial.C : F → Pxy) = (MvPolynomial.C : F →+* Pxy).mapMatrix M := rfl
    rw [Matrix.det_mul, hM_map, ← RingHom.map_det, ← RingHom.map_det, mul_comm]
    rfl
  have hq'_p : ∀ i : Fin n, q' (Polynomial.aeval (MvPolynomial.X i) (p' i)) = 0 := fun i =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (by
      rw [hU' i]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
  let η' := schejaStorchEta hp' U' hU'
  let lam : A →ₗ[F] F := (M.det • η').comp eM.toLinearMap
  have hlam_rep : ∀ u : A,
      ∑ m ∈ (mvBezoutian f).support,
        lam (u * q (MvPolynomial.monomial (expLeft m) 1)) •
          ((mvBezoutian f).coeff m • q (MvPolynomial.monomial (expRight m) 1)) = u := by
    intro u
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective u
    change ∑ m ∈ (mvBezoutian f).support,
        lam (q h * q (MvPolynomial.monomial (expLeft m) 1)) •
          ((mvBezoutian f).coeff m • q (MvPolynomial.monomial (expRight m) 1)) = q h
    -- Evaluate `evalLeft (mvMu p') q' (inlPoly (φ h) * (inlPoly U'.det * C₂.det - ∏ coordBezout)) = 0`:
    have hvan : evalLeft (mvMu p') q'
        (inlPoly (φ h) * (inlPoly U'.det * C₂.det - ∏ i : Fin n, coordBezout i (p' i))) = 0 := by
      have hall : ∀ z ∈ Ideal.span (Set.range (fun i : Fin n => inlPoly (Polynomial.aeval (MvPolynomial.X i) (p' i))) ∪
            Set.range (fun i : Fin n => inrPoly (f' i))),
          ∀ w : Pxy, evalLeft (mvMu p') q' (w * z) = 0 := by
        intro z hz
        refine Submodule.span_induction ?_ (fun w => by rw [mul_zero, map_zero])
          (fun x y _ _ hx hy w => by rw [mul_add, map_add, hx w, hy w, add_zero])
          (fun r x _ hx w => by rw [smul_eq_mul, ← mul_assoc]; exact hx (w * r)) hz
        rintro y (⟨i, rfl⟩ | ⟨i, rfl⟩) w
        · exact evalLeft_mul_inl_eq_zero (mvMu p') q' (mvMu_mul_univar_eq_zero hp' i) w
        · exact evalLeft_mul_inr_eq_zero (mvMu p') q'
            (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)) w
      exact hall _ hcongr (inlPoly (φ h))
    rw [mul_sub, map_sub, evalLeft_coordBezout_prod hp' hpos' q' hq'_p (φ h), sub_eq_zero] at hvan
    -- Expand `inlPoly (φ h) * (inlPoly U'.det * C₂.det)` via `(mvBezoutian f).as_sum`:
    have hexp : evalLeft (mvMu p') q' (inlPoly (φ h) * (inlPoly U'.det * C₂.det)) =
        eM (∑ m ∈ (mvBezoutian f).support,
          lam (q h * q (MvPolynomial.monomial (expLeft m) 1)) •
            ((mvBezoutian f).coeff m • q (MvPolynomial.monomial (expRight m) 1))) := by
      rw [hC₂_det, map_sum]
      have hΦ_sum : Φ (mvBezoutian f) = ∑ m ∈ (mvBezoutian f).support,
          MvPolynomial.C ((mvBezoutian f).coeff m) *
            (inlPoly (φ (MvPolynomial.monomial (expLeft m) 1)) *
             inrPoly (φ (MvPolynomial.monomial (expRight m) 1))) := by
        conv_lhs => rw [(mvBezoutian f).as_sum, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [monomial_eq_inl_mul_inr m ((mvBezoutian f).coeff m),
          show MvPolynomial.monomial (expLeft m) ((mvBezoutian f).coeff m) =
            MvPolynomial.C ((mvBezoutian f).coeff m) * MvPolynomial.monomial (expLeft m) 1 by
            rw [← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
          map_mul, map_mul, map_mul, hΦ_inl, hΦ_inr, hΦ_inl]
        have hC_φ : inlPoly (φ (MvPolynomial.C ((mvBezoutian f).coeff m))) =
            MvPolynomial.C ((mvBezoutian f).coeff m) := by
          rw [hφ_C, inlPoly, MvPolynomial.rename_C]
        rw [hC_φ, mul_assoc]
      rw [hΦ_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hterm : inlPoly (φ h) * (inlPoly U'.det * (MvPolynomial.C M.det *
          (MvPolynomial.C ((mvBezoutian f).coeff m) *
            (inlPoly (φ (MvPolynomial.monomial (expLeft m) 1)) *
             inrPoly (φ (MvPolynomial.monomial (expRight m) 1)))))) =
          (M.det * (mvBezoutian f).coeff m) •
            (inlPoly (φ h * φ (MvPolynomial.monomial (expLeft m) 1) * U'.det) *
             inrPoly (φ (MvPolynomial.monomial (expRight m) 1))) := by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, map_mul, map_mul]
        ring
      rw [hterm, map_smul, evalLeft_inl_mul_inr, map_smul, map_smul, heM_q]
      have hη' : mvMu p' (φ h * φ (MvPolynomial.monomial (expLeft m) 1) * U'.det) =
          η' (eM (q h * q (MvPolynomial.monomial (expLeft m) 1))) := by
        rw [← map_mul φ, ← schejaStorchEta_mk hp' U' hU', map_mul eM, heM_q, heM_q, ← map_mul q', map_mul φ]
        rfl
      rw [hη']
      change (M.det * (mvBezoutian f).coeff m) • (η' (eM (q h * q (MvPolynomial.monomial (expLeft m) 1))) • _) =
        (M.det * η' (eM (q h * q (MvPolynomial.monomial (expLeft m) 1)))) • ((mvBezoutian f).coeff m • _)
      rw [smul_smul, smul_smul]
      congr 1; ring
    rw [hexp] at hvan
    exact eM.injective (hvan.trans (heM_q h).symm)
  have heq := schejaStorchEta_eq_of_reproducing hp hpos U hU lam hlam_rep
  have hval := LinearMap.congr_fun heq (q g)
  exact hval

theorem algRes_eq_schejaStorchEta {F : Type*} [Field F] {N : ℕ} (hN : 1 ≤ N)
    {f : Fin 4 → MvPolynomial (Fin 4) F}
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) F))
    (hA : ∀ i : Fin 4, (MvPolynomial.X i) ^ N = ∑ j : Fin 4, A i j * f j)
    (g : MvPolynomial (Fin 4) F) :
    algRes N A g = schejaStorchEta (p := fun _ : Fin 4 => (Polynomial.X ^ N : Polynomial F))
      (fun _ => Polynomial.monic_X_pow N) A
      (fun i => by simp only [map_pow, Polynomial.aeval_X]; exact hA i)
      (Ideal.Quotient.mk (Ideal.span (Set.range f)) g) := by
  rw [schejaStorchEta_mk, mvMu_X_pow hN]
  rfl

/-- **Independence of `algRes` from BOTH matrix `A` AND power `N` (`algRes_indep`):** -/
theorem algRes_indep {F : Type*} [Field F] {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {f : Fin 4 → MvPolynomial (Fin 4) F}
    (A₁ A₂ : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) F))
    (hA₁ : ∀ i : Fin 4, (MvPolynomial.X i) ^ N₁ = ∑ j : Fin 4, A₁ i j * f j)
    (hA₂ : ∀ i : Fin 4, (MvPolynomial.X i) ^ N₂ = ∑ j : Fin 4, A₂ i j * f j)
    (g : MvPolynomial (Fin 4) F) :
    algRes N₁ A₁ g = algRes N₂ A₂ g := by
  rw [algRes_eq_schejaStorchEta hN₁ A₁ hA₁ g, algRes_eq_schejaStorchEta hN₂ A₂ hA₂ g]
  have heq := schejaStorchEta_indep
    (fun _ => Polynomial.monic_X_pow N₂) (fun _ => by rw [Polynomial.natDegree_X_pow]; omega)
    A₂ (fun i => by simp only [map_pow, Polynomial.aeval_X]; exact hA₂ i)
    (fun _ => Polynomial.monic_X_pow N₁) (fun _ => by rw [Polynomial.natDegree_X_pow]; omega)
    A₁ (fun i => by simp only [map_pow, Polynomial.aeval_X]; exact hA₁ i)
  exact LinearMap.congr_fun heq _

/-- **Transformation Law for `algRes` (`algRes_transform`):**
If `g_i = ∑_j T_{ij} f_j`, `X_i^{N₁} = ∑_j A_{ij} f_j`, `X_i^{N₂} = ∑_j B_{ij} g_j`,
then `algRes N₁ A P = algRes N₂ B (P * T.det)`! -/
theorem algRes_transform {F : Type*} [Field F] {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {f g : Fin 4 → MvPolynomial (Fin 4) F}
    (T A B : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) F))
    (hT : ∀ i : Fin 4, g i = ∑ j : Fin 4, T i j * f j)
    (hA : ∀ i : Fin 4, (MvPolynomial.X i) ^ N₁ = ∑ j : Fin 4, A i j * f j)
    (hB : ∀ i : Fin 4, (MvPolynomial.X i) ^ N₂ = ∑ j : Fin 4, B i j * g j)
    (P : MvPolynomial (Fin 4) F) :
    algRes N₁ A P = algRes N₂ B (P * T.det) := by
  have hBT : ∀ i : Fin 4, (MvPolynomial.X i) ^ N₂ = ∑ j : Fin 4, (B * T) i j * f j := fun i => by
    rw [hB i]
    simp_rw [hT, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [algRes_indep hN₁ hN₂ A (B * T) hA hBT P]
  unfold algRes
  rw [Matrix.det_mul, mul_comm B.det T.det, mul_assoc]

/-- **`GL₄`-Equivariance of `algRes` (`algRes_gl_equiv`):**
Under `X_i ↦ ∑_j M_{ij} X_j` (`IsUnit M.det`), `M.det * algRes N' A' (linChangeHom M P) = algRes N A P`! -/
theorem algRes_gl_equiv {F : Type*} [Field F] (M : Matrix (Fin 4) (Fin 4) F) (hM : IsUnit M.det)
    {N N' : ℕ} (hN : 1 ≤ N) (hN' : 1 ≤ N')
    {f : Fin 4 → MvPolynomial (Fin 4) F}
    (A A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) F))
    (hA : ∀ i : Fin 4, (MvPolynomial.X i) ^ N = ∑ j : Fin 4, A i j * f j)
    (hA' : ∀ i : Fin 4, (MvPolynomial.X i) ^ N' = ∑ j : Fin 4, A' i j * linChangeHom M (f j))
    (P : MvPolynomial (Fin 4) F) :
    M.det * algRes N' A' (linChangeHom M P) = algRes N A P := by
  rw [algRes_eq_schejaStorchEta hN A hA P, algRes_eq_schejaStorchEta hN' A' hA' (linChangeHom M P)]
  exact schejaStorchEta_gl_equiv M hM
    (fun _ => Polynomial.monic_X_pow N) (fun _ => by rw [Polynomial.natDegree_X_pow]; omega)
    A (fun i => by simp only [map_pow, Polynomial.aeval_X]; exact hA i)
    (fun _ => Polynomial.monic_X_pow N') (fun _ => by rw [Polynomial.natDegree_X_pow]; omega)
    A' (fun i => by simp only [map_pow, Polynomial.aeval_X]; exact hA' i) P

end AlgResAlgebra

end FptGlobalOneForm

end

universe u

theorem solution : FptGlobalOneForm.GlobalOneFormBezoutianBundle.{u} where
  finiteDimensional_quot_of_monic_univar := @FptGlobalOneForm.finiteDimensional_quot_of_monic_univar.{u}
  schejaStorch_trace_mul_inv_eq := @FptGlobalOneForm.schejaStorch_trace_mul_inv_eq.{u}
  schejaStorch_isReduced := @FptGlobalOneForm.schejaStorch_isReduced.{u}
  schejaStorch_homog_socle_ne_zero := @FptGlobalOneForm.schejaStorch_homog_socle_ne_zero.{u}
  schejaStorchEta_indep := @FptGlobalOneForm.schejaStorchEta_indep.{u}
  algRes_eq_schejaStorchEta := @FptGlobalOneForm.algRes_eq_schejaStorchEta.{u}
  algRes_gl_equiv := @FptGlobalOneForm.algRes_gl_equiv.{u}
