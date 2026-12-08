-- Prove2me | solution 1 for SchmidtNonAdd.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T16:38:02.083921+00:00
-- url     : https://prove2.me/submissions/c6dd9826-29ca-446d-9cb4-608306028ab0

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence

open Filter Topology SchmidtNonAdd
open scoped Matrix ComplexOrder

noncomputable section

private lemma proj_posSemidef {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (proj v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [proj, Matrix.conjTranspose_apply, mul_comm]
  · intro x
    let z : ℂ := ∑ j, star (v j) * x j
    have hmul : star x ⬝ᵥ (proj v) *ᵥ x = star z * z := by
      simp only [z, dotProduct, Matrix.mulVec, proj, Matrix.of_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hmul, Complex.star_def, Complex.conj_mul']
    rw [← Complex.ofReal_zero, ← Complex.ofReal_pow, Complex.real_le_real]
    exact sq_nonneg _

private lemma krausApply_posSemidef {K ι κ : Type*} [Fintype K] [Fintype ι] [Fintype κ]
    (E : K → Matrix κ ι ℂ) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (QAlgorithms.krausApply E A).PosSemidef := by
  unfold QAlgorithms.krausApply
  refine Finset.sum_induction (fun j => E j * A * (E j)ᴴ) Matrix.PosSemidef
    (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun j _ => ?_)
  exact hA.mul_mul_conjTranspose_same (E j)

private lemma krausApply_smul {K ι κ : Type*} [Fintype K] [Fintype ι]
    (E : K → Matrix κ ι ℂ) (c : ℂ) (A : Matrix ι ι ℂ) :
    QAlgorithms.krausApply E (c • A) = c • QAlgorithms.krausApply E A := by
  simp [QAlgorithms.krausApply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

private lemma krausApply_sub {K ι κ : Type*} [Fintype K] [Fintype ι]
    (E : K → Matrix κ ι ℂ) (A B : Matrix ι ι ℂ) :
    QAlgorithms.krausApply E (A - B) = QAlgorithms.krausApply E A - QAlgorithms.krausApply E B := by
  simp [QAlgorithms.krausApply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

private lemma krausApply_zero {K ι κ : Type*} [Fintype K] [Fintype ι]
    (E : K → Matrix κ ι ℂ) :
    QAlgorithms.krausApply E 0 = 0 := by
  simp [QAlgorithms.krausApply]

private lemma maxCoh_apply {d : ℕ} (i j : Fin d) :
    maxCoh d i j = (d : ℂ)⁻¹ := by
  simp only [maxCoh, proj, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
  have hreal : (1 / Real.sqrt d) * (1 / Real.sqrt d) = (d : ℝ)⁻¹ := by
    rw [one_div, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  have hcast := congrArg (fun r : ℝ => (r : ℂ)) hreal
  simpa using hcast

private lemma dephase_maxCoh {d : ℕ} :
    dephase (maxCoh d) = (d : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [dephase, maxCoh_apply]
  · simp [dephase, h]

private lemma maxCoh_mul_maxCoh {d : ℕ} (hd : d ≠ 0) :
    maxCoh d * maxCoh d = maxCoh d := by
  ext i j
  simp only [Matrix.mul_apply, maxCoh_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  field_simp [hd']

private lemma maxCoh_conjTranspose {d : ℕ} :
    (maxCoh d)ᴴ = maxCoh d := by
  ext i j
  simp [Matrix.conjTranspose_apply, maxCoh_apply]

private lemma one_sub_maxCoh_posSemidef {d : ℕ} (hd : d ≠ 0) :
    (1 - maxCoh d).PosSemidef := by
  have hidem : (1 - maxCoh d)ᴴ * (1 - maxCoh d) = 1 - maxCoh d := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, maxCoh_conjTranspose,
      sub_mul, one_mul, mul_sub, mul_one, maxCoh_mul_maxCoh hd]
    abel
  rw [← hidem]
  exact Matrix.posSemidef_conjTranspose_mul_self (1 - maxCoh d)

private lemma exists_conjTranspose_mul_self_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    ∃ B : Matrix ι ι ℂ, Bᴴ * B = A := by
  let U : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary
  let ev : ι → ℝ := hA.isHermitian.eigenvalues
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i => ((Real.sqrt (ev i) : ℝ) : ℂ)
  refine ⟨D * Uᴴ, ?_⟩
  have hD_herm : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D, Matrix.conjTranspose_apply]
    · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hDD : D * D = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
    · simp [D, h]
  calc
    (D * Uᴴ)ᴴ * (D * Uᴴ) = U * (Dᴴ * D) * Uᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by rw [hD_herm, hDD]
    _ = A := by
      have hspec := hA.isHermitian.spectral_theorem
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc,
        Matrix.star_eq_conjTranspose] using hspec.symm

private lemma eq_zero_of_posSemidef_of_trace_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (htr : A.trace = 0) : A = 0 := by
  obtain ⟨B, hBB⟩ := exists_conjTranspose_mul_self_of_posSemidef hA
  have hsum : ∑ i : ι, ∑ k : ι, ‖B k i‖ ^ 2 = 0 := by
    have htr_re : (∑ i : ι, A i i).re = 0 := by
      have : ∑ i : ι, A i i = 0 := by simpa [Matrix.trace, Matrix.diag] using htr
      simp [this]
    rw [← htr_re, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hBB, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul']
    norm_cast
  have hB0 : B = 0 := by
    ext k i
    have hi : ∑ k' : ι, ‖B k' i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        Finset.sum_nonneg fun l _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
    have hki : ‖B k i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg _).mp hi k (Finset.mem_univ k)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hki)
  rw [← hBB, hB0, Matrix.mul_zero]

private lemma isChannel_of_fintype_kraus {K ι κ : Type*} [Fintype K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] (E : K → Matrix κ ι ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (Φ : QAlgorithms.Superop ι κ) (hΦ : ∀ X, Φ X = QAlgorithms.krausApply E X) :
    QAlgorithms.IsChannel Φ := by
  let e := (Fintype.equivFin K).symm
  refine ⟨Fintype.card K, fun j => E (e j), ?_, ?_⟩
  · unfold QAlgorithms.IsKrausFamily at hE ⊢
    simpa [e] using (Equiv.sum_comp e (fun k => (E k)ᴴ * E k)).trans hE
  · intro X
    rw [hΦ X]
    unfold QAlgorithms.krausApply
    exact (Equiv.sum_comp e (fun k => E k * X * (E k)ᴴ)).symm

private lemma measurePrepare_term_kraus {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {P : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}
    (hP : P.PosSemidef) (hσ : QAlgorithms.IsDensityMatrix σ) :
    ∃ E : ι × κ → Matrix κ ι ℂ,
      (∑ p : ι × κ, (E p)ᴴ * E p = P) ∧
      (∀ X : Matrix ι ι ℂ, ∑ p : ι × κ, E p * X * (E p)ᴴ = (P * X).trace • σ) := by
  obtain ⟨A, hAA⟩ := exists_conjTranspose_mul_self_of_posSemidef hP
  obtain ⟨B₀, hB₀⟩ := exists_conjTranspose_mul_self_of_posSemidef hσ.1
  let B : Matrix κ κ ℂ := B₀ᴴ
  have hBB : B * Bᴴ = σ := by simp [B, hB₀]
  refine ⟨fun p => Matrix.of fun y x => B y p.2 * A p.1 x, ?_, ?_⟩
  · ext x x'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    have hfactor : ∀ a : ι,
        ∑ b : κ, ∑ y : κ, star (B y b * A a x) * (B y b * A a x') =
        (∑ b : κ, ∑ y : κ, Bᴴ b y * B y b) * (Aᴴ x a * A a x') := by
      intro a
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [star_mul', Matrix.conjTranspose_apply]
      ring
    simp_rw [hfactor, ← Finset.mul_sum]
    have hBtr : ∑ b : κ, ∑ y : κ, Bᴴ b y * B y b = 1 := by
      have : ∑ b : κ, ∑ y : κ, Bᴴ b y * B y b = (Bᴴ * B).trace := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [this, Matrix.trace_mul_comm, hBB, hσ.2]
    have hAentry : ∑ a : ι, Aᴴ x a * A a x' = P x x' := by
      have : ∑ a : ι, Aᴴ x a * A a x' = (Aᴴ * A) x x' := by
        simp [Matrix.mul_apply]
      rw [this, hAA]
    rw [hBtr, one_mul, hAentry]
  · intro X
    ext y y'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    have h1 : ∀ a : ι, ∀ b : κ,
        ∑ x' : ι, (∑ x : ι, B y b * A a x * X x x') * star (B y' b * A a x') =
        (B y b * Bᴴ b y') * (∑ x' : ι, ∑ x : ι, A a x * X x x' * Aᴴ x' a) := by
      intro a b
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [star_mul', Matrix.conjTranspose_apply]
      ring
    simp_rw [h1]
    have h2 : ∑ a : ι, ∑ b : κ,
        (B y b * Bᴴ b y') * (∑ x' : ι, ∑ x : ι, A a x * X x x' * Aᴴ x' a) =
        (∑ b : κ, B y b * Bᴴ b y') *
        (∑ a : ι, ∑ x' : ι, ∑ x : ι, A a x * X x x' * Aᴴ x' a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
    rw [h2, mul_comm]
    have hBentry : ∑ b : κ, B y b * Bᴴ b y' = σ y y' := by
      have : ∑ b : κ, B y b * Bᴴ b y' = (B * Bᴴ) y y' := by simp [Matrix.mul_apply]
      rw [this, hBB]
    have hAtr : ∑ a : ι, ∑ x' : ι, ∑ x : ι, A a x * X x x' * Aᴴ x' a = (P * X).trace := by
      have h3 : ∑ a : ι, ∑ x' : ι, ∑ x : ι, A a x * X x x' * Aᴴ x' a = (A * X * Aᴴ).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
      rw [h3, Matrix.trace_mul_cycle A X Aᴴ, hAA]
    rw [hBentry, hAtr]

private lemma isChannel_measurePrepare {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (P₁ P₂ : Matrix ι ι ℂ) (σ₁ σ₂ : Matrix κ κ ℂ)
    (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef) (hPsum : P₁ + P₂ = 1)
    (hσ₁ : QAlgorithms.IsDensityMatrix σ₁) (hσ₂ : QAlgorithms.IsDensityMatrix σ₂) :
    QAlgorithms.IsChannel (fun X => (P₁ * X).trace • σ₁ + (P₂ * X).trace • σ₂) := by
  obtain ⟨E₁, hE₁k, hE₁a⟩ := measurePrepare_term_kraus hP₁ hσ₁
  obtain ⟨E₂, hE₂k, hE₂a⟩ := measurePrepare_term_kraus hP₂ hσ₂
  let E : (ι × κ) ⊕ (ι × κ) → Matrix κ ι ℂ := Sum.elim E₁ E₂
  refine isChannel_of_fintype_kraus E ?_ _ ?_
  · unfold QAlgorithms.IsKrausFamily
    rw [Fintype.sum_sum_type]
    simp only [E, Sum.elim_inl, Sum.elim_inr, hE₁k, hE₂k, hPsum]
  · intro X
    unfold QAlgorithms.krausApply
    rw [Fintype.sum_sum_type]
    simp only [E, Sum.elim_inl, Sum.elim_inr, hE₁a, hE₂a]

private lemma dephase_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    (dephase X).trace = X.trace := by
  simp [Matrix.trace, Matrix.diag, dephase]

private lemma dephase_smul {ι : Type*} [DecidableEq ι] (c : ℂ) (X : Matrix ι ι ℂ) :
    dephase (c • X) = c • dephase X := by
  ext i j
  by_cases h : i = j
  · subst h; simp [dephase]
  · simp [dephase, h]

private lemma dephase_add {ι : Type*} [DecidableEq ι] (X Y : Matrix ι ι ℂ) :
    dephase (X + Y) = dephase X + dephase Y := by
  ext i j
  by_cases h : i = j
  · subst h; simp [dephase]
  · simp [dephase, h]

private lemma dephase_sub {ι : Type*} [DecidableEq ι] (X Y : Matrix ι ι ℂ) :
    dephase (X - Y) = dephase X - dephase Y := by
  ext i j
  by_cases h : i = j
  · subst h; simp [dephase]
  · simp [dephase, h]

private lemma dephase_dephase {ι : Type*} [DecidableEq ι] (X : Matrix ι ι ℂ) :
    dephase (dephase X) = dephase X := by
  ext i j
  by_cases h : i = j
  · subst h; simp [dephase]
  · simp [dephase, h]

private lemma trace_maxCoh_mul_dephase {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    (maxCoh d * dephase X).trace = (d : ℂ)⁻¹ * X.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dephase, Matrix.diagonal_apply,
    mul_ite, mul_zero, maxCoh_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq']
  simp

theorem solution (d d' : ℕ) (ρ : Matrix (Fin d') (Fin d') ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (∃ Λ : QAlgorithms.Superop (Fin d) (Fin d'), IsDIO Λ ∧ Λ (maxCoh d) = ρ) ↔
      ((d : ℂ) • dephase ρ - ρ).PosSemidef := by
  by_cases hd0 : d = 0
  · subst hd0
    constructor
    · rintro ⟨Λ, ⟨⟨m, E, _, hΛ⟩, _⟩, hmap⟩
      have h0 : maxCoh 0 = 0 := Subsingleton.elim _ _
      rw [h0, hΛ, krausApply_zero] at hmap
      have htr : ρ.trace = 0 := by rw [← hmap, Matrix.trace_zero]
      rw [hρ.2] at htr
      exact (one_ne_zero htr).elim
    · intro hpsd
      simp only [Nat.cast_zero, zero_smul, zero_sub] at hpsd
      have hρ0 : ρ = 0 := by
        have hdiag : ∀ i : Fin d', ρ i i = 0 := by
          intro i
          have h1 : 0 ≤ ρ i i := hρ.1.diag_nonneg
          have h2 : 0 ≤ (-ρ) i i := hpsd.diag_nonneg
          simp only [Matrix.neg_apply] at h2
          exact le_antisymm (by simpa using neg_nonneg.mp h2) h1
        exact eq_zero_of_posSemidef_of_trace_eq_zero hρ.1
          (by simp [Matrix.trace, Matrix.diag, hdiag])
      have htr : ρ.trace = 0 := by rw [hρ0, Matrix.trace_zero]
      rw [hρ.2] at htr
      exact (one_ne_zero htr).elim
  · constructor
    · rintro ⟨Λ, ⟨⟨m, E, _, hΛ⟩, hDIO⟩, hmap⟩
      have hsub : (d : ℂ) • dephase (maxCoh d) - maxCoh d = 1 - maxCoh d := by
        rw [dephase_maxCoh, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd0), one_smul]
      have hpos : (Λ ((d : ℂ) • dephase (maxCoh d) - maxCoh d)).PosSemidef := by
        rw [hsub, hΛ]
        exact krausApply_posSemidef E (one_sub_maxCoh_posSemidef hd0)
      have hlin : Λ ((d : ℂ) • dephase (maxCoh d) - maxCoh d) = (d : ℂ) • dephase ρ - ρ := by
        rw [hΛ, krausApply_sub, krausApply_smul, ← hΛ, ← hΛ, hDIO, hmap]
      rwa [hlin] at hpos
    · intro hpsd
      by_cases hd1 : d = 1
      · subst hd1
        simp only [Nat.cast_one, one_smul] at hpsd
        have htr0 : (dephase ρ - ρ).trace = 0 := by
          rw [Matrix.trace_sub, dephase_trace, sub_self]
        have hdeph : dephase ρ = ρ := sub_eq_zero.mp (eq_zero_of_posSemidef_of_trace_eq_zero hpsd htr0)
        refine ⟨fun X => X.trace • ρ, ⟨?_, ?_⟩, ?_⟩
        · have hch := isChannel_measurePrepare (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 ρ ρ
            Matrix.PosSemidef.one Matrix.PosSemidef.zero (add_zero 1) hρ hρ
          have heq : (fun X : Matrix (Fin 1) (Fin 1) ℂ => (1 * X).trace • ρ + (0 * X).trace • ρ) =
              (fun X => X.trace • ρ) := by
            funext X; simp
          rwa [heq] at hch
        · intro X
          dsimp only
          rw [dephase_trace, dephase_smul, hdeph]
        · dsimp only
          have htr1 : (maxCoh 1).trace = 1 := by
            simp [Matrix.trace, Matrix.diag, maxCoh_apply]
          rw [htr1, one_smul]
      · have hd2 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
        have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.mpr hd2
        have hdm1_ne : ((d : ℂ) - 1) ≠ 0 := by
          have : ((d : ℝ) - 1 : ℝ) ≠ 0 := hdm1_pos.ne'
          exact_mod_cast this
        let c : ℂ := ((d : ℂ) - 1)⁻¹
        have hc_real : c = (((d : ℝ) - 1)⁻¹ : ℝ) := by push_cast; rfl
        let B : Matrix (Fin d') (Fin d') ℂ := c • ((d : ℂ) • dephase ρ - ρ)
        have hB_dm : QAlgorithms.IsDensityMatrix B := by
          refine ⟨?_, ?_⟩
          · have hnn : (0 : ℂ) ≤ c := by
              rw [hc_real, ← Complex.ofReal_zero, Complex.real_le_real]
              exact inv_nonneg.mpr hdm1_pos.le
            exact hpsd.smul hnn
          · simp only [B, Matrix.trace_smul, Matrix.trace_sub, dephase_trace, hρ.2,
              smul_eq_mul, mul_one, c]
            exact inv_mul_cancel₀ hdm1_ne
        have hB_deph : dephase B = dephase ρ := by
          simp only [B, dephase_smul, dephase_sub, dephase_dephase]
          have hsub : (d : ℂ) • dephase ρ - dephase ρ = ((d : ℂ) - 1) • dephase ρ := by
            rw [sub_smul, one_smul]
          rw [hsub, smul_smul, inv_mul_cancel₀ hdm1_ne, one_smul]
        let Λ : QAlgorithms.Superop (Fin d) (Fin d') :=
          fun X => (maxCoh d * X).trace • ρ + ((1 - maxCoh d) * X).trace • B
        refine ⟨Λ, ⟨?_, ?_⟩, ?_⟩
        · exact isChannel_measurePrepare (maxCoh d) (1 - maxCoh d) ρ B
            (proj_posSemidef _) (one_sub_maxCoh_posSemidef hd0) (add_sub_cancel _ _) hρ hB_dm
        · intro X
          simp only [Λ, dephase_add, dephase_smul, hB_deph]
          have htr_lhs1 : (maxCoh d * dephase X).trace = (d : ℂ)⁻¹ * X.trace :=
            trace_maxCoh_mul_dephase X
          have htr_lhs2 : ((1 - maxCoh d) * dephase X).trace =
              (1 - (d : ℂ)⁻¹) * X.trace := by
            rw [sub_mul, one_mul, Matrix.trace_sub, dephase_trace, htr_lhs1]
            ring
          have htr_rhs : (maxCoh d * X).trace • dephase ρ +
              ((1 - maxCoh d) * X).trace • dephase ρ = X.trace • dephase ρ := by
            rw [← add_smul, ← Matrix.trace_add, ← add_mul, add_sub_cancel, one_mul]
          rw [htr_rhs, htr_lhs1, htr_lhs2]
          simp only [B, smul_smul]
          have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
          have hcoeff : (1 - (d : ℂ)⁻¹) * X.trace * c = (d : ℂ)⁻¹ * X.trace := by
            simp only [c]
            field_simp [hd_ne, hdm1_ne]
          rw [hcoeff, smul_sub, smul_smul]
          have hmul : (d : ℂ)⁻¹ * X.trace * (d : ℂ) = X.trace := by
            field_simp [hd_ne]
          rw [hmul]
          abel
        · simp only [Λ, maxCoh_mul_maxCoh hd0, sub_mul, one_mul, sub_self, Matrix.trace_zero,
            zero_smul, add_zero]
          have htr_mc : (maxCoh d).trace = 1 := by
            simp only [Matrix.trace, Matrix.diag, maxCoh_apply, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd0)
          rw [htr_mc, one_smul]
