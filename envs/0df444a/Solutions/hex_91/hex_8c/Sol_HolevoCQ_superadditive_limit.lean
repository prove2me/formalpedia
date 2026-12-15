-- Prove2me | solution 1 for HolevoCQ.superadditive_limit
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T18:23:13.192763+00:00
-- url     : https://prove2.me/submissions/09b3b5bf-09a1-475a-940a-708c0eb9ae34

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_a0.hex_8e.Def_HolevoCQ_blockCap
import Definitions.hex_f2.hex_fa.Def_HolevoCQ_capacity
import Theorems.hex_a4.hex_19.Thm_HolevoCQ_capacity_le_entropy_bound

open Filter Topology QAlgorithms HolevoCQ
open scoped Matrix ComplexOrder Kronecker

private lemma mutualInfoBits_le_card_div_log2 {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → ℝ) (hP0 : ∀ p, 0 ≤ P p) :
    mutualInfoBits P ≤ (Fintype.card α : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold mutualInfoBits
  calc ∑ a, ∑ b, P (a, b) * Real.logb 2 (P (a, b) / ((∑ b', P (a, b')) * (∑ a', P (a', b))))
      ≤ ∑ a : α, (1 / Real.log 2) := by
        refine Finset.sum_le_sum fun a _ => ?_
        set pX : ℝ := ∑ b', P (a, b')
        have hpX0 : 0 ≤ pX := Finset.sum_nonneg fun b' _ => hP0 (a, b')
        have hstep : ∑ b, P (a, b) * Real.logb 2 (P (a, b) / (pX * ∑ a', P (a', b))) ≤
            ∑ b, -(P (a, b) * Real.logb 2 pX) := by
          refine Finset.sum_le_sum fun b _ => ?_
          by_cases h0 : P (a, b) = 0
          · simp [h0]
          · have hp : 0 < P (a, b) := lt_of_le_of_ne (hP0 (a, b)) (Ne.symm h0)
            have hpX : 0 < pX := lt_of_lt_of_le hp
              (Finset.single_le_sum (fun b' _ => hP0 (a, b')) (Finset.mem_univ b))
            have hpY : 0 < ∑ a', P (a', b) := lt_of_lt_of_le hp
              (Finset.single_le_sum (fun a' _ => hP0 (a', b)) (Finset.mem_univ a))
            have hle : P (a, b) ≤ ∑ a', P (a', b) :=
              Finset.single_le_sum (fun a' _ => hP0 (a', b)) (Finset.mem_univ a)
            have hdiv : P (a, b) / (pX * ∑ a', P (a', b)) ≤ pX⁻¹ := by
              rw [div_le_iff₀ (mul_pos hpX hpY)]
              calc P (a, b) ≤ ∑ a', P (a', b) := hle
                _ = pX⁻¹ * (pX * ∑ a', P (a', b)) := by field_simp [hpX.ne']
            have hlog : Real.logb 2 (P (a, b) / (pX * ∑ a', P (a', b))) ≤ -Real.logb 2 pX := by
              calc Real.logb 2 (P (a, b) / (pX * ∑ a', P (a', b)))
                  ≤ Real.logb 2 pX⁻¹ :=
                    Real.logb_le_logb_of_le (by norm_num)
                      (div_pos hp (mul_pos hpX hpY)) hdiv
                _ = -Real.logb 2 pX := by rw [Real.logb_inv]
            nlinarith [mul_le_mul_of_nonneg_left hlog hp.le]
        calc ∑ b, P (a, b) * Real.logb 2 (P (a, b) / (pX * ∑ a', P (a', b)))
            ≤ ∑ b, -(P (a, b) * Real.logb 2 pX) := hstep
          _ = -(pX * Real.logb 2 pX) := by
              rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
          _ ≤ 1 / Real.log 2 := by
              rw [Real.logb, ← mul_div_assoc, ← neg_div]
              refine div_le_div_of_nonneg_right ?_ hlog2.le
              by_cases hz : pX = 0
              · simp [hz]
              · have hpXpos : 0 < pX := lt_of_le_of_ne hpX0 (Ne.symm hz)
                have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpXpos)
                rw [Real.log_inv] at hinv
                have hmul := mul_le_mul_of_nonneg_left hinv hpX0
                rw [mul_sub, mul_inv_cancel₀ hz, mul_one] at hmul
                linarith
    _ = (Fintype.card α : ℝ) / Real.log 2 := by
        simp [div_eq_mul_inv]

private lemma posSemidef_wordState {A D : Type} [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, (S i).PosSemidef) (n : ℕ) (u : Fin n → A) :
    (wordState S n u).PosSemidef := by
  induction n with
  | zero =>
    have h1 : wordState S 0 u = 1 := by
      ext a b
      have hab : a = b := Subsingleton.elim a b
      subst hab
      simp [wordState]
    rw [h1]
    exact Matrix.PosSemidef.one
  | succ n ih =>
    let e : (Fin (n + 1) → D) ≃ D × (Fin n → D) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨x, f⟩ => by ext <;> rfl }
    have hkron : (S (u 0) ⊗ₖ wordState S n (fun i => u i.succ)).PosSemidef :=
      (hS (u 0)).kronecker (ih (fun i => u i.succ))
    have hEq : wordState S (n + 1) u =
        (S (u 0) ⊗ₖ wordState S n (fun i => u i.succ)).submatrix e e := by
      ext a b
      simp [wordState, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e, Fin.prod_univ_succ]
    rw [hEq]
    exact hkron.submatrix e

private lemma trace_wordState {A D : Type} [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, (S i).trace = 1) (n : ℕ) (u : Fin n → A) :
    (wordState S n u).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, wordState, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun l d => S (u l) d d)]
  simp [Matrix.trace] at hS
  simp [hS]

private lemma trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M ρ : Matrix ι ι ℂ} (hM : M.PosSemidef) (hρ : ρ.PosSemidef) :
    (0 : ℂ) ≤ (M * ρ).trace := by
  have hMh : M.IsHermitian := hM.isHermitian
  set U : Matrix ι ι ℂ := (hMh.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hMh.eigenvectorUnitary
  set S : Matrix ι ι ℂ :=
    U * Matrix.diagonal (fun i => (Real.sqrt (hMh.eigenvalues i) : ℂ)) * Uᴴ
  have hsq : S * S = M := by
    have hMspec : M = U * Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
        hMh.spectral_theorem
    rw [hMspec]
    calc U * Matrix.diagonal (fun i => (Real.sqrt (hMh.eigenvalues i) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (Real.sqrt (hMh.eigenvalues i) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (Real.sqrt (hMh.eigenvalues i) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (Real.sqrt (hMh.eigenvalues i) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (hMh.eigenvalues i) : ℂ)) *
            Matrix.diagonal (fun i => (Real.sqrt (hMh.eigenvalues i) : ℂ))) * Uᴴ := by
          rw [hUhU, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          apply congrArg Matrix.diagonal
          ext i
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hM.eigenvalues_nonneg i)]
  have hsh : Sᴴ = S := by
    simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Pi.star_def, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_assoc]
  have htr : (M * ρ).trace = (S * ρ * Sᴴ).trace := by
    rw [← hsq, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp [hsh]
  rw [htr]
  exact (hρ.mul_mul_conjTranspose_same S).trace_nonneg

private lemma effectProb_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M ρ : Matrix ι ι ℂ} (hM : M.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ effectProb M ρ := by
  unfold effectProb
  exact (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef hM hρ)).1

private lemma effectProb_im_zero_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M ρ : Matrix ι ι ℂ} (hM : M.PosSemidef) (hρ : ρ.PosSemidef) :
    (M * ρ).trace.im = 0 := by
  exact (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef hM hρ)).2.symm

private lemma blockCap_set_nonempty {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype D] [DecidableEq D] (S : A → Matrix D D ℂ) (n : ℕ) :
    ({v : ℝ | ∃ π ∈ stdSimplex ℝ (Fin n → A), ∃ m : ℕ,
      ∃ X : Fin m → Matrix (Fin n → D) (Fin n → D) ℂ, IsPOVM X ∧
        v = shannonInfo (wordState S n) π X}).Nonempty := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let u₀ : Fin n → A := fun _ => a₀
  let π₀ : (Fin n → A) → ℝ := fun u => if u = u₀ then 1 else 0
  have hπ₀ : π₀ ∈ stdSimplex ℝ (Fin n → A) := by
    refine ⟨fun u => by simp only [π₀]; split_ifs <;> norm_num, ?_⟩
    simp [π₀]
  let X₀ : Fin 1 → Matrix (Fin n → D) (Fin n → D) ℂ := fun _ => 1
  have hX₀ : IsPOVM X₀ := ⟨fun _ => Matrix.PosSemidef.one, by simp [X₀]⟩
  exact ⟨shannonInfo (wordState S n) π₀ X₀, π₀, hπ₀, 1, X₀, hX₀, rfl⟩

private lemma blockCap_set_bddAbove {A D : Type} [Fintype A] [DecidableEq A]
    [Fintype D] [DecidableEq D] (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i)) (n : ℕ) :
    BddAbove {v : ℝ | ∃ π ∈ stdSimplex ℝ (Fin n → A), ∃ m : ℕ,
      ∃ X : Fin m → Matrix (Fin n → D) (Fin n → D) ℂ, IsPOVM X ∧
        v = shannonInfo (wordState S n) π X} := by
  refine ⟨(Fintype.card (Fin n → A) : ℝ) / Real.log 2, ?_⟩
  rintro _ ⟨π, hπ, m, X, hX, rfl⟩
  unfold shannonInfo
  refine mutualInfoBits_le_card_div_log2 _ fun p => ?_
  exact mul_nonneg (hπ.1 p.1)
    (effectProb_nonneg_of_posSemidef (hX.1 p.2) (posSemidef_wordState S (fun i => (hS i).1) n p.1))

private lemma mutualInfoBits_prod {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype β₁] [Fintype β₂]
    (P₁ : α₁ × β₁ → ℝ) (P₂ : α₂ × β₂ → ℝ)
    (hP₁0 : ∀ p, 0 ≤ P₁ p) (hP₂0 : ∀ p, 0 ≤ P₂ p)
    (hP₁1 : ∑ p, P₁ p = 1) (hP₂1 : ∑ p, P₂ p = 1) :
    mutualInfoBits (fun p : (α₁ × α₂) × (β₁ × β₂) => P₁ (p.1.1, p.2.1) * P₂ (p.1.2, p.2.2)) =
      mutualInfoBits P₁ + mutualInfoBits P₂ := by
  unfold mutualInfoBits
  simp only [Fintype.sum_prod_type] at hP₁1 hP₂1 ⊢
  have hmargX : ∀ a₁ a₂,
      (∑ b₁, ∑ b₂, P₁ (a₁, b₁) * P₂ (a₂, b₂)) = (∑ b₁, P₁ (a₁, b₁)) * (∑ b₂, P₂ (a₂, b₂)) := by
    intro a₁ a₂
    rw [Finset.sum_mul_sum]
  have hmargY : ∀ b₁ b₂,
      (∑ a₁, ∑ a₂, P₁ (a₁, b₁) * P₂ (a₂, b₂)) = (∑ a₁, P₁ (a₁, b₁)) * (∑ a₂, P₂ (a₂, b₂)) := by
    intro b₁ b₂
    rw [Finset.sum_mul_sum]
  simp_rw [hmargX, hmargY]
  have hterm : ∀ a₁ a₂ b₁ b₂,
      P₁ (a₁, b₁) * P₂ (a₂, b₂) *
        Real.logb 2 ((P₁ (a₁, b₁) * P₂ (a₂, b₂)) /
          (((∑ b₁', P₁ (a₁, b₁')) * ∑ b₂', P₂ (a₂, b₂')) *
           ((∑ a₁', P₁ (a₁', b₁)) * ∑ a₂', P₂ (a₂', b₂)))) =
      (P₁ (a₁, b₁) * Real.logb 2 (P₁ (a₁, b₁) / ((∑ b₁', P₁ (a₁, b₁')) * ∑ a₁', P₁ (a₁', b₁)))) *
        P₂ (a₂, b₂) +
      P₁ (a₁, b₁) *
        (P₂ (a₂, b₂) * Real.logb 2 (P₂ (a₂, b₂) / ((∑ b₂', P₂ (a₂, b₂')) * ∑ a₂', P₂ (a₂', b₂)))) := by
    intro a₁ a₂ b₁ b₂
    by_cases h1 : P₁ (a₁, b₁) = 0
    · simp [h1]
    by_cases h2 : P₂ (a₂, b₂) = 0
    · simp [h2]
    have hp1 : 0 < P₁ (a₁, b₁) := lt_of_le_of_ne (hP₁0 _) (Ne.symm h1)
    have hp2 : 0 < P₂ (a₂, b₂) := lt_of_le_of_ne (hP₂0 _) (Ne.symm h2)
    have hX1 : 0 < ∑ b₁', P₁ (a₁, b₁') := lt_of_lt_of_le hp1
      (Finset.single_le_sum (fun b _ => hP₁0 (a₁, b)) (Finset.mem_univ b₁))
    have hY1 : 0 < ∑ a₁', P₁ (a₁', b₁) := lt_of_lt_of_le hp1
      (Finset.single_le_sum (fun a _ => hP₁0 (a, b₁)) (Finset.mem_univ a₁))
    have hX2 : 0 < ∑ b₂', P₂ (a₂, b₂') := lt_of_lt_of_le hp2
      (Finset.single_le_sum (fun b _ => hP₂0 (a₂, b)) (Finset.mem_univ b₂))
    have hY2 : 0 < ∑ a₂', P₂ (a₂', b₂) := lt_of_lt_of_le hp2
      (Finset.single_le_sum (fun a _ => hP₂0 (a, b₂)) (Finset.mem_univ a₂))
    have hq1 : 0 < P₁ (a₁, b₁) / ((∑ b₁', P₁ (a₁, b₁')) * ∑ a₁', P₁ (a₁', b₁)) :=
      div_pos hp1 (mul_pos hX1 hY1)
    have hq2 : 0 < P₂ (a₂, b₂) / ((∑ b₂', P₂ (a₂, b₂')) * ∑ a₂', P₂ (a₂', b₂)) :=
      div_pos hp2 (mul_pos hX2 hY2)
    have hratio : (P₁ (a₁, b₁) * P₂ (a₂, b₂)) /
        (((∑ b₁', P₁ (a₁, b₁')) * ∑ b₂', P₂ (a₂, b₂')) *
         ((∑ a₁', P₁ (a₁', b₁)) * ∑ a₂', P₂ (a₂', b₂))) =
        (P₁ (a₁, b₁) / ((∑ b₁', P₁ (a₁, b₁')) * ∑ a₁', P₁ (a₁', b₁))) *
        (P₂ (a₂, b₂) / ((∑ b₂', P₂ (a₂, b₂')) * ∑ a₂', P₂ (a₂', b₂))) := by
      field_simp [hX1.ne', hY1.ne', hX2.ne', hY2.ne']
    rw [hratio, Real.logb_mul hq1.ne' hq2.ne']
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · calc ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂,
          (P₁ (a₁, b₁) * Real.logb 2 (P₁ (a₁, b₁) / ((∑ b₁', P₁ (a₁, b₁')) * ∑ a₁', P₁ (a₁', b₁)))) *
            P₂ (a₂, b₂)
        = (∑ a₁, ∑ b₁, P₁ (a₁, b₁) *
            Real.logb 2 (P₁ (a₁, b₁) / ((∑ b₁', P₁ (a₁, b₁')) * ∑ a₁', P₁ (a₁', b₁)))) *
          (∑ a₂, ∑ b₂, P₂ (a₂, b₂)) := by
            simp_rw [← Finset.mul_sum]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul]
      _ = ∑ a₁, ∑ b₁, P₁ (a₁, b₁) *
            Real.logb 2 (P₁ (a₁, b₁) / ((∑ b₁', P₁ (a₁, b₁')) * ∑ a₁', P₁ (a₁', b₁))) := by
            rw [hP₂1, mul_one]
  · calc ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂,
          P₁ (a₁, b₁) *
            (P₂ (a₂, b₂) * Real.logb 2 (P₂ (a₂, b₂) / ((∑ b₂', P₂ (a₂, b₂')) * ∑ a₂', P₂ (a₂', b₂))))
        = (∑ a₁, ∑ b₁, P₁ (a₁, b₁)) *
          (∑ a₂, ∑ b₂, P₂ (a₂, b₂) *
            Real.logb 2 (P₂ (a₂, b₂) / ((∑ b₂', P₂ (a₂, b₂')) * ∑ a₂', P₂ (a₂', b₂)))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
            rw [Finset.sum_mul]
      _ = ∑ a₂, ∑ b₂, P₂ (a₂, b₂) *
            Real.logb 2 (P₂ (a₂, b₂) / ((∑ b₂', P₂ (a₂, b₂')) * ∑ a₂', P₂ (a₂', b₂))) := by
            rw [hP₁1, one_mul]

private lemma mutualInfoBits_equiv {α α' β β' : Type*} [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] (eα : α ≃ α') (eβ : β ≃ β') (P : α' × β' → ℝ) :
    mutualInfoBits (fun p : α × β => P (eα p.1, eβ p.2)) = mutualInfoBits P := by
  unfold mutualInfoBits
  rw [← Equiv.sum_comp eα]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp eβ]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : (∑ b', P (eα a, eβ b')) = ∑ b', P (eα a, b') := Equiv.sum_comp eβ (fun b' => P (eα a, b'))
  have h2 : (∑ a', P (eα a', eβ b)) = ∑ a', P (a', eβ b) := Equiv.sum_comp eα (fun a' => P (a', eβ b))
  rw [h1, h2]

private def splitFinEquiv (n m : ℕ) (α : Type) :
    (Fin (n + m) → α) ≃ (Fin n → α) × (Fin m → α) where
  toFun f := (fun i => f (Fin.castAdd m i), fun j => f (Fin.natAdd n j))
  invFun p := Fin.append p.1 p.2
  left_inv f := by
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    exact Prod.ext (funext fun i => by simp [Fin.append_left]) (funext fun j => by simp [Fin.append_right])

private lemma blockCap_superadditive {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype D] [DecidableEq D] (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i))
    (n m : ℕ) :
    blockCap S n + blockCap S m ≤ blockCap S (n + m) := by
  have hpair : ∀ π₁ ∈ stdSimplex ℝ (Fin n → A), ∀ k₁ : ℕ,
      ∀ X₁ : Fin k₁ → Matrix (Fin n → D) (Fin n → D) ℂ, IsPOVM X₁ →
      ∀ π₂ ∈ stdSimplex ℝ (Fin m → A), ∀ k₂ : ℕ,
      ∀ X₂ : Fin k₂ → Matrix (Fin m → D) (Fin m → D) ℂ, IsPOVM X₂ →
      shannonInfo (wordState S n) π₁ X₁ + shannonInfo (wordState S m) π₂ X₂ ≤
        blockCap S (n + m) := by
    intro π₁ hπ₁ k₁ X₁ hX₁ π₂ hπ₂ k₂ X₂ hX₂
    let eA := splitFinEquiv n m A
    let eD := splitFinEquiv n m D
    let eK : Fin k₁ × Fin k₂ ≃ Fin (k₁ * k₂) := finProdFinEquiv
    let π : (Fin (n + m) → A) → ℝ := fun w => π₁ (eA w).1 * π₂ (eA w).2
    have hπ : π ∈ stdSimplex ℝ (Fin (n + m) → A) := by
      refine ⟨fun w => mul_nonneg (hπ₁.1 _) (hπ₂.1 _), ?_⟩
      change ∑ w, π₁ (eA w).1 * π₂ (eA w).2 = 1
      rw [Equiv.sum_comp eA (fun p => π₁ p.1 * π₂ p.2), Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hπ₂.2, mul_one]
      exact hπ₁.2
    let X : Fin (k₁ * k₂) → Matrix (Fin (n + m) → D) (Fin (n + m) → D) ℂ :=
      fun j => (X₁ (eK.symm j).1 ⊗ₖ X₂ (eK.symm j).2).submatrix eD eD
    have hX : IsPOVM X := by
      constructor
      · intro j
        exact ((hX₁.1 _).kronecker (hX₂.1 _)).submatrix eD
      · ext a b
        simp only [Matrix.sum_apply, X, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
        rw [Equiv.sum_comp eK.symm (fun p => X₁ p.1 (eD a).1 (eD b).1 * X₂ p.2 (eD a).2 (eD b).2),
            Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum]
        have h2 : ∑ j₂, X₂ j₂ (eD a).2 (eD b).2 = (1 : Matrix (Fin m → D) (Fin m → D) ℂ) (eD a).2 (eD b).2 := by
          simpa [Matrix.sum_apply] using congr_fun (congr_fun hX₂.2 (eD a).2) (eD b).2
        rw [h2, ← Finset.sum_mul]
        have h1 : ∑ j₁, X₁ j₁ (eD a).1 (eD b).1 = (1 : Matrix (Fin n → D) (Fin n → D) ℂ) (eD a).1 (eD b).1 := by
          simpa [Matrix.sum_apply] using congr_fun (congr_fun hX₁.2 (eD a).1) (eD b).1
        rw [h1]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : eD a ≠ eD b := fun h => hab (eD.injective h)
          simp only [Matrix.one_apply, hab, ↓reduceIte]
          by_cases h1eq : (eD a).1 = (eD b).1
          · have h2ne : (eD a).2 ≠ (eD b).2 := fun h2eq => hne (Prod.ext h1eq h2eq)
            simp [h1eq, h2ne]
          · simp [h1eq]
    have hword : ∀ w : Fin (n + m) → A,
        wordState S (n + m) w =
          (wordState S n (eA w).1 ⊗ₖ wordState S m (eA w).2).submatrix eD eD := by
      intro w
      ext a b
      simp only [wordState, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        eA, eD, splitFinEquiv, Equiv.coe_fn_mk]
      exact Fin.prod_univ_add (fun l => S (w l) (a l) (b l))
    have heff : ∀ w j,
        effectProb (X j) (wordState S (n + m) w) =
          effectProb (X₁ (eK.symm j).1) (wordState S n (eA w).1) *
          effectProb (X₂ (eK.symm j).2) (wordState S m (eA w).2) := by
      intro w j
      have htr : (X j * wordState S (n + m) w).trace =
          (X₁ (eK.symm j).1 * wordState S n (eA w).1).trace *
          (X₂ (eK.symm j).2 * wordState S m (eA w).2).trace := by
        rw [hword w]
        change ((X₁ (eK.symm j).1 ⊗ₖ X₂ (eK.symm j).2).submatrix eD eD *
            (wordState S n (eA w).1 ⊗ₖ wordState S m (eA w).2).submatrix eD eD).trace = _
        have hmul_sub : ((X₁ (eK.symm j).1 ⊗ₖ X₂ (eK.symm j).2).submatrix eD eD *
            (wordState S n (eA w).1 ⊗ₖ wordState S m (eA w).2).submatrix eD eD) =
            ((X₁ (eK.symm j).1 ⊗ₖ X₂ (eK.symm j).2) *
             (wordState S n (eA w).1 ⊗ₖ wordState S m (eA w).2)).submatrix eD eD := by
          ext a b
          simp only [Matrix.mul_apply, Matrix.submatrix_apply]
          exact Equiv.sum_comp eD (fun x =>
            (X₁ (eK.symm j).1 ⊗ₖ X₂ (eK.symm j).2) (eD a) x *
            (wordState S n (eA w).1 ⊗ₖ wordState S m (eA w).2) x (eD b))
        have htr_sub : ∀ M : Matrix ((Fin n → D) × (Fin m → D)) ((Fin n → D) × (Fin m → D)) ℂ,
            (M.submatrix eD eD).trace = M.trace := fun M => by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
          exact Equiv.sum_comp eD (fun x => M x x)
        rw [hmul_sub, htr_sub, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
      unfold effectProb
      rw [htr, Complex.mul_re]
      have him1 : (X₁ (eK.symm j).1 * wordState S n (eA w).1).trace.im = 0 :=
        effectProb_im_zero_of_posSemidef (hX₁.1 _) (posSemidef_wordState S (fun i => (hS i).1) n _)
      have him2 : (X₂ (eK.symm j).2 * wordState S m (eA w).2).trace.im = 0 :=
        effectProb_im_zero_of_posSemidef (hX₂.1 _) (posSemidef_wordState S (fun i => (hS i).1) m _)
      rw [him1, him2, mul_zero, sub_zero]
    have hsum1 : ∑ p : (Fin n → A) × Fin k₁, π₁ p.1 * effectProb (X₁ p.2) (wordState S n p.1) = 1 := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ u, ∑ j, π₁ u * effectProb (X₁ j) (wordState S n u) = π₁ u := fun u => by
        rw [← Finset.mul_sum]
        have : ∑ j, effectProb (X₁ j) (wordState S n u) = 1 := by
          simp only [effectProb, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
            hX₁.2, Matrix.one_mul, trace_wordState S (fun i => (hS i).2) n u, Complex.one_re]
        rw [this, mul_one]
      simp_rw [hrow]
      exact hπ₁.2
    have hsum2 : ∑ p : (Fin m → A) × Fin k₂, π₂ p.1 * effectProb (X₂ p.2) (wordState S m p.1) = 1 := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ u, ∑ j, π₂ u * effectProb (X₂ j) (wordState S m u) = π₂ u := fun u => by
        rw [← Finset.mul_sum]
        have : ∑ j, effectProb (X₂ j) (wordState S m u) = 1 := by
          simp only [effectProb, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
            hX₂.2, Matrix.one_mul, trace_wordState S (fun i => (hS i).2) m u, Complex.one_re]
        rw [this, mul_one]
      simp_rw [hrow]
      exact hπ₂.2
    have hinfo : shannonInfo (wordState S (n + m)) π X =
        shannonInfo (wordState S n) π₁ X₁ + shannonInfo (wordState S m) π₂ X₂ := by
      unfold shannonInfo
      have hfun : (fun p : (Fin (n + m) → A) × Fin (k₁ * k₂) =>
            π p.1 * effectProb (X p.2) (wordState S (n + m) p.1)) =
          fun p =>
            (π₁ (eA p.1).1 * effectProb (X₁ (eK.symm p.2).1) (wordState S n (eA p.1).1)) *
            (π₂ (eA p.1).2 * effectProb (X₂ (eK.symm p.2).2) (wordState S m (eA p.1).2)) := by
        ext ⟨w, j⟩
        rw [heff w j]
        simp only [π]
        ring
      rw [hfun]
      rw [mutualInfoBits_equiv eA eK.symm
        (fun p : ((Fin n → A) × (Fin m → A)) × (Fin k₁ × Fin k₂) =>
          (π₁ p.1.1 * effectProb (X₁ p.2.1) (wordState S n p.1.1)) *
          (π₂ p.1.2 * effectProb (X₂ p.2.2) (wordState S m p.1.2)))]
      exact mutualInfoBits_prod
        (fun p => π₁ p.1 * effectProb (X₁ p.2) (wordState S n p.1))
        (fun p => π₂ p.1 * effectProb (X₂ p.2) (wordState S m p.1))
        (fun p => mul_nonneg (hπ₁.1 p.1)
          (effectProb_nonneg_of_posSemidef (hX₁.1 p.2) (posSemidef_wordState S (fun i => (hS i).1) n p.1)))
        (fun p => mul_nonneg (hπ₂.1 p.1)
          (effectProb_nonneg_of_posSemidef (hX₂.1 p.2) (posSemidef_wordState S (fun i => (hS i).1) m p.1)))
        hsum1 hsum2
    rw [← hinfo]
    exact le_csSup (blockCap_set_bddAbove S hS (n + m)) ⟨π, hπ, k₁ * k₂, X, hX, rfl⟩
  have h1 : ∀ π₂ ∈ stdSimplex ℝ (Fin m → A), ∀ k₂ : ℕ,
      ∀ X₂ : Fin k₂ → Matrix (Fin m → D) (Fin m → D) ℂ, IsPOVM X₂ →
      blockCap S n ≤ blockCap S (n + m) - shannonInfo (wordState S m) π₂ X₂ := by
    intro π₂ hπ₂ k₂ X₂ hX₂
    change sSup _ ≤ blockCap S (n + m) - shannonInfo (wordState S m) π₂ X₂
    refine csSup_le (blockCap_set_nonempty S n) ?_
    rintro _ ⟨π₁, hπ₁, k₁, X₁, hX₁, rfl⟩
    linarith [hpair π₁ hπ₁ k₁ X₁ hX₁ π₂ hπ₂ k₂ X₂ hX₂]
  have h2 : blockCap S m ≤ blockCap S (n + m) - blockCap S n := by
    change sSup _ ≤ blockCap S (n + m) - blockCap S n
    refine csSup_le (blockCap_set_nonempty S m) ?_
    rintro _ ⟨π₂, hπ₂, k₂, X₂, hX₂, rfl⟩
    linarith [h1 π₂ hπ₂ k₂ X₂ hX₂]
  linarith

theorem solution {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype D]
    [DecidableEq D] (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i)) :
    (∀ n m : ℕ, blockCap S n + blockCap S m ≤ blockCap S (n + m)) ∧
      Tendsto (fun n : ℕ => blockCap S n / n) atTop (𝓝 (capacity S)) := by
  have hsuper : ∀ n m : ℕ, blockCap S n + blockCap S m ≤ blockCap S (n + m) :=
    blockCap_superadditive S hS
  refine ⟨hsuper, ?_⟩
  let f : ℕ → ℝ := fun n => -blockCap S n
  have hf : Subadditive f := fun n m => by
    simp only [f]
    linarith [hsuper n m]
  set M : ℝ := ⨆ π : stdSimplex ℝ A, holevoChi S π
  have hbdd : BddBelow (Set.range fun n : ℕ => f n / n) := by
    refine ⟨min 0 (-M), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [f]
    · have hle := HolevoCQ.capacity_le_entropy_bound S hS n
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hdiv : blockCap S n / (n : ℝ) ≤ M := (div_le_iff₀ hnpos).mpr (by simpa [mul_comm] using hle)
      calc min 0 (-M) ≤ -M := min_le_right _ _
        _ ≤ -(blockCap S n / (n : ℝ)) := by linarith
        _ = f n / (n : ℝ) := by simp [f, neg_div]
  have htend_neg : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 hf.lim) :=
    hf.tendsto_lim hbdd
  have htend : Tendsto (fun n : ℕ => blockCap S n / n) atTop (𝓝 (-hf.lim)) := by
    have h := htend_neg.neg
    simpa only [f, neg_div, neg_neg] using h
  have hcap : capacity S = -hf.lim := htend.limUnder_eq
  rwa [hcap]
