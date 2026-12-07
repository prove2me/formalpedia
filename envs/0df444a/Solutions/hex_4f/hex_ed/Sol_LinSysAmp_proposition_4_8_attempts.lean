-- Prove2me | solution 1 for LinSysAmp.proposition_4_8_attempts
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:48:42.764487+00:00
-- url     : https://prove2.me/submissions/62e67aa3-a3a5-41d7-b924-79c95a64ca00

import Mathlib
import Definitions.hex_8a.hex_bd.Def_LinSysAmp_rankUpdate
import Definitions.hex_23.hex_1f.Def_LinSysAmp_figure3
import Definitions.hex_e8.hex_da.Def_LinSysAmp_MarkovNotions
import Definitions.hex_58.hex_94.Def_LinSysAmp_lineqSuccess

set_option autoImplicit false

open Matrix

namespace LSA

/-- numeric bound: ∏_{i<m} (q^m - q^i) ≥ (9/32) q^{m*m} -/
theorem gl_ratio (q : ℕ) (hq : 2 ≤ q) (m : ℕ) :
    (9 / 32 : ℝ) * (q : ℝ) ^ (m * m) ≤ ∏ i : Fin m, ((q : ℝ) ^ m - (q : ℝ) ^ (i : ℕ)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  -- recurrence
  have hrec : ∀ m : ℕ, ∏ i : Fin (m + 1), ((q : ℝ) ^ (m + 1) - (q : ℝ) ^ (i : ℕ)) =
      ((q : ℝ) ^ (m + 1) - 1) * (q : ℝ) ^ m * ∏ i : Fin m, ((q : ℝ) ^ m - (q : ℝ) ^ (i : ℕ)) := by
    intro m
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    have : ∏ i : Fin m, ((q : ℝ) ^ (m + 1) - (q : ℝ) ^ ((i : ℕ) + 1)) =
        ∏ i : Fin m, ((q : ℝ) * ((q : ℝ) ^ m - (q : ℝ) ^ (i : ℕ))) := by
      apply Finset.prod_congr rfl; intro i _; ring
    rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  -- strengthened claim
  have key : ∀ m : ℕ, 2 ≤ m → ((9 / 32 : ℝ) + (3 / 8) * (1 / 2) ^ m) * (q : ℝ) ^ (m * m) ≤
      ∏ i : Fin m, ((q : ℝ) ^ m - (q : ℝ) ^ (i : ℕ)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · interval_cases m
        · omega
        · -- m+1 = 2
          rw [hrec, hrec, show (0 + 1 : ℕ) = 1 from rfl]
          simp only [Finset.univ_eq_empty, Finset.prod_empty]
          norm_num
          have h1 : (3 / 4 : ℝ) * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 - 1 := by nlinarith
          have h2 : (q : ℝ) / 2 ≤ (q : ℝ) - 1 := by linarith
          have h3 : (3 / 4 : ℝ) * (q : ℝ) ^ 2 * ((q : ℝ) / 2) ≤ ((q : ℝ) ^ 2 - 1) * ((q : ℝ) - 1) :=
            mul_le_mul h1 h2 (by positivity) (by nlinarith)
          nlinarith
      · have ih' := ih hm2
        rw [hrec]
        have hqm : (2 : ℝ) ^ (m + 1) ≤ (q : ℝ) ^ (m + 1) := pow_le_pow_left₀ (by norm_num) hq' _
        have hpos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq0 _
        have h2m : (1 / 2 : ℝ) ^ m ≤ 1 / 4 := by
          calc (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm2
            _ = 1 / 4 := by norm_num
        have h2m0 : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
        -- target: (9/32 + 3/8 (1/2)^(m+1)) q^((m+1)(m+1)) ≤ (q^(m+1) - 1) q^m P
        have hsq : (q : ℝ) ^ ((m + 1) * (m + 1)) = (q : ℝ) ^ (m + 1) * (q : ℝ) ^ m * (q : ℝ) ^ (m * m) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        rw [hsq]
        set P := ∏ i : Fin m, ((q : ℝ) ^ m - (q : ℝ) ^ (i : ℕ))
        set Q := (q : ℝ) ^ (m + 1)
        set R := (q : ℝ) ^ (m * m)
        have hR : 0 < R := pow_pos hq0 _
        have hQ : 2 * (2 : ℝ) ^ m ≤ Q := by rw [pow_succ] at hqm; linarith
        have h2pow : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
        -- (Q - 1) * P ≥ (Q-1) * c_m R and (Q-1) c_m ≥ c_{m+1} Q
        have hQ1 : 0 ≤ Q - 1 := by
          have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
          linarith
        have step1 : (Q - 1) * ((9 / 32 + 3 / 8 * (1 / 2) ^ m) * R) ≤ (Q - 1) * P :=
          mul_le_mul_of_nonneg_left ih' hQ1
        have step2 : (9 / 32 + 3 / 8 * (1 / 2) ^ (m + 1)) * Q ≤
            (Q - 1) * (9 / 32 + 3 / 8 * (1 / 2) ^ m) := by
          rw [pow_succ]
          -- with x = (1/2)^m, Q ≥ 2/x
          set x := (1 / 2 : ℝ) ^ m
          have hQx : 2 ≤ Q * x := by nlinarith
          nlinarith
        calc (9 / 32 + 3 / 8 * (1 / 2) ^ (m + 1)) * (Q * (q : ℝ) ^ m * R)
            = ((9 / 32 + 3 / 8 * (1 / 2) ^ (m + 1)) * Q) * ((q : ℝ) ^ m * R) := by ring
          _ ≤ ((Q - 1) * (9 / 32 + 3 / 8 * (1 / 2) ^ m)) * ((q : ℝ) ^ m * R) :=
            mul_le_mul_of_nonneg_right step2 (by positivity)
          _ = (q : ℝ) ^ m * ((Q - 1) * ((9 / 32 + 3 / 8 * (1 / 2) ^ m) * R)) := by ring
          _ ≤ (q : ℝ) ^ m * ((Q - 1) * P) := mul_le_mul_of_nonneg_left step1 hpos.le
          _ = (Q - 1) * (q : ℝ) ^ m * P := by ring
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · norm_num
    · simp only [Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero, Fin.val_zero,
        pow_zero, pow_one, mul_one]
      linarith
  · have := key m hm
    have : (0 : ℝ) ≤ (3 / 8) * (1 / 2) ^ m * (q : ℝ) ^ (m * m) := by positivity
    nlinarith


section count
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- number of `U` with `1 + A U` invertible -/
noncomputable def good {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) : ℕ :=
  Fintype.card {U : Matrix ι ι F // (1 + A * U).det ≠ 0}

theorem good_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A P Q : Matrix ι ι F)
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) : good (P * A * Q) = good A := by
  unfold good
  apply Fintype.card_congr
  refine
    { toFun := fun U => ⟨Q * U.1 * P, ?_⟩
      invFun := fun U => ⟨Q⁻¹ * U.1 * P⁻¹, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := U.2
    have e : (1 + P * A * Q * U.1).det = (1 + A * (Q * U.1 * P)).det := by
      rw [show P * A * Q * U.1 = P * (A * Q * U.1) by simp only [Matrix.mul_assoc],
        det_one_add_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [← e]; exact h
  · have h := U.2
    have e : (1 + P * A * Q * (Q⁻¹ * U.1 * P⁻¹)).det = (1 + A * U.1).det := by
      rw [show P * A * Q * (Q⁻¹ * U.1 * P⁻¹) = P * (A * U.1 * P⁻¹) by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hQ],
        det_one_add_mul_comm]
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]
    rw [e]; exact h
  · intro U
    apply Subtype.ext
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one,
      Matrix.nonsing_inv_mul_cancel_left _ _ hQ]
  · intro U
    apply Subtype.ext
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.mul_one,
      Matrix.mul_nonsing_inv_cancel_left _ _ hQ]

theorem good_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι F) : good (reindex e e A) = good A := by
  unfold good
  apply Fintype.card_congr
  have key : ∀ U : Matrix ι ι F,
      (1 + reindex e e A * reindex e e U) = reindex e e (1 + A * U) := by
    intro U
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv]
    ext i j
    simp [Matrix.one_apply]
  refine
    { toFun := fun U => ⟨reindex e.symm e.symm U.1, ?_⟩
      invFun := fun U => ⟨reindex e e U.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := U.2
    have := key (reindex e.symm e.symm U.1)
    rw [show reindex e e (reindex e.symm e.symm U.1) = U.1 by simp] at this
    rw [this, det_reindex_self] at h
    exact h
  · have h := U.2
    rw [key, det_reindex_self]; exact h
  · intro U; apply Subtype.ext; simp
  · intro U; apply Subtype.ext; simp


theorem card_det_ne_zero (m : ℕ) :
    Fintype.card {Y : Matrix (Fin m) (Fin m) F // Y.det ≠ 0} =
      ∏ i : Fin m, (Fintype.card F ^ m - Fintype.card F ^ (i : ℕ)) := by
  rw [← Matrix.card_GL_field, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact
    { toFun := fun Y => (Matrix.isUnit_iff_isUnit_det Y.1).mpr (isUnit_iff_ne_zero.mpr Y.2) |>.unit
      invFun := fun u => ⟨u.1, by
        have := (Matrix.isUnit_iff_isUnit_det u.1).mp u.isUnit
        exact isUnit_iff_ne_zero.mp this⟩
      left_inv := fun Y => Subtype.ext rfl
      right_inv := fun u => Units.ext rfl }

theorem card_one_add {S : Type*} [Fintype S] [DecidableEq S] :
    Fintype.card {X : Matrix S S F // (1 + X).det ≠ 0} =
      ∏ i : Fin (Fintype.card S), (Fintype.card F ^ Fintype.card S - Fintype.card F ^ (i : ℕ)) := by
  rw [← card_det_ne_zero]
  apply Fintype.card_congr
  let e := Fintype.equivFin S
  exact
    { toFun := fun X => ⟨reindex e e (1 + X.1), by rw [det_reindex_self]; exact X.2⟩
      invFun := fun Y => ⟨reindex e.symm e.symm Y.1 - 1, by
        rw [add_sub_cancel, det_reindex_self]; exact Y.2⟩
      left_inv := fun X => by apply Subtype.ext; simp
      right_inv := fun Y => by apply Subtype.ext; simp }

theorem good_block {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] :
    good (fromBlocks (1 : Matrix S S F) 0 0 (0 : Matrix T T F)) =
      Fintype.card {X : Matrix S S F // (1 + X).det ≠ 0} *
        Fintype.card (Matrix S T F × Matrix T S F × Matrix T T F) := by
  unfold good
  rw [← Fintype.card_prod]
  apply Fintype.card_congr
  have key : ∀ U : Matrix (S ⊕ T) (S ⊕ T) F,
      (1 + fromBlocks (1 : Matrix S S F) 0 0 (0 : Matrix T T F) * U).det =
        (1 + U.toBlocks₁₁).det := by
    intro U
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks U]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add]
    rw [det_fromBlocks_zero₂₁, det_one, mul_one]
  exact
    { toFun := fun U => (⟨U.1.toBlocks₁₁, by rw [← key]; exact U.2⟩,
        U.1.toBlocks₁₂, U.1.toBlocks₂₁, U.1.toBlocks₂₂)
      invFun := fun p => ⟨fromBlocks p.1.1 p.2.1 p.2.2.1 p.2.2.2, by
        rw [key, toBlocks_fromBlocks₁₁]; exact p.1.2⟩
      left_inv := fun U => by apply Subtype.ext; simp [Matrix.fromBlocks_toBlocks]
      right_inv := fun p => by simp }


theorem card_matrix {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    Fintype.card (Matrix X Y F) = Fintype.card F ^ (Fintype.card X * Fintype.card Y) := by
  have : Fintype.card (Matrix X Y F) = Fintype.card (X → Y → F) := Fintype.card_congr (Equiv.refl _)
  rw [this, Fintype.card_fun, Fintype.card_fun, ← pow_mul, mul_comm]

theorem good_block_ge {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] :
    (9 / 32 : ℝ) * (Fintype.card F : ℝ) ^ ((Fintype.card S + Fintype.card T) *
      (Fintype.card S + Fintype.card T)) ≤
      (good (fromBlocks (1 : Matrix S S F) 0 0 (0 : Matrix T T F)) : ℝ) := by
  rw [good_block, card_one_add]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h := gl_ratio (Fintype.card F) hq (Fintype.card S)
  have hcast : ((∏ i : Fin (Fintype.card S), (Fintype.card F ^ Fintype.card S -
      Fintype.card F ^ (i : ℕ)) : ℕ) : ℝ) =
      ∏ i : Fin (Fintype.card S), ((Fintype.card F : ℝ) ^ Fintype.card S -
        (Fintype.card F : ℝ) ^ (i : ℕ)) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) i.2.le)]
    push_cast; rfl
  have hc2 : (Fintype.card (Matrix S T F × Matrix T S F × Matrix T T F) : ℝ) =
      (Fintype.card F : ℝ) ^ (Fintype.card S * Fintype.card T + Fintype.card T * Fintype.card S +
        Fintype.card T * Fintype.card T) := by
    rw [Fintype.card_prod, Fintype.card_prod, card_matrix (X := S) (Y := T),
      card_matrix (X := T) (Y := S), card_matrix (X := T) (Y := T)]
    push_cast
    rw [pow_add, pow_add]; ring
  rw [Nat.cast_mul, hcast, hc2]
  have hpos : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (Fintype.card S * Fintype.card T +
      Fintype.card T * Fintype.card S + Fintype.card T * Fintype.card T) := by positivity
  calc (9 / 32 : ℝ) * (Fintype.card F : ℝ) ^ ((Fintype.card S + Fintype.card T) *
        (Fintype.card S + Fintype.card T))
      = (9 / 32 * (Fintype.card F : ℝ) ^ (Fintype.card S * Fintype.card S)) *
        (Fintype.card F : ℝ) ^ (Fintype.card S * Fintype.card T + Fintype.card T * Fintype.card S +
          Fintype.card T * Fintype.card T) := by
        rw [mul_assoc, ← pow_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hpos

theorem good_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → F) :
    (9 / 32 : ℝ) * (Fintype.card F : ℝ) ^ (Fintype.card ι * Fintype.card ι) ≤
      (good (diagonal d) : ℝ) := by
  classical
  let d' : ι → F := fun i => if d i = 0 then 1 else d i
  let e : ι → F := fun i => if d i = 0 then 0 else 1
  have hde : diagonal d = diagonal d' * diagonal e * 1 := by
    rw [Matrix.mul_one, diagonal_mul_diagonal]
    congr 1; funext i
    simp only [d', e]
    by_cases h : d i = 0 <;> simp [h]
  have hu : IsUnit (diagonal d').det := by
    rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    simp only [d']
    by_cases h : d i = 0 <;> simp [h]
  rw [hde, good_mul _ _ _ hu (by simp)]
  let p : ι → Prop := fun i => d i ≠ 0
  have hblock : reindex (Equiv.sumCompl p).symm (Equiv.sumCompl p).symm (diagonal e) =
      fromBlocks (1 : Matrix {i // p i} {i // p i} F) 0 0 (0 : Matrix {i // ¬ p i} {i // ¬ p i} F) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · have hi : d i.1 ≠ 0 := i.2
      by_cases hij : i = j
      · subst hij; simp [e, hi]
      · have : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        simp [e, hij, this, Matrix.one_apply]
    · have : i.1 ≠ j.1 := fun h => j.2 (h ▸ i.2)
      simp [this]
    · have : i.1 ≠ j.1 := fun h => i.2 (h ▸ j.2)
      simp [this]
    · have hi : d i.1 = 0 := not_not.mp i.2
      by_cases hij : i = j
      · subst hij; simp [e, hi]
      · have : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        simp [this]
  rw [← good_reindex (Equiv.sumCompl p).symm, hblock]
  have hcard : Fintype.card ι = Fintype.card {i // p i} + Fintype.card {i // ¬ p i} := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl p).symm
  rw [hcard]
  exact good_block_ge

theorem good_ge {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) :
    (9 / 32 : ℝ) * (Fintype.card F : ℝ) ^ (Fintype.card ι * Fintype.card ι) ≤ (good A : ℝ) := by
  obtain ⟨L, L', D, h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  rw [h, good_mul _ _ _ (by rw [Matrix.TransvectionStruct.det_toMatrix_prod]; simp)
    (by rw [Matrix.TransvectionStruct.det_toMatrix_prod]; simp)]
  exact good_diag D


theorem pad_count {n k m : ℕ} (e : Fin k ⊕ Fin m ≃ Fin n) (V : Matrix (Fin n) (Fin k) F) :
    (9 / 32 : ℝ) * (Fintype.card F : ℝ) ^ (n * k) ≤
      (Fintype.card {U : Matrix (Fin n) (Fin k) F // (1 + Vᵀ * U).det ≠ 0} : ℝ) := by
  classical
  let A : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) F :=
    Matrix.of fun i j => Sum.elim (fun i0 => V (e j) i0) (fun _ => 0) i
  have hn : n = k + m := by
    have := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  -- det identity
  have hdet : ∀ U' : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) F,
      (1 + A * U').det = (1 + Vᵀ * (Matrix.of fun l c => U' (e.symm l) (Sum.inl c))).det := by
    intro U'
    have h11 : (1 + A * U').toBlocks₁₁ = 1 + Vᵀ * (Matrix.of fun l c => U' (e.symm l) (Sum.inl c)) := by
      ext i c
      simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, A, Sum.elim_inl]
      congr 1
      · simp [Matrix.one_apply]
      · exact Fintype.sum_equiv e _ _ (fun j => by simp)
    have h21 : (1 + A * U').toBlocks₂₁ = 0 := by
      ext i c
      simp [Matrix.toBlocks₂₁, Matrix.mul_apply, A, Matrix.one_apply]
    have h22 : (1 + A * U').toBlocks₂₂ = 1 := by
      ext i c
      simp [Matrix.toBlocks₂₂, Matrix.mul_apply, A, Matrix.one_apply]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (1 + A * U'), h21, h22]
    rw [det_fromBlocks_zero₂₁, h11, det_one, mul_one]
  have hcount : good A = Fintype.card {U : Matrix (Fin n) (Fin k) F // (1 + Vᵀ * U).det ≠ 0} *
      Fintype.card (Matrix (Fin k ⊕ Fin m) (Fin m) F) := by
    unfold good
    rw [← Fintype.card_prod]
    apply Fintype.card_congr
    exact
      { toFun := fun U' => (⟨Matrix.of fun l c => U'.1 (e.symm l) (Sum.inl c), by
            rw [← hdet]; exact U'.2⟩, Matrix.of fun i c => U'.1 i (Sum.inr c))
        invFun := fun p => ⟨Matrix.of fun i j => Sum.elim (fun c => p.1.1 (e i) c)
            (fun c => p.2 i c) j, by
            rw [hdet]
            have : (Matrix.of fun l c => (Matrix.of fun i j => Sum.elim (fun c => p.1.1 (e i) c)
                (fun c => p.2 i c) j : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) F) (e.symm l)
                (Sum.inl c) : Matrix (Fin n) (Fin k) F) = p.1.1 := by
              ext l c; simp
            rw [this]; exact p.1.2⟩
        left_inv := fun U' => by
          apply Subtype.ext; ext i j; rcases j with j | j <;> simp
        right_inv := fun p => by
          rcases p with ⟨⟨U, hU⟩, U2⟩
          simp only [Prod.mk.injEq, Subtype.mk.injEq]
          constructor
          · ext l c; simp
          · ext i c; simp }
  have hge := good_ge (F := F) A
  rw [hcount, Nat.cast_mul, card_matrix] at hge
  simp only [Fintype.card_sum, Fintype.card_fin] at hge
  rw [show n * k = (k + m) * k by rw [hn]]
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ ((k + m) * m) := by
    have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    positivity
  have hsplit : (Fintype.card F : ℝ) ^ ((k + m) * (k + m)) =
      (Fintype.card F : ℝ) ^ ((k + m) * k) * (Fintype.card F : ℝ) ^ ((k + m) * m) := by
    rw [← pow_add]; congr 1; ring
  rw [hsplit] at hge
  push_cast at hge
  nlinarith


theorem ek_eq (n k : ℕ) :
    LinSysAmp.ek n k F = ∑ U : Matrix (Fin n) (Fin k) F, ∑ V : Matrix (Fin n) (Fin k) F,
      ((Fintype.card (Matrix (Fin n) (Fin k) F) : ℝ)⁻¹ *
        ((Fintype.card (Matrix (Fin n) (Fin k) F) : ℝ)⁻¹ *
          (if (1 + Vᵀ * U).det = 0 then 1 else 0))) := by
  unfold LinSysAmp.ek LinSysAmp.updateDist
  rw [PMF.bind_apply, tsum_fintype (L := .unconditional _)]
  rw [ENNReal.toReal_sum (fun U _ => ?_)]
  · apply Finset.sum_congr rfl
    intro U _
    rw [PMF.bind_apply, tsum_fintype (L := .unconditional _), ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun V _ => ?_)]
    · rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ← Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro V _
      rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, PMF.pure_apply]
      congr 1
      by_cases h : (1 + Vᵀ * U).det = 0
      · simp [h]
      · simp [h]
    · apply ENNReal.mul_ne_top
      · simp
      · exact PMF.apply_ne_top _ _
  · apply ENNReal.mul_ne_top
    · simp
    · exact PMF.apply_ne_top _ _

end count

end LSA

open LinSysAmp in
theorem LSA_accept {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    (1 : ℝ) / 4 < 1 - ek n k F := by
  classical
  set N : ℝ := (Fintype.card (Matrix (Fin n) (Fin k) F) : ℝ) with hN
  have hNval : N = (Fintype.card F : ℝ) ^ (n * k) := by
    rw [hN, LSA.card_matrix]; push_cast; simp [Fintype.card_fin]
  have hNpos : 0 < N := by
    rw [hNval]; have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    positivity
  have hsum1 : ∑ U : Matrix (Fin n) (Fin k) F, ∑ V : Matrix (Fin n) (Fin k) F,
      (N⁻¹ * (N⁻¹ * (1 : ℝ))) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← hN]; field_simp
  have h1 : 1 - ek n k F = ∑ U : Matrix (Fin n) (Fin k) F, ∑ V : Matrix (Fin n) (Fin k) F,
      (N⁻¹ * (N⁻¹ * (if (1 + Vᵀ * U).det ≠ 0 then 1 else 0))) := by
    rw [LSA.ek_eq, ← hsum1, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro U _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro V _
    by_cases h : (1 + Vᵀ * U).det = 0 <;> simp [h, hN]
  rw [h1, Finset.sum_comm]
  -- inner sums
  have hinner : ∀ V : Matrix (Fin n) (Fin k) F,
      (9 / 32 : ℝ) * N⁻¹ ≤ ∑ U : Matrix (Fin n) (Fin k) F,
        (N⁻¹ * (N⁻¹ * (if (1 + Vᵀ * U).det ≠ 0 then 1 else 0))) := by
    intro V
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hc : ∑ U : Matrix (Fin n) (Fin k) F, (if (1 + Vᵀ * U).det ≠ 0 then (1 : ℝ) else 0) =
        (Fintype.card {U : Matrix (Fin n) (Fin k) F // (1 + Vᵀ * U).det ≠ 0} : ℝ) := by
      rw [Finset.sum_boole, Fintype.card_subtype]
    rw [hc]
    have e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (by omega))
    have hp := LSA.pad_count e V
    rw [← hNval] at hp
    have hNi : 0 < N⁻¹ := inv_pos.mpr hNpos
    calc (9 / 32 : ℝ) * N⁻¹ = N⁻¹ * (N⁻¹ * (9 / 32 * N)) := by field_simp
      _ ≤ _ := by gcongr
  have := Finset.sum_le_sum (fun V (_ : V ∈ (Finset.univ : Finset (Matrix (Fin n) (Fin k) F))) =>
    hinner V)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN] at this
  have h932 : (9 / 32 : ℝ) = N * (9 / 32 * N⁻¹) := by field_simp
  linarith

namespace LSB
open LinSysAmp

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem attempt_support {n k : ℕ} (O : Oracle n F) (M : InvMat n F) (y : Fin n → F) :
    ∀ o ∈ (attempt O k M.1 y).support, o = none ∨ o = some (M.1⁻¹ *ᵥ y) := by
  intro o ho
  have hM : IsUnit M.1.det := isUnit_iff_ne_zero.mpr M.2
  unfold attempt at ho
  rw [PMF.mem_support_bind_iff] at ho
  obtain ⟨r, _, hr⟩ := ho
  rcases r with _ | R
  · left; simpa using hr
  · simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
    obtain ⟨z, _, w, _, hw⟩ := hr
    by_cases h : M.1 *ᵥ (w - z) = y
    · right
      rw [if_pos h] at hw
      rw [hw, ← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
    · left; rw [if_neg h] at hw; exact hw

theorem figure3_support {n k : ℕ} (O : Oracle n F) (M : InvMat n F) (y : Fin n → F) (t : ℕ) :
    ∀ o ∈ (figure3 O k t M.1 y).support, o = none ∨ o = some (M.1⁻¹ *ᵥ y) := by
  induction t with
  | zero => intro o ho; left; simpa [figure3] using ho
  | succ t ih =>
    intro o ho
    simp only [figure3, PMF.mem_support_bind_iff] at ho
    obtain ⟨r, hr, ho⟩ := ho
    rcases r with _ | x
    · exact ih o ho
    · simp only [PMF.mem_support_pure_iff] at ho
      rcases attempt_support O M y _ hr with h | h
      · cases h
      · rw [ho, h]; right; rfl

theorem attempt_mass {n k : ℕ} (O : Oracle n F) (M : InvMat n F) (y : Fin n → F) :
    attempt O k M.1 y none + attempt O k M.1 y (some (M.1⁻¹ *ᵥ y)) = 1 := by
  have h := PMF.tsum_coe (attempt O k M.1 y)
  rw [tsum_eq_sum (s := {none, some (M.1⁻¹ *ᵥ y)})] at h
  · rw [Finset.sum_pair (by simp)] at h; exact h
  · intro o ho
    rw [PMF.apply_eq_zero_iff]
    intro hs
    rcases attempt_support O M y o hs with h' | h' <;> simp [h'] at ho

theorem figure3_rec {n k : ℕ} (O : Oracle n F) (M : InvMat n F) (y : Fin n → F) (t : ℕ) :
    (figure3 O k t M.1 y (some (M.1⁻¹ *ᵥ y))).toReal =
      1 - (1 - (attempt O k M.1 y (some (M.1⁻¹ *ᵥ y))).toReal) ^ t := by
  set p := attempt O k M.1 y (some (M.1⁻¹ *ᵥ y))
  have hmass := attempt_mass O M y (k := k)
  have hp1 : p ≤ 1 := by rw [← hmass]; exact le_add_self
  have hpt : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hnone : (attempt O k M.1 y none).toReal = 1 - p.toReal := by
    have : attempt O k M.1 y none = 1 - p := by
      rw [← hmass, ENNReal.add_sub_cancel_right hpt]
    rw [this, ENNReal.toReal_sub_of_le hp1 ENNReal.one_ne_top, ENNReal.toReal_one]
  induction t with
  | zero => simp [figure3]
  | succ t ih =>
    simp only [figure3]
    rw [PMF.bind_apply, tsum_eq_sum (s := {none, some (M.1⁻¹ *ᵥ y)})]
    · rw [Finset.sum_pair (by simp)]
      simp only [PMF.pure_apply, if_true]
      rw [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_mul, hnone, ih]
      · simp only [mul_one, ENNReal.toReal_one]; ring
      · exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
      · simpa using hpt
    · intro o ho
      rcases o with _ | x
      · simp at ho
      · have hx : x ≠ M.1⁻¹ *ᵥ y := by intro h; apply ho; simp [h]
        have : attempt O k M.1 y (some x) = 0 := by
          rw [PMF.apply_eq_zero_iff]
          intro hs
          rcases attempt_support O M y _ hs with h' | h'
          · cases h'
          · exact hx (Option.some.inj h')
        simp [this]


/-- success probability of `O` on `N` in ENNReal -/
noncomputable def hE {n : ℕ} (O : Oracle n F) (N : Matrix (Fin n) (Fin n) F) : ENNReal :=
  ((Fintype.card F : ENNReal) ^ n)⁻¹ * ∑ c : Fin n → F, O N c (N⁻¹ *ᵥ c)

theorem upd_support {n k : ℕ} (R : Matrix (Fin n) (Fin n) F)
    (hR : updateDist n k F (some R) ≠ 0) : R.det ≠ 0 := by
  have hs : some R ∈ (updateDist n k F).support := hR
  unfold updateDist at hs
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
  obtain ⟨U, _, V, _, h⟩ := hs
  by_cases hd : (1 + Vᵀ * U).det ≠ 0
  · rw [if_pos hd] at h
    rw [Option.some.inj h, det_one_add_mul_comm]; exact hd
  · rw [if_neg hd] at h; cases h

theorem attempt_eq {n k : ℕ} (O : Oracle n F) (M : InvMat n F) (y : Fin n → F) :
    attempt O k M.1 y (some (M.1⁻¹ *ᵥ y)) =
      ∑ R : Matrix (Fin n) (Fin n) F, updateDist n k F (some R) * hE O (R * M.1) := by
  have hM : IsUnit M.1.det := isUnit_iff_ne_zero.mpr M.2
  unfold attempt
  rw [PMF.bind_apply, tsum_fintype (L := .unconditional _), Fintype.sum_option]
  simp only [PMF.pure_apply, reduceCtorEq, if_false, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro R _
  by_cases hP : updateDist n k F (some R) = 0
  · simp [hP]
  have hR : IsUnit R.det := isUnit_iff_ne_zero.mpr (upd_support R hP)
  congr 1
  set N := R * M.1 with hN
  have hNu : IsUnit N.det := by rw [hN, det_mul]; exact hR.mul hM
  rw [PMF.bind_apply, tsum_fintype (L := .unconditional _)]
  unfold hE
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin]
  rw [← Finset.mul_sum]
  push_cast
  congr 1
  -- inner: ∑ z, ∑' w, O N (R(y+Mz)) w * [..] = ∑ c, O N c (N⁻¹ c)
  have hinner : ∀ z : Fin n → F,
      (O N (R *ᵥ (y + M.1 *ᵥ z))).bind (fun w =>
        PMF.pure (if M.1 *ᵥ (w - z) = y then some (w - z) else none)) (some (M.1⁻¹ *ᵥ y)) =
      O N (R *ᵥ (y + M.1 *ᵥ z)) (M.1⁻¹ *ᵥ y + z) := by
    intro z
    rw [PMF.bind_apply, tsum_eq_single (M.1⁻¹ *ᵥ y + z)]
    · have : M.1 *ᵥ (M.1⁻¹ *ᵥ y + z - z) = y := by
        rw [add_sub_cancel_right, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM,
          Matrix.one_mulVec]
      rw [if_pos this, add_sub_cancel_right, PMF.pure_apply, if_pos rfl, mul_one]
    · intro w hw
      by_cases h1 : M.1 *ᵥ (w - z) = y
      · have hne : some (M.1⁻¹ *ᵥ y) ≠ some (w - z) := by
          intro h; apply hw; rw [Option.some.inj h]; abel
        rw [if_pos h1, PMF.pure_apply, if_neg hne, mul_zero]
      · rw [if_neg h1, PMF.pure_apply]; simp
  simp only [hinner]
  -- reindex z ↦ c = R y + N z
  have hc : ∀ z : Fin n → F, R *ᵥ (y + M.1 *ᵥ z) = R *ᵥ y + N *ᵥ z := by
    intro z; rw [Matrix.mulVec_add, hN, ← Matrix.mulVec_mulVec]
  have hinv : ∀ z : Fin n → F, N⁻¹ *ᵥ (R *ᵥ y + N *ᵥ z) = M.1⁻¹ *ᵥ y + z := by
    intro z
    rw [Matrix.mulVec_add]
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hNu, Matrix.one_mulVec]
    congr 2
    rw [hN, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.mul_one]
  let e : (Fin n → F) ≃ (Fin n → F) :=
    { toFun := fun z => R *ᵥ y + N *ᵥ z
      invFun := fun c => N⁻¹ *ᵥ (c - R *ᵥ y)
      left_inv := fun z => by
        simp only [add_sub_cancel_left, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hNu,
          Matrix.one_mulVec]
      right_inv := fun c => by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hNu, Matrix.one_mulVec]
        abel }
  apply Fintype.sum_equiv e
  intro z
  simp only [e, Equiv.coe_fn_mk, hc, hinv]


theorem attempt_eq2 {n k : ℕ} (O : Oracle n F) (M : InvMat n F) (y : Fin n → F) :
    attempt O k M.1 y (some (M.1⁻¹ *ᵥ y)) =
      ∑ M' : InvMat n F, updateDist n k F (some (M'.1 * M.1⁻¹)) * hE O M'.1 := by
  have hM : IsUnit M.1.det := isUnit_iff_ne_zero.mpr M.2
  rw [attempt_eq]
  let eM : Matrix (Fin n) (Fin n) F ≃ Matrix (Fin n) (Fin n) F :=
    { toFun := fun R => R * M.1
      invFun := fun N => N * M.1⁻¹
      left_inv := fun R => Matrix.mul_nonsing_inv_cancel_right _ _ hM
      right_inv := fun N => Matrix.nonsing_inv_mul_cancel_right _ _ hM }
  rw [Fintype.sum_equiv eM (fun R => updateDist n k F (some R) * hE O (R * M.1))
    (fun N => updateDist n k F (some (N * M.1⁻¹)) * hE O N)
    (fun R => by simp only [eM, Equiv.coe_fn_mk, Matrix.mul_nonsing_inv_cancel_right _ _ hM])]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun N : Matrix (Fin n) (Fin n) F => N.det ≠ 0)]
  suffices h0 : ∑ N : {N : Matrix (Fin n) (Fin n) F // ¬ N.det ≠ 0},
      updateDist n k F (some (N.1 * M.1⁻¹)) * hE O N.1 = 0 by
    rw [h0, add_zero]
  apply Finset.sum_eq_zero
  intro N _
  have hN : ¬ N.1.det ≠ 0 := N.2
  have : updateDist n k F (some (N.1 * M.1⁻¹)) = 0 := by
    by_contra h
    have := upd_support _ h
    rw [det_mul] at this
    exact hN (left_ne_zero_of_mul this)
  rw [this, zero_mul]

theorem map_eq {n k : ℕ} (M M' : InvMat n F) :
    ((updateDist n k F).map fun o => o.map fun R => R * M.1) (some M'.1) =
      updateDist n k F (some (M'.1 * M.1⁻¹)) := by
  have hM : IsUnit M.1.det := isUnit_iff_ne_zero.mpr M.2
  rw [PMF.map_apply, tsum_fintype (L := .unconditional _), Fintype.sum_option]
  simp only [Option.map_none, reduceCtorEq, if_false, zero_add, Option.map_some, Option.some.injEq]
  have : ∀ R : Matrix (Fin n) (Fin n) F, (M'.1 = R * M.1) ↔ (R = M'.1 * M.1⁻¹) := by
    intro R; constructor
    · intro h; rw [h, Matrix.mul_nonsing_inv_cancel_right _ _ hM]
    · rintro rfl; rw [Matrix.nonsing_inv_mul_cancel_right _ _ hM]
  simp only [this]
  rw [Finset.sum_ite_eq']
  simp

theorem hE_toReal {n : ℕ} (O : Oracle n F) (M' : InvMat n F) :
    (hE O M'.1).toReal = succFn O M' := by
  unfold hE succFn
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun c _ => PMF.apply_ne_top _ _),
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]

theorem attempt_real {n k : ℕ} (O : Oracle n F) (M : InvMat n F) (y : Fin n → F)
    (hek : 1 - ek n k F ≠ 0) :
    (attempt O k M.1 y (some (M.1⁻¹ *ᵥ y))).toReal =
      (1 - ek n k F) * applyK (Kk n k F) (succFn O) M := by
  rw [attempt_eq2, ENNReal.toReal_sum (fun M' _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ?_)]
  · unfold applyK Kk
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro M' _
    rw [ENNReal.toReal_mul, hE_toReal, map_eq]
    field_simp
  · unfold hE
    apply ENNReal.mul_ne_top
    · simp
    · exact ENNReal.sum_ne_top.mpr (fun c _ => PMF.apply_ne_top _ _)

end LSB

open LinSysAmp in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (O : Oracle n F) (t : ℕ)
    (M : InvMat n F) (y : Fin n → F) :
    (figure3 O k t M.1 y (some (M.1⁻¹ *ᵥ y))).toReal =
        1 - (1 - (1 - ek n k F) * applyK (Kk n k F) (succFn O) M) ^ t ∧
      ∀ o ∈ (figure3 O k t M.1 y).support, o = none ∨ o = some (M.1⁻¹ *ᵥ y) := by
  have hek : 1 - ek n k F ≠ 0 := by
    have := LSA_accept (F := F) hk hkn
    intro h; rw [h] at this; norm_num at this
  refine ⟨?_, LSB.figure3_support O M y t⟩
  rw [LSB.figure3_rec, LSB.attempt_real O M y hek]
