-- Prove2me | solution 1 for SubspaceConv.eq_24_25
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:40:14.526031+00:00
-- url     : https://prove2.me/submissions/ea01a018-1a6e-4d4e-96c3-6da2d2963e7f

import Mathlib
import Definitions.hex_ea.hex_95.Def_SubspaceConv_Mq
import Definitions.hex_50.hex_cb.Def_MinrankTW_gaussCount

open SubspaceConv

namespace P2M_78b9e389

variable {F : Type} [Field F] [Fintype F]

noncomputable def spanMap (n r : ℕ) :
    {s : Fin r → (Fin n → F) // LinearIndependent F s} →
      {W : Submodule F (Fin n → F) // Module.finrank F W = r} :=
  fun s => ⟨Submodule.span F (Set.range s.1), by
    rw [finrank_span_eq_card s.2, Fintype.card_fin]⟩

noncomputable def fiberEquiv (n r : ℕ)
    (W : {W : Submodule F (Fin n → F) // Module.finrank F W = r}) :
    {s : {s : Fin r → (Fin n → F) // LinearIndependent F s} // spanMap n r s = W} ≃
      {t : Fin r → W.1 // LinearIndependent F t} where
  toFun := fun s => ⟨fun i => ⟨s.1.1 i, by
      have h := congrArg Subtype.val s.2
      rw [← h]
      exact Submodule.subset_span (Set.mem_range_self i)⟩, by
      apply LinearIndependent.of_comp W.1.subtype
      exact s.1.2⟩
  invFun := fun t => ⟨⟨W.1.subtype ∘ t.1, t.2.map' W.1.subtype (Submodule.ker_subtype _)⟩, by
      apply Subtype.ext
      simp only [spanMap]
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact (t.1 i).2
      · rw [finrank_span_eq_card (t.2.map' W.1.subtype (Submodule.ker_subtype _)), W.2,
          Fintype.card_fin]⟩
  left_inv := fun s => by rfl
  right_inv := fun t => by rfl

theorem key_fin (n r : ℕ) (hr : r ≤ n) :
    MinrankTW.gaussCount F n r * ∏ i : Fin r, (Fintype.card F ^ r - Fintype.card F ^ (i : ℕ)) =
      ∏ i : Fin r, (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ)) := by
  have h1 := card_linearIndependent (K := F) (V := Fin n → F) (k := r) (by simpa using hr)
  rw [Module.finrank_fin_fun] at h1
  rw [← h1]
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (spanMap (F := F) n r))]
  rw [Nat.card_sigma]
  have : ∀ W : {W : Submodule F (Fin n → F) // Module.finrank F W = r},
      Nat.card {s : {s : Fin r → (Fin n → F) // LinearIndependent F s} // spanMap n r s = W} =
        ∏ i : Fin r, (Fintype.card F ^ r - Fintype.card F ^ (i : ℕ)) := by
    intro W
    rw [Nat.card_congr (fiberEquiv n r W)]
    have := card_linearIndependent (K := F) (V := W.1) (k := r) (by rw [W.2])
    rw [W.2] at this
    exact this
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  unfold MinrankTW.gaussCount
  rw [Nat.card_eq_fintype_card]

theorem q_two : 2 ≤ Fintype.card F := Fintype.one_lt_card

omit [Fintype F] in
theorem gc_zero (n : ℕ) : MinrankTW.gaussCount F n 0 = 1 := by
  unfold MinrankTW.gaussCount
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨⊥, finrank_bot F _⟩⟩⟩
  rw [Submodule.finrank_eq_zero.mp a.2, Submodule.finrank_eq_zero.mp b.2]

omit [Fintype F] in
theorem gc_vanish (n r : ℕ) (h : n < r) : MinrankTW.gaussCount F n r = 0 := by
  unfold MinrankTW.gaussCount
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun W => ?_⟩
  have := Submodule.finrank_le W.1
  rw [Module.finrank_fin_fun] at this
  omega

def PP (x : ℤ) (n r : ℕ) : ℤ := ∏ i ∈ Finset.range r, (x ^ n - x ^ i)

theorem PP_succ (x : ℤ) (n j : ℕ) : PP x n (j + 1) = PP x n j * (x ^ n - x ^ j) := by
  unfold PP; rw [Finset.prod_range_succ]

theorem PP_shift (x : ℤ) (n j : ℕ) :
    PP x (n + 1) (j + 1) = (x ^ (n + 1) - 1) * x ^ j * PP x n j := by
  unfold PP
  rw [Finset.prod_range_succ']
  have : ∀ i ∈ Finset.range j, x ^ (n + 1) - x ^ (i + 1) = x * (x ^ n - x ^ i) := by
    intro i _; ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  ring

theorem PP_pos (n r : ℕ) (hr : r ≤ n) : 0 < PP (Fintype.card F : ℤ) n r := by
  unfold PP
  apply Finset.prod_pos
  intro i hi
  rw [Finset.mem_range] at hi
  have hq : (1 : ℤ) < Fintype.card F := by
    have := q_two (F := F)
    exact_mod_cast (by omega : 1 < Fintype.card F)
  have : (Fintype.card F : ℤ) ^ i < (Fintype.card F : ℤ) ^ n := pow_lt_pow_right₀ hq (by omega)
  linarith

theorem cast_prod_sub (a r : ℕ) (har : r ≤ a) :
    ((∏ i ∈ Finset.range r, (Fintype.card F ^ a - Fintype.card F ^ i) : ℕ) : ℤ) =
      PP (Fintype.card F : ℤ) a r := by
  unfold PP
  rw [Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have : Fintype.card F ^ i ≤ Fintype.card F ^ a :=
    Nat.pow_le_pow_right (by have := q_two (F := F); omega) (by omega)
  push_cast [this]
  ring

theorem key_range (n r : ℕ) (hr : r ≤ n) :
    MinrankTW.gaussCount F n r *
        ∏ i ∈ Finset.range r, (Fintype.card F ^ r - Fintype.card F ^ i) =
      ∏ i ∈ Finset.range r, (Fintype.card F ^ n - Fintype.card F ^ i) := by
  have k := key_fin (F := F) n r hr
  rw [Fin.prod_univ_eq_prod_range (fun i => Fintype.card F ^ r - Fintype.card F ^ i) r,
    Fin.prod_univ_eq_prod_range (fun i => Fintype.card F ^ n - Fintype.card F ^ i) r] at k
  exact k

theorem key_int (n r : ℕ) :
    (MinrankTW.gaussCount F n r : ℤ) * PP (Fintype.card F : ℤ) r r =
      PP (Fintype.card F : ℤ) n r := by
  by_cases h : r ≤ n
  · have k := congrArg (Nat.cast : ℕ → ℤ) (key_range (F := F) n r h)
    rw [Nat.cast_mul, cast_prod_sub r r le_rfl, cast_prod_sub n r h] at k
    exact k
  · rw [not_le] at h
    rw [gc_vanish n r h, Nat.cast_zero, zero_mul]
    unfold PP
    symm
    apply Finset.prod_eq_zero (Finset.mem_range.mpr h)
    simp

theorem absorb_int (n j : ℕ) :
    (MinrankTW.gaussCount F (n + 1) (j + 1) : ℤ) * ((Fintype.card F : ℤ) ^ (j + 1) - 1) =
      ((Fintype.card F : ℤ) ^ (n + 1) - 1) * MinrankTW.gaussCount F n j := by
  have hB : (Fintype.card F : ℤ) ^ j * PP (Fintype.card F : ℤ) j j ≠ 0 := by
    have h1 : 0 < PP (Fintype.card F : ℤ) j j := PP_pos j j le_rfl
    have h2 : (0 : ℤ) < (Fintype.card F : ℤ) ^ j := by
      have := q_two (F := F)
      positivity
    exact (mul_pos h2 h1).ne'
  apply mul_right_cancel₀ hB
  have k1 := key_int (F := F) (n + 1) (j + 1)
  have k0 := key_int (F := F) n j
  have s1 := PP_shift (Fintype.card F : ℤ) n j
  have s2 := PP_shift (Fintype.card F : ℤ) j j
  linear_combination (-(MinrankTW.gaussCount F (n + 1) (j + 1) : ℤ)) * s2 + k1 + s1 -
    ((Fintype.card F : ℤ) ^ (n + 1) - 1) * (Fintype.card F : ℤ) ^ j * k0

theorem absorb (n j : ℕ) :
    MinrankTW.gaussCount F (n + 1) (j + 1) * (Fintype.card F ^ (j + 1) - 1) =
      (Fintype.card F ^ (n + 1) - 1) * MinrankTW.gaussCount F n j := by
  have h1 : 1 ≤ Fintype.card F ^ (j + 1) :=
    Nat.one_le_pow _ _ (by have := q_two (F := F); omega)
  have h2 : 1 ≤ Fintype.card F ^ (n + 1) :=
    Nat.one_le_pow _ _ (by have := q_two (F := F); omega)
  have := absorb_int (F := F) n j
  zify [h1, h2]
  exact this

theorem pascal1_int (d j : ℕ) :
    (MinrankTW.gaussCount F (j + d + 1) (j + 1) : ℤ) =
      MinrankTW.gaussCount F (j + d) (j + 1) +
        (Fintype.card F : ℤ) ^ d * MinrankTW.gaussCount F (j + d) j := by
  have hB : PP (Fintype.card F : ℤ) (j + 1) (j + 1) ≠ 0 := (PP_pos (j + 1) (j + 1) le_rfl).ne'
  apply mul_right_cancel₀ hB
  have k1 := key_int (F := F) (j + d + 1) (j + 1)
  have ka := key_int (F := F) (j + d) (j + 1)
  have k0 := key_int (F := F) (j + d) j
  have s1 := PP_shift (Fintype.card F : ℤ) (j + d) j
  have s2 := PP_shift (Fintype.card F : ℤ) j j
  have s3 := PP_succ (Fintype.card F : ℤ) (j + d) j
  linear_combination k1 + s1 - ka - s3 -
    (Fintype.card F : ℤ) ^ d * (MinrankTW.gaussCount F (j + d) j : ℤ) * s2 -
    (Fintype.card F : ℤ) ^ d * ((Fintype.card F : ℤ) ^ (j + 1) - 1) *
      (Fintype.card F : ℤ) ^ j * k0

theorem pascal1 (n j : ℕ) :
    MinrankTW.gaussCount F (n + 1) (j + 1) =
      MinrankTW.gaussCount F n (j + 1) + Fintype.card F ^ (n - j) * MinrankTW.gaussCount F n j := by
  rcases le_or_gt j n with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := pascal1_int (F := F) d j
    rw [show j + d - j = d by omega]
    exact_mod_cast this
  · rw [gc_vanish (n + 1) (j + 1) (by omega), gc_vanish n (j + 1) (by omega), gc_vanish n j h]
    simp

theorem pascal2_int (n j : ℕ) :
    (MinrankTW.gaussCount F (n + 1) (j + 1) : ℤ) =
      MinrankTW.gaussCount F n j +
        (Fintype.card F : ℤ) ^ (j + 1) * MinrankTW.gaussCount F n (j + 1) := by
  have hB : PP (Fintype.card F : ℤ) (j + 1) (j + 1) ≠ 0 := (PP_pos (j + 1) (j + 1) le_rfl).ne'
  apply mul_right_cancel₀ hB
  have k1 := key_int (F := F) (n + 1) (j + 1)
  have ka := key_int (F := F) n (j + 1)
  have k0 := key_int (F := F) n j
  have s1 := PP_shift (Fintype.card F : ℤ) n j
  have s2 := PP_shift (Fintype.card F : ℤ) j j
  have s3 := PP_succ (Fintype.card F : ℤ) n j
  linear_combination k1 + s1 - (MinrankTW.gaussCount F n j : ℤ) * s2 -
    ((Fintype.card F : ℤ) ^ (j + 1) - 1) * (Fintype.card F : ℤ) ^ j * k0 -
    (Fintype.card F : ℤ) ^ (j + 1) * ka - (Fintype.card F : ℤ) ^ (j + 1) * s3

theorem pascal2 (n j : ℕ) :
    MinrankTW.gaussCount F (n + 1) (j + 1) =
      MinrankTW.gaussCount F n j + Fintype.card F ^ (j + 1) * MinrankTW.gaussCount F n (j + 1) := by
  have := pascal2_int (F := F) n j
  exact_mod_cast this

theorem pd (n j : ℕ) :
    MinrankTW.gaussCount F (n + 2) (j + 1) =
      MinrankTW.gaussCount F (n + 1) (j + 1) + MinrankTW.gaussCount F (n + 1) j +
        (Fintype.card F ^ (n + 1) - 1) * MinrankTW.gaussCount F n j := by
  rw [pascal2 (n + 1) j, ← absorb n j]
  have h1 : 1 ≤ Fintype.card F ^ (j + 1) :=
    Nat.one_le_pow _ _ (by have := q_two (F := F); omega)
  obtain ⟨c, hc⟩ : ∃ c, Fintype.card F ^ (j + 1) = c + 1 := ⟨_, (Nat.sub_add_cancel h1).symm⟩
  rw [hc, Nat.add_sub_cancel]
  ring

noncomputable def rkMap (n k : ℕ) : SubLE F n k → Fin (k + 1) :=
  fun W => ⟨Module.finrank F W.1, Nat.lt_succ_of_le W.2⟩

noncomputable def rkFiberEquiv (n k : ℕ) (j : Fin (k + 1)) :
    {W : SubLE F n k // rkMap n k W = j} ≃
      {W : Submodule F (Fin n → F) // Module.finrank F W = j} where
  toFun := fun W => ⟨W.1.1, congrArg Fin.val W.2⟩
  invFun := fun W => ⟨⟨W.1, by rw [W.2]; exact Nat.lt_succ_iff.mp j.2⟩, Fin.ext W.2⟩
  left_inv := fun W => rfl
  right_inv := fun W => rfl

theorem Mq_eq_sum_range (n k : ℕ) :
    Mq F n k = ∑ j ∈ Finset.range (k + 1), MinrankTW.gaussCount F n j := by
  unfold Mq
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (rkMap (F := F) n k)), Nat.card_sigma]
  have : ∀ j : Fin (k + 1), Nat.card {W : SubLE F n k // rkMap n k W = j} =
      MinrankTW.gaussCount F n j := by
    intro j
    rw [Nat.card_congr (rkFiberEquiv n k j)]
    rfl
  simp_rw [this]
  rw [Fin.sum_univ_eq_sum_range (fun j => MinrankTW.gaussCount F n j) (k + 1)]

theorem Mq_eq_sum_min (n k : ℕ) :
    Mq F n k = ∑ j ∈ Finset.range (min k n + 1), MinrankTW.gaussCount F n j := by
  rw [Mq_eq_sum_range]
  rcases le_total k n with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    symm
    apply Finset.sum_subset
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      omega
    · intro j hj hj'
      simp only [Finset.mem_range] at hj hj'
      exact gc_vanish n j (by omega)

theorem Mq_rec (n k : ℕ) :
    Mq F (n + 2) (k + 1) =
      Mq F (n + 1) (k + 1) + Mq F (n + 1) k + (Fintype.card F ^ (n + 1) - 1) * Mq F n k := by
  simp only [Mq_eq_sum_range]
  rw [Finset.sum_range_succ' (fun j => MinrankTW.gaussCount F (n + 2) j) (k + 1),
    Finset.sum_range_succ' (fun j => MinrankTW.gaussCount F (n + 1) j) (k + 1)]
  simp only [pd, gc_zero, Finset.sum_add_distrib, Finset.mul_sum]
  ring

theorem Mq_zero (n : ℕ) : Mq F n 0 = 1 := by
  rw [Mq_eq_sum_range]
  simp [gc_zero]

end P2M_78b9e389

namespace P2M_78b9e389

variable {F : Type} [Field F] [Fintype F]

theorem lower (r : ℕ) : ∀ n, r ≤ n →
    Fintype.card F ^ (r * (n - r)) ≤ MinrankTW.gaussCount F n r := by
  induction r with
  | zero => intro n _; simp [gc_zero]
  | succ r ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := ih m (by omega)
    rw [pascal1 m r]
    have e : (r + 1) * (m + 1 - (r + 1)) = (m - r) + r * (m - r) := by
      rw [show m + 1 - (r + 1) = m - r by omega]; ring
    rw [e, pow_add]
    calc Fintype.card F ^ (m - r) * Fintype.card F ^ (r * (m - r))
        ≤ Fintype.card F ^ (m - r) * MinrankTW.gaussCount F m r := Nat.mul_le_mul_left _ h
      _ ≤ MinrankTW.gaussCount F m (r + 1) +
            Fintype.card F ^ (m - r) * MinrankTW.gaussCount F m r := Nat.le_add_left _ _

theorem upper (r : ℕ) : ∀ n, r ≤ n →
    (MinrankTW.gaussCount F n r : ℝ) *
        ∏ j ∈ Finset.Icc 1 r, (1 - (Fintype.card F : ℝ) ^ (-(j : ℤ))) ≤
      (Fintype.card F : ℝ) ^ (r * (n - r)) := by
  induction r with
  | zero => intro n _; simp [gc_zero]
  | succ r ih =>
    intro n hn
    obtain ⟨d, rfl⟩ : ∃ d, n = r + d + 1 := ⟨n - (r + 1), by omega⟩
    have h := ih (r + d) (by omega)
    rw [show r * (r + d - r) = r * d by rw [Nat.add_sub_cancel_left]] at h
    rw [show (r + 1) * (r + d + 1 - (r + 1)) = r * d + d by
      rw [Nat.add_sub_add_right, Nat.add_sub_cancel_left]; ring]
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ r + 1)]
    set x : ℝ := (Fintype.card F : ℝ) with hx
    set Q := ∏ j ∈ Finset.Icc 1 r, (1 - x ^ (-(j : ℤ))) with hQ
    have hx2 : (2 : ℝ) ≤ x := by
      rw [hx]; exact_mod_cast q_two (F := F)
    have hA : 0 < x ^ (r + 1) := by positivity
    have hneg : x ^ (-((r + 1 : ℕ) : ℤ)) = (x ^ (r + 1))⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hneg]
    have hab := absorb_int (F := F) (r + d) r
    have hab' : (MinrankTW.gaussCount F (r + d + 1) (r + 1) : ℝ) * (x ^ (r + 1) - 1) =
        (x ^ (r + d + 1) - 1) * (MinrankTW.gaussCount F (r + d) r : ℝ) := by
      rw [hx]; exact_mod_cast hab
    have e1 : (1 - (x ^ (r + 1))⁻¹) * x ^ (r + 1) = x ^ (r + 1) - 1 := by
      field_simp
    have e2 : (MinrankTW.gaussCount F (r + d + 1) (r + 1) : ℝ) * (Q * (1 - (x ^ (r + 1))⁻¹)) *
        x ^ (r + 1) = (x ^ (r + d + 1) - 1) * ((MinrankTW.gaussCount F (r + d) r : ℝ) * Q) := by
      linear_combination (MinrankTW.gaussCount F (r + d + 1) (r + 1) : ℝ) * Q * e1 + Q * hab'
    have hle : (x ^ (r + d + 1) - 1) * ((MinrankTW.gaussCount F (r + d) r : ℝ) * Q) ≤
        x ^ (r * d + d) * x ^ (r + 1) := by
      have h1 : 0 ≤ x ^ (r + d + 1) - 1 := by
        have : 1 ≤ x ^ (r + d + 1) := one_le_pow₀ (by linarith)
        linarith
      have h2 : 0 ≤ x ^ (r * d) := by positivity
      calc (x ^ (r + d + 1) - 1) * ((MinrankTW.gaussCount F (r + d) r : ℝ) * Q)
          ≤ (x ^ (r + d + 1) - 1) * x ^ (r * d) := mul_le_mul_of_nonneg_left h h1
        _ ≤ x ^ (r + d + 1) * x ^ (r * d) := by nlinarith
        _ = x ^ (r * d + d) * x ^ (r + 1) := by ring
    exact le_of_mul_le_mul_right (by rw [e2]; exact hle) hA

theorem gc_diag (n : ℕ) : MinrankTW.gaussCount F n n = 1 := by
  induction n with
  | zero => exact gc_zero 0
  | succ n ih =>
    rw [pascal1 n n, gc_vanish n (n + 1) (by omega), Nat.sub_self, pow_zero, one_mul, ih]

theorem gsymm (n : ℕ) : ∀ r, r ≤ n →
    MinrankTW.gaussCount F n r = MinrankTW.gaussCount F n (n - r) := by
  induction n with
  | zero => intro r hr; rw [show r = 0 by omega]
  | succ n ih =>
    intro r hr
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0; rw [Nat.sub_zero, gc_zero, gc_diag]
    rcases eq_or_lt_of_le hr with heq | hlt
    · subst heq; rw [Nat.sub_self, gc_zero, gc_diag]
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
    obtain ⟨i, hi⟩ : ∃ i, n = i + j + 1 := ⟨n - j - 1, by omega⟩
    have e : n + 1 - (j + 1) = i + 1 := by omega
    rw [e, pascal2 n j, pascal1 n i]
    have e1 : n - i = j + 1 := by omega
    rw [e1, ih j (by omega), ih (j + 1) (by omega)]
    rw [show n - j = i + 1 by omega, show n - (j + 1) = i by omega]

end P2M_78b9e389

theorem solution (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    (∀ n r : ℕ, r ≤ n →
      MinrankTW.gaussCount F n r *
          ∏ i ∈ Finset.range r, (Fintype.card F ^ r - Fintype.card F ^ i) =
        ∏ i ∈ Finset.range r, (Fintype.card F ^ n - Fintype.card F ^ i)) ∧
    (∀ n r : ℕ, r ≤ n → Fintype.card F ^ (r * (n - r)) ≤ MinrankTW.gaussCount F n r) ∧
    (∀ n r : ℕ, r ≤ n →
      (MinrankTW.gaussCount F n r : ℝ) *
          ∏ j ∈ Finset.Icc 1 r, (1 - (Fintype.card F : ℝ) ^ (-(j : ℤ))) ≤
        (Fintype.card F : ℝ) ^ (r * (n - r))) ∧
    (∀ n r : ℕ, r ≤ n → MinrankTW.gaussCount F n r = MinrankTW.gaussCount F n (n - r)) ∧
    MinrankTW.gaussCount F 0 0 = 1 ∧
    (∀ n : ℕ, MinrankTW.gaussCount F (n + 1) 0 = MinrankTW.gaussCount F n 0) ∧
    (∀ n r : ℕ, 1 ≤ r → r ≤ n →
      MinrankTW.gaussCount F n r =
        MinrankTW.gaussCount F (n - 1) r +
          Fintype.card F ^ (n - r) * MinrankTW.gaussCount F (n - 1) (r - 1)) := by
  refine ⟨fun n r h => P2M_78b9e389.key_range n r h, fun n r h => P2M_78b9e389.lower r n h,
    fun n r h => P2M_78b9e389.upper r n h, fun n r h => P2M_78b9e389.gsymm n r h,
    P2M_78b9e389.gc_zero 0, fun n => by rw [P2M_78b9e389.gc_zero, P2M_78b9e389.gc_zero],
    fun n r hr1 hrn => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hr1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_add_right]
  exact P2M_78b9e389.pascal1 m j
