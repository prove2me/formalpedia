-- Prove2me | solution 2 for LabelSymmetricCollision215.Collision.claim_4_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:11:53.577813+00:00
-- url     : https://prove2.me/submissions/1c8287c8-7bed-47a0-a220-7ad9e42b243b

import Definitions.hex_cb.hex_b7.Def_LabelSymmetricCollision215_Collision_Tensor
import Theorems.hex_d0.hex_df.Thm_LabelSymmetricCollision215_Collision_claim_4_8


open scoped ComplexConjugate

namespace LabelSymmetricCollision215.Collision
attribute [local instance] Classical.propDecidable

/-- Line sum of `F` along position `r`. -/
noncomputable def gapG {N s : ℕ} [NeZero N] (F : Tuple N s → ℂ) (r : Fin s) (y : Tuple N s) : ℂ :=
  ∑ a : ZMod N, F (Function.update y r a)

theorem gapG_update {N s : ℕ} [NeZero N] (F : Tuple N s → ℂ) (r : Fin s) (y : Tuple N s) (b : ZMod N) :
    gapG F r (Function.update y r b) = gapG F r y := by
  unfold gapG
  simp only [Function.update_idem]

/-- The swap `(y, a) ↦ (update y r a, y r)`. -/
def gapSwap {N s : ℕ} (r : Fin s) : (Tuple N s × ZMod N) ≃ (Tuple N s × ZMod N) where
  toFun p := (Function.update p.1 r p.2, p.1 r)
  invFun q := (Function.update q.1 r q.2, q.1 r)
  left_inv := by
    intro p
    obtain ⟨y, a⟩ := p
    simp [Function.update_idem, Function.update_eq_self]
  right_inv := by
    intro q
    obtain ⟨z, b⟩ := q
    simp [Function.update_idem, Function.update_eq_self]

/-- Averaging over one coordinate. -/
theorem gap_avg {N s : ℕ} [NeZero N] {M : Type} [AddCommMonoid M] (φ : Tuple N s → M)
    (r : Fin s) :
    ∑ y : Tuple N s, ∑ a : ZMod N, φ (Function.update y r a) = N • ∑ y : Tuple N s, φ y := by
  rw [← Fintype.sum_prod_type' (fun y a => φ (Function.update y r a))]
  have h1 : (∑ p : Tuple N s × ZMod N, φ (Function.update p.1 r p.2)) =
      ∑ p : Tuple N s × ZMod N, (fun q : Tuple N s × ZMod N => φ q.1) (gapSwap r p) := rfl
  rw [h1, Equiv.sum_comp (gapSwap r) (fun q : Tuple N s × ZMod N => φ q.1),
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card]
  rw [Finset.smul_sum]

theorem gap_avg_real {N s : ℕ} [NeZero N] (φ : Tuple N s → ℝ) (r : Fin s) :
    ∑ y : Tuple N s, φ y = (1 / (N : ℝ)) * ∑ y : Tuple N s, ∑ a : ZMod N, φ (Function.update y r a) := by
  rw [gap_avg φ r, nsmul_eq_mul]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  field_simp

theorem gap_avg_cplx {N s : ℕ} [NeZero N] (φ : Tuple N s → ℂ) (r : Fin s) :
    ∑ y : Tuple N s, φ y = (1 / (N : ℂ)) * ∑ y : Tuple N s, ∑ a : ZMod N, φ (Function.update y r a) := by
  rw [gap_avg φ r, nsmul_eq_mul]
  have : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  field_simp

/-- `⟨F, G_r⟩ = ‖G_r‖² / N`. -/
theorem gap_inner_G {N s : ℕ} [NeZero N] (F : Tuple N s → ℂ) (r : Fin s) :
    ∑ y : Tuple N s, conj (F y) * gapG F r y =
      (1 / (N : ℂ)) * ∑ y : Tuple N s, ((‖gapG F r y‖ ^ 2 : ℝ) : ℂ) := by
  rw [gap_avg_cplx _ r]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  simp only [gapG_update]
  rw [← Finset.sum_mul, ← map_sum]
  have hG : ∑ x : ZMod N, F (Function.update y r x) = gapG F r y := rfl
  rw [hG, mul_comm, Complex.mul_conj, Complex.sq_norm]

/-- The double line sum. -/
noncomputable def gapH {N s : ℕ} [NeZero N] (F : Tuple N s → ℂ) (r t : Fin s) (y : Tuple N s) : ℂ :=
  ∑ a : ZMod N, gapG F t (Function.update y r a)

theorem gapH_update_t {N s : ℕ} [NeZero N] (F : Tuple N s → ℂ) (r t : Fin s) (hrt : r ≠ t)
    (y : Tuple N s) (c : ZMod N) : gapH F r t (Function.update y t c) = gapH F r t y := by
  unfold gapH
  apply Finset.sum_congr rfl
  intro a _
  rw [Function.update_comm (Ne.symm hrt), gapG_update]

theorem gapH_eq_sum_G {N s : ℕ} [NeZero N] (F : Tuple N s → ℂ) (r t : Fin s) (hrt : r ≠ t)
    (y : Tuple N s) : ∑ c : ZMod N, gapG F r (Function.update y t c) = gapH F r t y := by
  unfold gapH gapG
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  rw [Function.update_comm (Ne.symm hrt)]

/-- The cross term over all tuples is a nonnegative real. -/
theorem gap_cross_all {N s : ℕ} [NeZero N] (F : Tuple N s → ℂ) (r t : Fin s) (hrt : r ≠ t) :
    ∑ y : Tuple N s, conj (gapG F r y) * gapG F t y =
      (1 / (N : ℂ)) * (1 / (N : ℂ)) * ∑ y : Tuple N s, ((‖gapH F r t y‖ ^ 2 : ℝ) : ℂ) := by
  rw [gap_avg_cplx _ r]
  have e1 : ∀ y : Tuple N s, ∑ a : ZMod N, conj (gapG F r (Function.update y r a)) *
      gapG F t (Function.update y r a) = conj (gapG F r y) * gapH F r t y := by
    intro y
    simp only [gapG_update]
    rw [← Finset.mul_sum]
    rfl
  simp only [e1]
  rw [mul_assoc]
  congr 1
  rw [gap_avg_cplx _ t]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  simp only [gapH_update_t F r t hrt]
  rw [← Finset.sum_mul, ← map_sum, gapH_eq_sum_G F r t hrt]
  rw [mul_comm, Complex.mul_conj, Complex.sq_norm]

theorem gap_cross_all_re_nonneg {N s : ℕ} [NeZero N] (F : Tuple N s → ℂ) (r t : Fin s)
    (hrt : r ≠ t) : 0 ≤ (∑ y : Tuple N s, conj (gapG F r y) * gapG F t y).re := by
  rw [gap_cross_all F r t hrt]
  have : ((1 / (N : ℂ)) * (1 / (N : ℂ)) * ∑ y : Tuple N s, ((‖gapH F r t y‖ ^ 2 : ℝ) : ℂ)) =
      (((1 / (N : ℝ)) * (1 / (N : ℝ)) * ∑ y : Tuple N s, ‖gapH F r t y‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [this, Complex.ofReal_re]
  positivity

theorem gap_bad_card {N s : ℕ} [NeZero N] (r : Fin s) (y : Tuple N s)
    (hy : ∀ i j : Fin s, i ≠ r → j ≠ r → y i = y j → i = j) :
    (Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (Function.update y r a))).card ≤
      s - 1 := by
  have hsub : Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (Function.update y r a)) ⊆
      Finset.univ.image (fun j : {j : Fin s // j ≠ r} => y j.val) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    by_contra hna
    push_neg at hna
    apply ha
    intro i j hij
    by_cases hi : i = r <;> by_cases hj : j = r
    · rw [hi, hj]
    · exfalso
      rw [hi, Function.update_self, Function.update_of_ne hj] at hij
      exact hna ⟨j, hj⟩ hij.symm
    · exfalso
      rw [hj, Function.update_self, Function.update_of_ne hi] at hij
      exact hna ⟨i, hi⟩ hij
    · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij
      exact hy i j hi hj hij
  calc _ ≤ (Finset.univ.image (fun j : {j : Fin s // j ≠ r} => y j.val)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset {j : Fin s // j ≠ r}).card := Finset.card_image_le
    _ = s - 1 := by
      rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_fin]

/-- Collision term. -/
theorem gap_eqcount {N s : ℕ} [NeZero N] (r t : Fin s) (hrt : r ≠ t) (ψ : Tuple N s → ℝ)
    (hψ : ∀ y b, ψ (Function.update y r b) = ψ y) :
    ∑ y : Tuple N s, (if y r = y t then ψ y else 0) = (1 / (N : ℝ)) * ∑ y : Tuple N s, ψ y := by
  rw [gap_avg_real _ r]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  simp only [Function.update_self, Function.update_of_ne (Ne.symm hrt), hψ]
  rw [Finset.sum_ite_eq']
  simp

theorem gap_normsq (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

section Support
variable {N s : ℕ} [NeZero N] (F : Tuple N s → ℂ)
  (hF : ∀ y : Tuple N s, ¬ Function.Injective y → F y = 0)
include hF

theorem gapG_ne_zero_inj (r : Fin s) (y : Tuple N s) (h : gapG F r y ≠ 0) :
    ∀ i j : Fin s, i ≠ r → j ≠ r → y i = y j → i = j := by
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hinj : Function.Injective (Function.update y r a) := by
    by_contra hc
    exact ha (hF _ hc)
  intro i j hi hj hij
  apply hinj
  rw [Function.update_of_ne hi, Function.update_of_ne hj]
  exact hij

theorem gap_pair_of_ne (r t : Fin s) (hrt : r ≠ t) (y : Tuple N s)
    (hy : ¬ Function.Injective y) (h : conj (gapG F r y) * gapG F t y ≠ 0) : y r = y t := by
  have hr : gapG F r y ≠ 0 := by
    intro h0; apply h; rw [h0]; simp
  have ht : gapG F t y ≠ 0 := by
    intro h0; apply h; rw [h0]; simp
  have Ir := gapG_ne_zero_inj F hF r y hr
  have It := gapG_ne_zero_inj F hF t y ht
  have hy' : ∃ i j, y i = y j ∧ i ≠ j := by
    by_contra hc
    push_neg at hc
    exact hy hc
  obtain ⟨i, j, hij, hne⟩ := hy'
  by_cases hir : i = r
  · by_cases hjt : j = t
    · rw [← hir, ← hjt]; exact hij
    · exfalso
      exact hne (It i j (by rw [hir]; exact hrt) hjt hij)
  · by_cases hjr : j = r
    · by_cases hit : i = t
      · rw [← hjr, ← hit]; exact hij.symm
      · exfalso
        exact hne (It i j hit (by rw [hjr]; exact hrt) hij)
    · exfalso
      exact hne (Ir i j hir hjr hij)

theorem gap_good_card (r : Fin s) (y : Tuple N s)
    (hy : ∀ i j : Fin s, i ≠ r → j ≠ r → y i = y j → i = j) :
    (N : ℝ) - s + 1 ≤
      ((Finset.univ.filter (fun a : ZMod N => Function.Injective (Function.update y r a))).card : ℝ) := by
  have h1 := gap_bad_card r y hy
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod N)))
    (fun a : ZMod N => Function.Injective (Function.update y r a))
  rw [Finset.card_univ, ZMod.card] at h2
  have hs : 1 ≤ s := by
    have := r.isLt; omega
  have h3 : ((Finset.univ.filter (fun a : ZMod N => Function.Injective (Function.update y r a))).card : ℝ) +
      ((Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (Function.update y r a))).card : ℝ) = N := by
    exact_mod_cast h2
  have h4 : ((Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (Function.update y r a))).card : ℝ) ≤
      (s : ℝ) - 1 := by
    have : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs]; simp
    rw [← this]; exact_mod_cast h1
  linarith

/-- Diagonal term. -/
theorem gap_diag (r : Fin s) :
    ((N : ℝ) - s + 1) / N * ∑ y : Tuple N s, ‖gapG F r y‖ ^ 2 ≤
      ∑ y : Tuple N s, (if Function.Injective y then ‖gapG F r y‖ ^ 2 else 0) := by
  rw [gap_avg_real (fun y => if Function.Injective y then ‖gapG F r y‖ ^ 2 else 0) r]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [div_mul_eq_mul_div, one_div_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hN.le
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  simp only [gapG_update]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases h0 : gapG F r y = 0
  · rw [h0]; simp
  · have hc := gap_good_card F hF r y (gapG_ne_zero_inj F hF r y h0)
    have : 0 ≤ ‖gapG F r y‖ ^ 2 := sq_nonneg _
    nlinarith

theorem gap_bad_bound (r t : Fin s) (hrt : r ≠ t) :
    ‖∑ y : Tuple N s, (if Function.Injective y then 0 else conj (gapG F r y) * gapG F t y)‖ ≤
      (1 / (2 * (N : ℝ))) * (∑ y : Tuple N s, ‖gapG F r y‖ ^ 2 + ∑ y : Tuple N s, ‖gapG F t y‖ ^ 2) := by
  have hpt : ∀ y : Tuple N s,
      ‖(if Function.Injective y then 0 else conj (gapG F r y) * gapG F t y)‖ ≤
        (if y r = y t then ‖gapG F r y‖ ^ 2 else 0) / 2 +
          (if y r = y t then ‖gapG F t y‖ ^ 2 else 0) / 2 := by
    intro y
    by_cases hy : Function.Injective y
    · rw [if_pos hy, norm_zero]
      split_ifs <;> positivity
    · rw [if_neg hy]
      by_cases hp : conj (gapG F r y) * gapG F t y = 0
      · rw [hp, norm_zero]
        split_ifs <;> positivity
      · have he := gap_pair_of_ne F hF r t hrt y hy hp
        rw [if_pos he, if_pos he, norm_mul, Complex.norm_conj]
        nlinarith [sq_nonneg (‖gapG F r y‖ - ‖gapG F t y‖)]
  calc _ ≤ ∑ y : Tuple N s, ‖(if Function.Injective y then 0 else conj (gapG F r y) * gapG F t y)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ y : Tuple N s, ((if y r = y t then ‖gapG F r y‖ ^ 2 else 0) / 2 +
          (if y r = y t then ‖gapG F t y‖ ^ 2 else 0) / 2) := Finset.sum_le_sum (fun y _ => hpt y)
    _ = (1 / 2) * ∑ y : Tuple N s, (if y r = y t then ‖gapG F r y‖ ^ 2 else 0) +
          (1 / 2) * ∑ y : Tuple N s, (if y t = y r then ‖gapG F t y‖ ^ 2 else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro y _
        have : (y t = y r) ↔ (y r = y t) := eq_comm
        simp only [this]
        ring
    _ = _ := by
        rw [gap_eqcount r t hrt (fun y => ‖gapG F r y‖ ^ 2) (fun y b => by simp only [gapG_update]),
          gap_eqcount t r (Ne.symm hrt) (fun y => ‖gapG F t y‖ ^ 2)
            (fun y b => by simp only [gapG_update])]
        ring



/-- Main inequality: `‖(A+s)F‖² ≥ (N-2s+2)/N · Σ_r ‖G_r‖²`. -/
theorem gap_main :
    ((N : ℝ) - 2 * s + 2) / N * ∑ r : Fin s, ∑ y : Tuple N s, ‖gapG F r y‖ ^ 2 ≤
      ∑ y : Tuple N s, (if Function.Injective y then ‖∑ r : Fin s, gapG F r y‖ ^ 2 else 0) := by
  set Γ : Fin s → ℝ := fun r => ∑ y : Tuple N s, ‖gapG F r y‖ ^ 2 with hΓ
  set Q : Fin s → Fin s → ℝ := fun r t =>
    (∑ y : Tuple N s, (if Function.Injective y then conj (gapG F r y) * gapG F t y else 0)).re
    with hQ
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  -- Step A
  have hA : ∑ y : Tuple N s, (if Function.Injective y then ‖∑ r : Fin s, gapG F r y‖ ^ 2 else 0) =
      ∑ r : Fin s, ∑ t : Fin s, Q r t := by
    have e1 : ∀ y : Tuple N s,
        (if Function.Injective y then ‖∑ r : Fin s, gapG F r y‖ ^ 2 else 0) =
        ∑ r : Fin s, ∑ t : Fin s,
          ((if Function.Injective y then conj (gapG F r y) * gapG F t y else 0)).re := by
      intro y
      by_cases hy : Function.Injective y
      · simp only [if_pos hy]
        rw [← gap_normsq, map_sum, Finset.sum_mul_sum, Complex.re_sum]
        simp only [Complex.re_sum]
      · simp [hy]
    rw [Finset.sum_congr rfl (fun y _ => e1 y), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp only [hQ, Complex.re_sum]
  -- Step B
  have hB : ∀ r : Fin s, ((N : ℝ) - s + 1) / N * Γ r -
      (1 / (2 * (N : ℝ))) * ∑ t ∈ Finset.univ.erase r, (Γ r + Γ t) ≤ ∑ t : Fin s, Q r t := by
    intro r
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hrr : Q r r = ∑ y : Tuple N s, (if Function.Injective y then ‖gapG F r y‖ ^ 2 else 0) := by
      simp only [hQ, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro y _
      split_ifs
      · exact gap_normsq _
      · simp
    have h1 : ((N : ℝ) - s + 1) / N * Γ r ≤ Q r r := by
      rw [hrr]; exact gap_diag F hF r
    have h2 : ∀ t ∈ Finset.univ.erase r, -((1 / (2 * (N : ℝ))) * (Γ r + Γ t)) ≤ Q r t := by
      intro t ht
      have hrt : r ≠ t := (Finset.ne_of_mem_erase ht).symm
      have e : Q r t = (∑ y : Tuple N s, conj (gapG F r y) * gapG F t y).re -
          (∑ y : Tuple N s, (if Function.Injective y then 0 else
            conj (gapG F r y) * gapG F t y)).re := by
        simp only [hQ]
        rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro y _
        split_ifs <;> simp
      rw [e]
      have h3 := gap_cross_all_re_nonneg F r t hrt
      have h4 := gap_bad_bound F hF r t hrt
      have h5 := Complex.re_le_norm (∑ y : Tuple N s, (if Function.Injective y then 0 else
            conj (gapG F r y) * gapG F t y))
      simp only [hΓ]
      linarith
    have h6 := Finset.sum_le_sum h2
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at h6
    linarith
  -- Step C
  have hC : ∀ r : Fin s, ∑ t ∈ Finset.univ.erase r, (Γ r + Γ t) =
      ((s : ℝ) - 1) * Γ r + ((∑ t : Fin s, Γ t) - Γ r) := by
    intro r
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_erase_eq_sub (Finset.mem_univ r)]
    have hs : 1 ≤ s := by have := r.isLt; omega
    rw [Nat.cast_sub hs]
    simp
  have hsum := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hB r)
  rw [hA]
  simp only [hC] at hsum
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have key : ((N : ℝ) - 2 * s + 2) / N * ∑ r : Fin s, Γ r =
      ((N : ℝ) - s + 1) / N * ∑ r : Fin s, Γ r - (1 / (2 * (N : ℝ))) *
        (((s : ℝ) - 1) * ∑ r : Fin s, Γ r + ((s : ℝ) * ∑ t : Fin s, Γ t - ∑ r : Fin s, Γ r)) := by
    field_simp
    ring
  rw [key]
  exact hsum

end Support

theorem gap_mat_apply {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ ℂ) (v : H κ)
    (a : ι) : mat m v a = ∑ b, m a b * v b := by
  simp [mat, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Extension by zero of a vector on injective tuples. -/
noncomputable def gapExt {N s : ℕ} [NeZero N] (v : H (InjectiveTuple N s)) : Tuple N s → ℂ :=
  fun z => if h : Function.Injective z then v ⟨z, h⟩ else 0

theorem gapExt_val {N s : ℕ} [NeZero N] (v : H (InjectiveTuple N s)) (z : InjectiveTuple N s) :
    gapExt v z.val = v z := by
  unfold gapExt
  rw [dif_pos z.2]

theorem gapExt_zero {N s : ℕ} [NeZero N] (v : H (InjectiveTuple N s)) (z : Tuple N s)
    (hz : ¬ Function.Injective z) : gapExt v z = 0 := by
  unfold gapExt
  rw [dif_neg hz]

/-- Neighbours of `y` in the arrangement graph, parametrized by a position and a new value. -/
theorem gap_nbr_sum {N s : ℕ} [NeZero N] (F : Tuple N s → ℂ) (y : Tuple N s) :
    ∑ r : Fin s, ∑ a ∈ Finset.univ.erase (y r), F (Function.update y r a) =
      ∑ z : Tuple N s, (if (Finset.univ.filter (fun j => y j ≠ z j)).card = 1 then F z else 0) := by
  rw [← Finset.sum_filter]
  rw [Finset.sum_sigma']
  apply Finset.sum_bij (fun p _ => Function.update y p.1 p.2)
  · intro p hp
    obtain ⟨r, a⟩ := p
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.card_eq_one]
    refine ⟨r, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = r
    · subst hj
      rw [Function.update_self]
      exact ⟨fun _ => rfl, fun _ => fun h => hp.1 h.symm⟩
    · rw [Function.update_of_ne hj]
      exact ⟨fun h => absurd rfl h, fun h => absurd h hj⟩
  · intro p hp q hq hpq
    obtain ⟨r, a⟩ := p
    obtain ⟨r', a'⟩ := q
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hp hq
    simp only at hpq
    by_cases hrr : r = r'
    · subst hrr
      have := congrFun hpq r
      rw [Function.update_self, Function.update_self] at this
      subst this
      rfl
    · exfalso
      have := congrFun hpq r
      rw [Function.update_self, Function.update_of_ne hrr] at this
      exact hp.1 this
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨r0, hr0⟩ := Finset.card_eq_one.mp hz
    have hmem : r0 ∈ Finset.univ.filter (fun j => y j ≠ z j) := by rw [hr0]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    refine ⟨⟨r0, z r0⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and]
      exact ⟨fun h => hmem h.symm, trivial⟩
    · funext j
      simp only
      by_cases hj : j = r0
      · subst hj; rw [Function.update_self]
      · rw [Function.update_of_ne hj]
        by_contra hne
        have : j ∈ Finset.univ.filter (fun j => y j ≠ z j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hne
        rw [hr0, Finset.mem_singleton] at this
        exact hj this
  · intro p _
    rfl

theorem gap_arr_apply {N s : ℕ} [NeZero N] (v : H (InjectiveTuple N s)) (y : InjectiveTuple N s) :
    arrangement N s v y + (s : ℂ) * v y = ∑ r : Fin s, gapG (gapExt v) r y.val := by
  have hA : arrangement N s v y = ∑ z : InjectiveTuple N s,
      (if (Finset.univ.filter (fun j => y.val j ≠ z.val j)).card = 1 then (1 : ℂ) else 0) * v z :=
    gap_mat_apply _ v y
  rw [hA]
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun z : Tuple N s => Function.Injective z)
    (fun z : Tuple N s =>
      (if (Finset.univ.filter (fun j => y.val j ≠ z j)).card = 1 then gapExt v z else 0))
  have hbad : ∑ z : {z : Tuple N s // ¬ Function.Injective z},
      (if (Finset.univ.filter (fun j => y.val j ≠ z.val j)).card = 1 then gapExt v z.val else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    rw [gapExt_zero v z.val z.2]
    simp
  rw [hbad, add_zero] at hsplit
  have hgood : ∑ z : InjectiveTuple N s,
      (if (Finset.univ.filter (fun j => y.val j ≠ z.val j)).card = 1 then (1 : ℂ) else 0) * v z =
      ∑ z : {z : Tuple N s // Function.Injective z},
      (if (Finset.univ.filter (fun j => y.val j ≠ z.val j)).card = 1 then gapExt v z.val else 0) := by
    apply Finset.sum_congr rfl
    intro z _
    rw [gapExt_val]
    split_ifs <;> simp
  rw [hgood, hsplit, ← gap_nbr_sum]
  unfold gapG
  have e : ∀ r : Fin s, ∑ a : ZMod N, gapExt v (Function.update y.val r a) =
      gapExt v y.val + ∑ a ∈ Finset.univ.erase (y.val r), gapExt v (Function.update y.val r a) := by
    intro r
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (y.val r)), Function.update_eq_self]
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, gapExt_val]
  ring

/-- The spectral facts: `-s` is a lower bound, and every eigenvalue above `-s` is at least
`N-(3s-2)`. -/
theorem gap_eig {N s : ℕ} [NeZero N] (a : ℝ) (v : H (InjectiveTuple N s)) (hv0 : v ≠ 0)
    (hav : arrangement N s v = (a : ℂ) • v) :
    -(s : ℝ) ≤ a ∧ (-(s : ℝ) < a → (N : ℝ) - (3 * (s : ℝ) - 2) ≤ a) := by
  set F := gapExt v with hFdef
  have hF : ∀ y : Tuple N s, ¬ Function.Injective y → F y = 0 := fun y hy => gapExt_zero v y hy
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set Γ := ∑ r : Fin s, ∑ y : Tuple N s, ‖gapG F r y‖ ^ 2 with hΓ
  set nF := ∑ y : Tuple N s, ‖F y‖ ^ 2 with hnF
  -- pointwise eigen equation
  have hpt : ∀ y : Tuple N s, Function.Injective y →
      ∑ r : Fin s, gapG F r y = ((a + s : ℝ) : ℂ) * F y := by
    intro y hy
    have h1 := gap_arr_apply v ⟨y, hy⟩
    rw [hav] at h1
    simp only [PiLp.smul_apply, smul_eq_mul] at h1
    have hFy : F y = v ⟨y, hy⟩ := gapExt_val v ⟨y, hy⟩
    rw [← h1, hFy]
    push_cast
    ring
  -- Claim 1 and 2
  have hc1 : ∑ y : Tuple N s, conj (F y) * ∑ r : Fin s, gapG F r y = ((Γ / N : ℝ) : ℂ) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [gap_inner_G]
    rw [hΓ]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hc2 : ∑ y : Tuple N s, conj (F y) * ∑ r : Fin s, gapG F r y = (((a + s) * nF : ℝ) : ℂ) := by
    rw [hnF]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : Function.Injective y
    · rw [hpt y hy]
      have : conj (F y) * F y = ((‖F y‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
      push_cast at this ⊢
      linear_combination ((a : ℂ) + s) * this
    · rw [hF y hy]; simp
  have hc12 : Γ / N = (a + s) * nF := by
    have := hc1.symm.trans hc2
    exact_mod_cast this
  have hc3 : ∑ y : Tuple N s, (if Function.Injective y then ‖∑ r : Fin s, gapG F r y‖ ^ 2 else 0) =
      (a + s) ^ 2 * nF := by
    rw [hnF, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : Function.Injective y
    · rw [if_pos hy, hpt y hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    · rw [if_neg hy, hF y hy]; simp
  have hmain := gap_main F hF
  rw [hc3] at hmain
  -- positivity of nF
  have hnFpos : 0 < nF := by
    have : ∃ y : InjectiveTuple N s, v y ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hv0
      ext y
      simp [hc y]
    obtain ⟨y, hy⟩ := this
    have h1 : 0 < ‖F y.val‖ ^ 2 := by
      rw [hFdef, gapExt_val]; positivity
    have h2 : ‖F y.val‖ ^ 2 ≤ nF := by
      rw [hnF]
      exact Finset.single_le_sum (f := fun y => ‖F y‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ _)
    linarith
  have hΓnn : 0 ≤ Γ :=
    Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun y _ => sq_nonneg _))
  have hμ : 0 ≤ a + s := by
    have : 0 ≤ Γ / N := div_nonneg hΓnn hN.le
    rw [hc12] at this
    exact nonneg_of_mul_nonneg_left this hnFpos
  refine ⟨by linarith, ?_⟩
  intro ha
  have hμpos : 0 < a + s := by linarith
  have h1 : ((N : ℝ) - 2 * s + 2) / N * Γ = ((N : ℝ) - 2 * s + 2) * ((a + s) * nF) := by
    rw [← hc12]; ring
  rw [h1] at hmain
  have h2 : ((N : ℝ) - 2 * s + 2) * (a + s) ≤ (a + s) ^ 2 := by
    have h' : ((N : ℝ) - 2 * s + 2) * (a + s) * nF ≤ (a + s) ^ 2 * nF := by
      have := hmain
      rw [← mul_assoc] at this
      exact this
    exact le_of_mul_le_mul_right h' hnFpos
  have h3 : (N : ℝ) - 2 * s + 2 ≤ a + s := by
    by_contra hc
    push_neg at hc
    nlinarith
  linarith

end LabelSymmetricCollision215.Collision


set_option autoImplicit false

namespace LabelSymmetricCollision215.Collision
attribute [local instance] Classical.propDecidable

theorem c412_mat_apply {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ ℂ) (v : H κ)
    (a : ι) : mat m v a = ∑ b, m a b * v b := by
  simp [mat, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

theorem c412_adj {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ ℂ) :
    (mat m).adjoint = mat m.conjTranspose := by
  unfold mat
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rfl

/-- The Gram entries of the deletion matrix. -/
theorem c412_gram (N s : ℕ) [NeZero N] (i y : InjectiveTuple N s) :
    ∑ z : Deleted N s,
      star (if ∀ j : {j : Fin s // j ≠ z.1}, z.2.val j = i.val j.val then (1 : ℂ) else 0) *
      (if ∀ j : {j : Fin s // j ≠ z.1}, z.2.val j = y.val j.val then (1 : ℂ) else 0) =
    (if (Finset.univ.filter (fun j => i.val j ≠ y.val j)).card = 1 then 1 else 0) +
      (if i = y then (s : ℂ) else 0) := by
  rw [Fintype.sum_sigma]
  have hinner : ∀ r : Fin s,
      (∑ z : {z : ({j : Fin s // j ≠ r} → ZMod N) // Function.Injective z},
        star (if ∀ j : {j : Fin s // j ≠ r}, z.val j = i.val j.val then (1 : ℂ) else 0) *
        (if ∀ j : {j : Fin s // j ≠ r}, z.val j = y.val j.val then (1 : ℂ) else 0)) =
      (if ∀ j : {j : Fin s // j ≠ r}, i.val j.val = y.val j.val then 1 else 0) := by
    intro r
    let z0 : {z : ({j : Fin s // j ≠ r} → ZMod N) // Function.Injective z} :=
      ⟨fun j => i.val j.val, fun a b h => Subtype.ext (i.2 h)⟩
    rw [Finset.sum_eq_single z0]
    · simp only [z0, implies_true, if_true, star_one, one_mul]
    · intro z _ hz
      rw [if_neg, star_zero, zero_mul]
      intro h
      exact hz (Subtype.ext (funext h))
    · simp
  simp only [hinner]
  set D := Finset.univ.filter (fun j => i.val j ≠ y.val j) with hD
  have hiff : ∀ r : Fin s, (∀ j : {j : Fin s // j ≠ r}, i.val j.val = y.val j.val) ↔ D ⊆ {r} := by
    intro r
    constructor
    · intro h j hj
      simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hjr
      exact hj (h ⟨j, by simpa using hjr⟩)
    · intro h j
      by_contra hne
      have := h (show j.val ∈ D by simp [hD, hne])
      exact j.2 (by simpa using this)
  simp only [hiff]
  by_cases hiy : i = y
  · subst hiy
    have hD0 : D = ∅ := by simp [hD]
    simp [hD0]
  · rw [if_neg hiy, add_zero]
    have hne : D.Nonempty := by
      by_contra h0
      apply hiy
      apply Subtype.ext
      funext j
      by_contra hj
      exact h0 ⟨j, by simp [hD, hj]⟩
    by_cases h1 : D.card = 1
    · obtain ⟨r0, hr0⟩ := Finset.card_eq_one.1 h1
      rw [if_pos h1, hr0]
      simp only [Finset.singleton_subset_iff, Finset.mem_singleton]
      rw [Finset.sum_ite_eq]; simp
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg]
      intro hsub
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      have : 0 < D.card := Finset.card_pos.2 hne
      omega

theorem c412_hop (N s : ℕ) [NeZero N] :
    (deletion N s).adjoint.comp (deletion N s) =
      arrangement N s + (s : ℂ) • ContinuousLinearMap.id ℂ _ := by
  let Dm : Matrix (Deleted N s) (InjectiveTuple N s) ℂ := fun z y =>
    if ∀ j : {j : Fin s // j ≠ z.1}, z.2.val j = y.val j.val then 1 else 0
  have hdel : deletion N s = mat Dm := rfl
  let Am : Matrix (InjectiveTuple N s) (InjectiveTuple N s) ℂ := fun y z =>
    if (Finset.univ.filter (fun j => y.val j ≠ z.val j)).card = 1 then 1 else 0
  have harr : arrangement N s = mat Am := rfl
  rw [hdel, harr, c412_adj]
  ext1 v
  ext i
  rw [ContinuousLinearMap.comp_apply, c412_mat_apply]
  simp only [c412_mat_apply, Matrix.conjTranspose_apply]
  rw [ContinuousLinearMap.add_apply, PiLp.add_apply, c412_mat_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
    smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : (s : ℂ) * v i = ∑ y, (if i = y then (s : ℂ) else 0) * v y := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [this, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← add_mul, ← c412_gram N s i y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- Spectral gap of `D*D` on the orthogonal complement of `ker D`. -/
theorem c412_gap (N s : ℕ) [NeZero N] (hs : 1 ≤ s) (hN : 2 * s ≤ N)
    (z : H (InjectiveTuple N s))
    (hz : ∀ w : H (InjectiveTuple N s), deletion N s w = 0 → inner ℂ w z = 0) :
    ((N : ℝ) - 2 * s + 2) * ‖z‖ ^ 2 ≤ ‖deletion N s z‖ ^ 2 := by
  set Dl := deletion N s with hDl
  set T := Dl.adjoint.comp Dl with hTdef
  have hT : (T : H (InjectiveTuple N s) →ₗ[ℂ] H (InjectiveTuple N s)).IsSymmetric := by
    intro x y
    simp only [hTdef, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hn : Module.finrank ℂ (H (InjectiveTuple N s)) =
      Module.finrank ℂ (H (InjectiveTuple N s)) := rfl
  set b := hT.eigenvectorBasis hn with hb_def
  set μ := hT.eigenvalues hn with hμ_def
  have hb : ∀ i, T (b i) = ((μ i : ℝ) : ℂ) • b i := fun i => hT.apply_eigenvectorBasis hn i
  have h2 : ∀ a : ℝ, Eigen N s a → -(s : ℝ) ≤ a :=
    fun a ⟨v, hv0, hav⟩ => (gap_eig a v hv0 hav).1
  have h5 : ∀ a : ℝ, Eigen N s a → -(s : ℝ) < a → (N : ℝ) - (3 * (s : ℝ) - 2) ≤ a :=
    fun a ⟨v, hv0, hav⟩ ha => (gap_eig a v hv0 hav).2 ha
  have hA : ∀ i, arrangement N s (b i) = (((μ i - s : ℝ)) : ℂ) • b i := by
    intro i
    have h := hb i
    rw [hTdef, c412_hop] at h
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply] at h
    rw [Complex.ofReal_sub, sub_smul, ← h]
    simp
  have hEig : ∀ i, Eigen N s (μ i - s) := fun i =>
    ⟨b i, fun h0 => by simpa [h0] using b.orthonormal.1 i, hA i⟩
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => by have := h2 _ (hEig i); linarith
  have hμgap : ∀ i, 0 < μ i → (N : ℝ) - 2 * s + 2 ≤ μ i := by
    intro i hi
    have := h5 _ (hEig i) (by linarith)
    linarith
  -- components along the kernel vanish
  have hker : ∀ i, μ i = 0 → inner ℂ (b i) z = 0 := by
    intro i hi
    apply hz
    have hTb : T (b i) = 0 := by rw [hb i, hi]; simp
    have : ‖Dl (b i)‖ ^ 2 = 0 := by
      have e : (inner ℂ (b i) (T (b i)) : ℂ) = ((‖Dl (b i)‖ ^ 2 : ℝ) : ℂ) := by
        rw [hTdef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
          inner_self_eq_norm_sq_to_K]
        simp
      rw [hTb, inner_zero_right] at e
      exact_mod_cast e.symm
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    exact norm_eq_zero.mp this
  -- expansions in the eigenbasis
  have hnorm : ‖z‖ ^ 2 = ∑ i, ‖inner ℂ (b i) z‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right]
  have hDz : ‖Dl z‖ ^ 2 = ∑ i, μ i * ‖inner ℂ (b i) z‖ ^ 2 := by
    have e1 : ((‖Dl z‖ ^ 2 : ℝ) : ℂ) = inner ℂ z (T z) := by
      rw [hTdef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      simp
    have e2 : inner ℂ z (T z) = ∑ i, inner ℂ z (b i) * inner ℂ (b i) (T z) :=
      (b.sum_inner_mul_inner z (T z)).symm
    have e3 : ∀ i, inner ℂ (b i) (T z) = ((μ i : ℝ) : ℂ) * inner ℂ (b i) z := by
      intro i
      have := hT (b i) z
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [← this, hb i, inner_smul_left, Complex.conj_ofReal]
    have e4 : ∀ i, inner ℂ z (b i) * (((μ i : ℝ) : ℂ) * inner ℂ (b i) z) =
        ((μ i * ‖inner ℂ (b i) z‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      rw [← inner_conj_symm z (b i)]
      push_cast
      rw [← Complex.mul_conj', mul_comm (starRingEnd ℂ _) _]
      ring
    have : ((‖Dl z‖ ^ 2 : ℝ) : ℂ) = ((∑ i, μ i * ‖inner ℂ (b i) z‖ ^ 2 : ℝ) : ℂ) := by
      rw [e1, e2]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      rw [e3 i]
      have := e4 i
      push_cast at this
      exact this
    exact_mod_cast this
  rw [hnorm, hDz, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases eq_or_lt_of_le (hμ0 i) with h0 | hpos
  · rw [hker i h0.symm, norm_zero]
    simp
  · exact mul_le_mul_of_nonneg_right (hμgap i hpos) (sq_nonneg _)


/-- The tuple with `a` in position `r` and `w` elsewhere. -/
def c412_ext {N s : ℕ} (r : Fin s) (w : {j : Fin s // j ≠ r} → ZMod N) (a : ZMod N) :
    Tuple N s :=
  fun j => if h : j = r then a else w ⟨j, h⟩

lemma c412_ext_update {N s : ℕ} (r : Fin s) (w : {j : Fin s // j ≠ r} → ZMod N) (a : ZMod N) :
    c412_ext r w a = Function.update (c412_ext r w 0) r a := by
  funext j
  by_cases h : j = r
  · subst h
    simp [c412_ext]
  · simp [c412_ext, h, Function.update_of_ne h]

/-- Free tensors vanish on non-injective tuples. -/
lemma c412_F_zero {N s : ℕ} [NeZero N] (x : H (Tuple N s)) (hx : x ∈ freeTensor N s)
    (y : Tuple N s) (hy : ¬ Function.Injective y) : x y = 0 := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y', rfl⟩ := hv
    have hne : y ≠ y'.val := fun h => hy (h ▸ y'.2)
    simp [basis, hne]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

/-- Vectors orthogonal to the free tensors vanish on injective tuples. -/
lemma c412_Fperp_zero {N s : ℕ} [NeZero N] (c : H (Tuple N s)) (hc : c ∈ (freeTensor N s)ᗮ)
    (y : Tuple N s) (hy : Function.Injective y) : c y = 0 := by
  have hmem : basis y ∈ freeTensor N s := Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
  have h := (Submodule.mem_orthogonal _ _).mp hc _ hmem
  simpa [basis, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using h

/-- Vectors of `W` have vanishing sums along each coordinate. -/
lemma c412_W_sum {N s : ℕ} [NeZero N] (x : H (Tuple N s)) (hx : x ∈ wTensor N s)
    (r : Fin s) (y : Tuple N s) : ∑ a : ZMod N, x (Function.update y r a) = 0 := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u, hu, rfl⟩ := hv
    have hsum : ∑ a : ZMod N, u r a = 0 := by
      have h := hu r
      simp only [zeroSum, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at h
      have h2 := c412_mat_apply (fun (_ : Unit) (_ : ZMod N) => (1 / (Real.sqrt N : ℂ))) (u r) ()
      rw [h] at h2
      simp only [PiLp.zero_apply] at h2
      rw [← Finset.mul_sum] at h2
      have hN : (1 / (Real.sqrt N : ℂ)) ≠ 0 := by
        have : (0 : ℝ) < Real.sqrt N :=
          Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
        simp only [one_div, ne_eq, inv_eq_zero, Complex.ofReal_eq_zero]
        exact this.ne'
      exact (mul_eq_zero.mp h2.symm).resolve_left hN
    simp only [PiLp.toLp_apply, WithLp.ofLp_toLp]
    have e : ∀ a : ZMod N, ∏ r', u r' (Function.update y r a r') =
        u r a * ∏ r' ∈ Finset.univ.erase r, u r' (y r') := by
      intro a
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
      simp only [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro r' hr'
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
    simp_rw [e]
    rw [← Finset.sum_mul, hsum, zero_mul]
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [PiLp.add_apply]
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  | smul c a _ ha =>
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ha, mul_zero]

/-- The number of values making `ext r w a` non-injective is at most `s − 1`. -/
lemma c412_card_bad {N s : ℕ} [NeZero N] (r : Fin s) (w : {j : Fin s // j ≠ r} → ZMod N)
    (hw : Function.Injective w) :
    (Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (c412_ext r w a))).card ≤ s - 1 := by
  have hsub : Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (c412_ext r w a)) ⊆
      Finset.univ.image w := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    by_contra hna
    push_neg at hna
    apply ha
    intro i j hij
    by_cases hi : i = r <;> by_cases hj : j = r
    · rw [hi, hj]
    · exfalso
      simp only [c412_ext, hi, hj, dif_pos, dif_neg, not_false_eq_true] at hij
      exact hna ⟨j, hj⟩ hij.symm
    · exfalso
      simp only [c412_ext, hi, hj, dif_pos, dif_neg, not_false_eq_true] at hij
      exact hna ⟨i, hi⟩ hij
    · simp only [c412_ext, hi, hj, dif_neg, not_false_eq_true] at hij
      have := hw hij
      simpa using this
  calc (Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (c412_ext r w a))).card
      ≤ (Finset.univ.image w).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset {j : Fin s // j ≠ r}).card := Finset.card_image_le
    _ = s - 1 := by
      rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]


/-- The deletion map on a vector supported on injective tuples. -/
lemma c412_D_apply {N s : ℕ} [NeZero N] (z : H (Tuple N s))
    (hz : ∀ y : Tuple N s, ¬ Function.Injective y → z y = 0) (t : Deleted N s) :
    deletion N s (WithLp.toLp 2 (fun y : InjectiveTuple N s => z y.val)) t =
      ∑ a : ZMod N, z (c412_ext t.1 t.2.val a) := by
  obtain ⟨r, w⟩ := t
  let Dm : Matrix (Deleted N s) (InjectiveTuple N s) ℂ := fun z y =>
    if ∀ j : {j : Fin s // j ≠ z.1}, z.2.val j = y.val j.val then 1 else 0
  have hdel : deletion N s = mat Dm := rfl
  rw [hdel, c412_mat_apply]
  simp only [PiLp.toLp_apply, WithLp.ofLp_toLp]
  have key : ∀ y : InjectiveTuple N s, Dm ⟨r, w⟩ y * z y.val =
      ∑ a : ZMod N, (if y.val = c412_ext r w.val a then z (c412_ext r w.val a) else 0) := by
    intro y
    rw [Finset.sum_eq_single (y.val r)]
    · by_cases h : ∀ j : {j : Fin s // j ≠ r}, w.val j = y.val j.val
      · have he : y.val = c412_ext r w.val (y.val r) := by
          funext j
          by_cases hj : j = r
          · subst hj
            simp [c412_ext]
          · simp [c412_ext, hj, h ⟨j, hj⟩]
        have hD : Dm ⟨r, w⟩ y = 1 := if_pos h
        rw [hD, one_mul, if_pos he, ← he]
      · have he : y.val ≠ c412_ext r w.val (y.val r) := by
          intro he
          apply h
          intro j
          rw [he]
          simp [c412_ext, j.2]
        have hD : Dm ⟨r, w⟩ y = 0 := if_neg h
        rw [hD, zero_mul, if_neg he]
    · intro a _ ha
      rw [if_neg]
      intro he
      apply ha
      rw [he]
      simp [c412_ext]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [key]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hinj : Function.Injective (c412_ext r w.val a)
  · rw [Finset.sum_eq_single ⟨c412_ext r w.val a, hinj⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Subtype.ext h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [hz _ hinj]
    simp

/-- Each tuple arises from at most two (deleted position, value) pairs. -/
lemma c412_fiber {N s : ℕ} [NeZero N] (x : Tuple N s) :
    ((Finset.univ.filter (fun p : Deleted N s × ZMod N =>
        ¬ Function.Injective (c412_ext p.1.1 p.1.2.val p.2))).filter
      (fun p => c412_ext p.1.1 p.1.2.val p.2 = x)).card ≤ 2 := by
  set R := Finset.univ.filter (fun r : Fin s => (∃ j, j ≠ r ∧ x j = x r) ∧
    ∀ i i', i ≠ r → i' ≠ r → x i = x i' → i = i') with hR
  have hR2 : R.card ≤ 2 := by
    rcases R.eq_empty_or_nonempty with h0 | ⟨r1, hr1⟩
    · rw [h0]
      simp
    · have hr1' := (Finset.mem_filter.mp hr1).2
      obtain ⟨⟨j1, hj1, hx1⟩, -⟩ := hr1'
      have hsub : R ⊆ {r1, j1} := by
        intro r hr
        have hr' := (Finset.mem_filter.mp hr).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hne
        push_neg at hne
        have := hr'.2 j1 r1 (fun h => hne.2 h.symm) (fun h => hne.1 h.symm) hx1
        exact hj1 this
      calc R.card ≤ ({r1, j1} : Finset (Fin s)).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
  refine le_trans (Finset.card_le_card_of_injOn (fun p => p.1.1) ?_ ?_) hR2
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at hp
    obtain ⟨hni, hx⟩ := hp
    obtain ⟨⟨r, w⟩, a⟩ := p
    simp only at hni hx ⊢
    simp only [hR, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    have hrest : ∀ i i', i ≠ r → i' ≠ r → x i = x i' → i = i' := by
      intro i i' hi hi' hii
      rw [← hx] at hii
      simp only [c412_ext, hi, hi', dif_neg, not_false_eq_true] at hii
      have := w.2 hii
      simpa using this
    refine ⟨?_, hrest⟩
    rw [hx] at hni
    by_contra hno
    push_neg at hno
    apply hni
    intro i i' hii
    by_cases hi : i = r <;> by_cases hi' : i' = r
    · rw [hi, hi']
    · exact absurd (hii ▸ rfl : x i' = x i) (fun h => hno i' hi' (by rw [← hi]; exact h))
    · exact absurd hii (fun h => hno i hi (by rw [← hi']; exact h))
    · exact hrest i i' hi hi' hii
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at hp hq
    obtain ⟨⟨r, w⟩, a⟩ := p
    obtain ⟨⟨r', w'⟩, a'⟩ := q
    simp only at hpq hp hq
    subst hpq
    have hw : w = w' := by
      apply Subtype.ext
      funext j
      have h1 := congrFun hp.2 j.val
      have h2 := congrFun hq.2 j.val
      simp only [c412_ext, j.2, dif_neg, not_false_eq_true] at h1 h2
      rw [h1, h2]
    have ha : a = a' := by
      have h1 := congrFun hp.2 r
      have h2 := congrFun hq.2 r
      simp only [c412_ext, dif_pos] at h1 h2
      rw [h1, h2]
    subst hw
    subst ha
    rfl

end LabelSymmetricCollision215.Collision

open LabelSymmetricCollision215.Collision in
/-- Magniez–Zur, Claim 4.12, PDF 28 / printed 26. -/
theorem solution (N s : ℕ) [NeZero N] (hs : 2 ≤ s) (hN : 2*s ≤ N)
    (u : H (Tuple N s)) :
    let v := projectionError N s u
    let z := (freeTensor N s).starProjection v
    let c := v-z
    ((N : ℝ)-2*s+2) * ‖z‖^2 ≤ (2*(s : ℝ)-2) * ‖c‖^2 := by
  intro v z c
  have hs1 : 1 ≤ s := by omega
  have hIW : intersection N s ≤ wTensor N s := inf_le_right
  have hIF : intersection N s ≤ freeTensor N s := inf_le_left
  have hvdef : v = (wTensor N s).starProjection ((freeTensor N s).starProjection u) -
      (intersection N s).starProjection u := rfl
  have hvW : v ∈ wTensor N s := by
    rw [hvdef]
    exact Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _)
      (hIW (Submodule.starProjection_apply_mem _ _))
  have hIv : (intersection N s).starProjection v = 0 := by
    have e1 := Submodule.starProjection_comp_starProjection_of_le hIW
    have e2 := Submodule.starProjection_comp_starProjection_of_le hIF
    have h1 : (intersection N s).starProjection ((wTensor N s).starProjection
        ((freeTensor N s).starProjection u)) = (intersection N s).starProjection u := by
      calc (intersection N s).starProjection ((wTensor N s).starProjection
            ((freeTensor N s).starProjection u))
          = ((intersection N s).starProjection.comp (wTensor N s).starProjection)
              ((freeTensor N s).starProjection u) := rfl
        _ = (intersection N s).starProjection ((freeTensor N s).starProjection u) := by rw [e1]
        _ = ((intersection N s).starProjection.comp (freeTensor N s).starProjection) u := rfl
        _ = (intersection N s).starProjection u := by rw [e2]
    have h2 : (intersection N s).starProjection ((intersection N s).starProjection u) =
        (intersection N s).starProjection u :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
    rw [hvdef, map_sub, h1, h2, sub_self]
  have hzF : z ∈ freeTensor N s := Submodule.starProjection_apply_mem _ _
  have hcF : c ∈ (freeTensor N s)ᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hIz : (intersection N s).starProjection z = 0 := by
    have e2 := Submodule.starProjection_comp_starProjection_of_le hIF
    calc (intersection N s).starProjection z
        = ((intersection N s).starProjection.comp (freeTensor N s).starProjection) v := rfl
      _ = (intersection N s).starProjection v := by rw [e2]
      _ = 0 := hIv
  have hz0 : ∀ y : Tuple N s, ¬ Function.Injective y → z y = 0 := c412_F_zero z hzF
  have hc0 : ∀ y : Tuple N s, Function.Injective y → c y = 0 := c412_Fperp_zero c hcF
  set z' : H (InjectiveTuple N s) := WithLp.toLp 2 (fun y : InjectiveTuple N s => z y.val)
    with hz'
  -- the norms of `z` and `z'` agree
  have hnz : ‖z'‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro x hx
      have hni : ¬ Function.Injective x := fun h => hx ⟨⟨x, h⟩, rfl⟩
      simp [hz0 x hni]
    · intro y
      simp [hz']
  -- `z'` is orthogonal to the kernel of the deletion map
  have hperp : ∀ w : H (InjectiveTuple N s), deletion N s w = 0 → inner ℂ w z' = 0 := by
    intro w hw
    have hmem : injectiveEmbedding N s w ∈ intersection N s := by
      rw [← claim_4_8 N s hs1]
      exact Submodule.mem_map_of_mem (show w ∈ (deletion N s).toLinearMap.ker from hw)
    have hzperp : z ∈ (intersection N s)ᗮ :=
      (Submodule.starProjection_apply_eq_zero_iff _).mp hIz
    have h0 := Submodule.inner_right_of_mem_orthogonal hmem hzperp
    rw [← h0]
    have hι : ∀ x : Tuple N s, injectiveEmbedding N s w x =
        ∑ y : InjectiveTuple N s, (if x = y.val then (1 : ℂ) else 0) * w y := by
      intro x
      exact c412_mat_apply _ w x
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, hz', WithLp.ofLp_toLp]
    have e : ∀ x : Tuple N s, z x * star (injectiveEmbedding N s w x) =
        ∑ y : InjectiveTuple N s, if x = y.val then z y.val * star (w y) else 0 := by
      intro x
      rw [hι, star_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      split_ifs with h
      · subst h
        simp
      · simp
    simp_rw [e]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_ite_eq']
    simp
  have hgap := c412_gap N s hs1 hN z' hperp
  -- the deletion map in terms of the collision component `c`
  have hDz : ∀ t : Deleted N s, deletion N s z' t =
      -∑ a ∈ Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (c412_ext t.1 t.2.val a)),
        c (c412_ext t.1 t.2.val a) := by
    intro t
    rw [hz', c412_D_apply z hz0 t]
    have hW := c412_W_sum v hvW t.1 (c412_ext t.1 t.2.val 0)
    simp_rw [← c412_ext_update] at hW
    have hv : ∀ x : Tuple N s, v x = z x + c x := by
      intro x
      simp [c]
    simp_rw [hv, Finset.sum_add_distrib] at hW
    have hcs : ∑ a : ZMod N, c (c412_ext t.1 t.2.val a) =
        ∑ a : ZMod N, if ¬ Function.Injective (c412_ext t.1 t.2.val a) then
          c (c412_ext t.1 t.2.val a) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : Function.Injective (c412_ext t.1 t.2.val a)
      · rw [if_neg (not_not.mpr h)]
        exact hc0 _ h
      · rw [if_pos h]
    rw [Finset.sum_filter]
    linear_combination hW - hcs
  -- Cauchy–Schwarz and double counting
  have hcard : ∀ t : Deleted N s,
      ((Finset.univ.filter (fun a : ZMod N =>
        ¬ Function.Injective (c412_ext t.1 t.2.val a))).card : ℝ) ≤ (s : ℝ) - 1 := by
    intro t
    have h := c412_card_bad t.1 t.2.val t.2.2
    have : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      rw [Nat.cast_sub hs1]
      simp
    rw [← this]
    exact_mod_cast h
  have hCS : ∀ t : Deleted N s, ‖deletion N s z' t‖ ^ 2 ≤ ((s : ℝ) - 1) *
      ∑ a ∈ Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (c412_ext t.1 t.2.val a)),
        ‖c (c412_ext t.1 t.2.val a)‖ ^ 2 := by
    intro t
    rw [hDz t, norm_neg]
    set T := Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (c412_ext t.1 t.2.val a))
    calc ‖∑ a ∈ T, c (c412_ext t.1 t.2.val a)‖ ^ 2
        ≤ (∑ a ∈ T, ‖c (c412_ext t.1 t.2.val a)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (T.card : ℝ) * ∑ a ∈ T, ‖c (c412_ext t.1 t.2.val a)‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ ((s : ℝ) - 1) * ∑ a ∈ T, ‖c (c412_ext t.1 t.2.val a)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hcard t) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hDC : ∑ t : Deleted N s, ∑ a ∈ Finset.univ.filter (fun a : ZMod N =>
        ¬ Function.Injective (c412_ext t.1 t.2.val a)), ‖c (c412_ext t.1 t.2.val a)‖ ^ 2 ≤
      2 * ‖c‖ ^ 2 := by
    let g : Deleted N s × ZMod N → Tuple N s := fun p => c412_ext p.1.1 p.1.2.val p.2
    let P := Finset.univ.filter (fun p : Deleted N s × ZMod N => ¬ Function.Injective (g p))
    have e1 : ∑ t : Deleted N s, ∑ a ∈ Finset.univ.filter (fun a : ZMod N =>
        ¬ Function.Injective (c412_ext t.1 t.2.val a)), ‖c (c412_ext t.1 t.2.val a)‖ ^ 2 =
        ∑ p ∈ P, ‖c (g p)‖ ^ 2 := by
      conv_rhs => rw [Finset.sum_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_filter]
    have e2 : ∑ p ∈ P, ‖c (g p)‖ ^ 2 =
        ∑ x ∈ P.image g, (P.filter (fun p => g p = x)).card • ‖c x‖ ^ 2 :=
      Finset.sum_comp (fun x => ‖c x‖ ^ 2) g
    rw [e1, e2, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    calc ∑ x ∈ P.image g, (P.filter (fun p => g p = x)).card • ‖c x‖ ^ 2
        ≤ ∑ x ∈ P.image g, 2 * ‖c x‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro x _
          rw [nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have hf : (P.filter (fun p => g p = x)).card ≤ 2 := c412_fiber x
          exact_mod_cast hf
      _ ≤ ∑ x : Tuple N s, 2 * ‖c x‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => by positivity)
  have hD2 : ‖deletion N s z'‖ ^ 2 ≤ (2 * (s : ℝ) - 2) * ‖c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ t : Deleted N s, ‖deletion N s z' t‖ ^ 2
        ≤ ∑ t : Deleted N s, ((s : ℝ) - 1) * ∑ a ∈ Finset.univ.filter (fun a : ZMod N =>
            ¬ Function.Injective (c412_ext t.1 t.2.val a)), ‖c (c412_ext t.1 t.2.val a)‖ ^ 2 :=
          Finset.sum_le_sum (fun t _ => hCS t)
      _ = ((s : ℝ) - 1) * ∑ t : Deleted N s, ∑ a ∈ Finset.univ.filter (fun a : ZMod N =>
            ¬ Function.Injective (c412_ext t.1 t.2.val a)), ‖c (c412_ext t.1 t.2.val a)‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ((s : ℝ) - 1) * (2 * ‖c‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left hDC
          have : (1 : ℝ) ≤ s := by exact_mod_cast hs1
          linarith
      _ = (2 * (s : ℝ) - 2) * ‖c‖ ^ 2 := by ring
  rw [← hnz]
  linarith

