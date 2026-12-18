-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.lemma_4_10
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:26:55.182811+00:00
-- url     : https://prove2.me/submissions/d14bae00-4979-4904-bf53-0b50b0d0eaa1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_8f.hex_34.Def_LabelSymmetricCollision215_Collision_Specht
import Theorems.hex_d0.hex_df.Thm_LabelSymmetricCollision215_Collision_claim_4_8
import Theorems.hex_c9.hex_b6.Thm_LabelSymmetricCollision215_Collision_claim_4_9
import Theorems.hex_a3.hex_f8.Thm_LabelSymmetricCollision215_Collision_theorem_4_6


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

/-- An explicit eigenvector criterion through line sums. -/
theorem gap_eigen_of_L {N s : ℕ} [NeZero N] (F : Tuple N s → ℂ)
    (hF : ∀ y : Tuple N s, ¬ Function.Injective y → F y = 0)
    (y0 : Tuple N s) (hy0 : Function.Injective y0) (hne : F y0 ≠ 0) (c : ℝ)
    (hL : ∀ y : Tuple N s, Function.Injective y →
      ∑ r : Fin s, gapG F r y = ((c + s : ℝ) : ℂ) * F y) : Eigen N s c := by
  set v : H (InjectiveTuple N s) := WithLp.toLp 2 (fun y : InjectiveTuple N s => F y.val) with hv
  have hext : gapExt v = F := by
    funext z
    by_cases hz : Function.Injective z
    · have := gapExt_val v ⟨z, hz⟩
      rw [this]
    · rw [gapExt_zero v z hz, hF z hz]
  refine ⟨v, ?_, ?_⟩
  · intro h0
    apply hne
    have : v ⟨y0, hy0⟩ = 0 := by rw [h0]; rfl
    exact this
  · ext y
    have h1 := gap_arr_apply v y
    rw [hext, hL y.val y.2] at h1
    have hvy : v y = F y.val := rfl
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [hvy] at h1 ⊢
    push_cast at h1
    linear_combination h1

section Pairs
variable {N s : ℕ} [NeZero N]

/-- The pair labels `2r` and `2r+1`. -/
def pp (N : ℕ) {s : ℕ} (r : Fin s) : ZMod N := ((2 * r.val : ℕ) : ZMod N)
def qq (N : ℕ) {s : ℕ} (r : Fin s) : ZMod N := ((2 * r.val + 1 : ℕ) : ZMod N)

/-- The difference vector of the pair `r`. -/
noncomputable def phi (N : ℕ) {s : ℕ} (r : Fin s) (x : ZMod N) : ℂ :=
  (if x = pp N r then 1 else 0) - (if x = qq N r then 1 else 0)

theorem pp_val (hN : 2 * s ≤ N) (r : Fin s) : (pp N r).val = 2 * r.val := by
  unfold pp; apply ZMod.val_cast_of_lt; have := r.isLt; omega

theorem qq_val (hN : 2 * s ≤ N) (r : Fin s) : (qq N r).val = 2 * r.val + 1 := by
  unfold qq; apply ZMod.val_cast_of_lt; have := r.isLt; omega

theorem pp_inj (hN : 2 * s ≤ N) {r t : Fin s} (h : pp N r = pp N t) : r = t := by
  have := congrArg ZMod.val h
  rw [pp_val hN, pp_val hN] at this
  exact Fin.ext (by omega)

theorem qq_inj (hN : 2 * s ≤ N) {r t : Fin s} (h : qq N r = qq N t) : r = t := by
  have := congrArg ZMod.val h
  rw [qq_val hN, qq_val hN] at this
  exact Fin.ext (by omega)

theorem pp_ne_qq (hN : 2 * s ≤ N) (r t : Fin s) : pp N r ≠ qq N t := by
  intro h
  have := congrArg ZMod.val h
  rw [pp_val hN, qq_val hN] at this
  omega

theorem phi_sum (hN : 2 * s ≤ N) (r : Fin s) : ∑ x : ZMod N, phi N r x = 0 := by
  unfold phi
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

theorem phi_ne_zero (r : Fin s) (x : ZMod N) (h : phi N r x ≠ 0) : x = pp N r ∨ x = qq N r := by
  unfold phi at h
  by_contra hc
  push_neg at hc
  rw [if_neg hc.1, if_neg hc.2] at h
  simp at h

theorem phi_pp (hN : 2 * s ≤ N) (r : Fin s) : phi N r (pp N r) = 1 := by
  unfold phi
  rw [if_pos rfl, if_neg (pp_ne_qq hN r r)]
  simp

/-- Values in distinct pairs are distinct. -/
theorem pair_disj (hN : 2 * s ≤ N) {r t : Fin s} (hrt : r ≠ t) {x : ZMod N}
    (hx : x = pp N r ∨ x = qq N r) (hy : x = pp N t ∨ x = qq N t) : False := by
  rcases hx with rfl | rfl <;> rcases hy with h | h
  · exact hrt (pp_inj hN h)
  · exact pp_ne_qq hN r t h
  · exact pp_ne_qq hN t r h.symm
  · exact hrt (qq_inj hN h)

end Pairs

/-- Clause (i): `-s` is an eigenvalue. -/
theorem eig_bottom (N s : ℕ) [NeZero N] (hN : 2 * s ≤ N) : Eigen N s (-(s : ℝ)) := by
  let F : Tuple N s → ℂ := fun y => ∏ r : Fin s, phi N r (y r)
  have hsupp : ∀ y : Tuple N s, F y ≠ 0 → ∀ r, y r = pp N r ∨ y r = qq N r := by
    intro y hy r
    apply phi_ne_zero
    intro h0
    apply hy
    exact Finset.prod_eq_zero (Finset.mem_univ r) h0
  have hF : ∀ y : Tuple N s, ¬ Function.Injective y → F y = 0 := by
    intro y hy
    by_contra h0
    apply hy
    intro i j hij
    by_contra hne
    have hi := hsupp y h0 i
    have hj := hsupp y h0 j
    rw [hij] at hi
    exact pair_disj hN hne hi hj
  let y0 : Tuple N s := fun r => pp N r
  have hy0 : Function.Injective y0 := fun i j h => pp_inj hN h
  have hne : F y0 ≠ 0 := by
    have : F y0 = 1 := by
      apply Finset.prod_eq_one
      intro r _
      exact phi_pp hN r
    rw [this]; exact one_ne_zero
  apply gap_eigen_of_L F hF y0 hy0 hne
  intro y _
  have hG : ∀ r, gapG F r y = 0 := by
    intro r
    unfold gapG
    have e : ∀ a : ZMod N, F (Function.update y r a) =
        phi N r a * ∏ j ∈ Finset.univ.erase r, phi N j (y j) := by
      intro a
      show ∏ j : Fin s, phi N j (Function.update y r a j) = _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [e]
    rw [← Finset.sum_mul, phi_sum hN r, zero_mul]
  simp only [hG, Finset.sum_const_zero]
  push_cast
  simp

theorem gap_bad_card_eq {N s : ℕ} [NeZero N] (r : Fin s) (y : Tuple N s)
    (hy : Function.Injective y) :
    (Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (Function.update y r a))).card =
      s - 1 := by
  have heq : Finset.univ.filter (fun a : ZMod N => ¬ Function.Injective (Function.update y r a)) =
      Finset.univ.image (fun j : {j : Fin s // j ≠ r} => y j.val) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ha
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
        exact hy hij
    · rintro ⟨j, hj⟩ hinj
      have h1 : Function.update y r a r = Function.update y r a j.val := by
        rw [Function.update_self, Function.update_of_ne j.2, hj]
      exact j.2 (hinj h1).symm
  rw [heq, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  · intro i j hij
    exact Subtype.ext (hy hij)

theorem gap_good_card_eq {N s : ℕ} [NeZero N] (r : Fin s) (y : Tuple N s)
    (hy : Function.Injective y) :
    (((Finset.univ.filter (fun a : ZMod N => Function.Injective (Function.update y r a))).card : ℕ) : ℂ) =
      (N : ℂ) - s + 1 := by
  have h1 := gap_bad_card_eq r y hy
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod N)))
    (fun a : ZMod N => Function.Injective (Function.update y r a))
  rw [Finset.card_univ, ZMod.card, h1] at h2
  have hs : 1 ≤ s := by have := r.isLt; omega
  have h3 : (((Finset.univ.filter (fun a : ZMod N => Function.Injective (Function.update y r a))).card : ℕ) : ℂ) +
      ((s - 1 : ℕ) : ℂ) = N := by exact_mod_cast h2
  rw [Nat.cast_sub hs] at h3
  push_cast at h3
  linear_combination h3

/-- The last position. -/
def lastPos (s : ℕ) (hs : 1 ≤ s) : Fin s := ⟨s - 1, by omega⟩

/-- The seed vector: differences on the first `s-1` positions, free last position. -/
noncomputable def seed (N s : ℕ) [NeZero N] (hs : 1 ≤ s) (y : Tuple N s) : ℂ :=
  if Function.Injective y then ∏ k ∈ Finset.univ.erase (lastPos s hs), phi N k (y k) else 0

/-- The position-symmetrized seed. -/
noncomputable def symSeed (N s : ℕ) [NeZero N] (hs : 1 ≤ s) (y : Tuple N s) : ℂ :=
  ∑ π : Equiv.Perm (Fin s), seed N s hs (y ∘ π)

section Second
variable {N s : ℕ} [NeZero N] (hs : 1 ≤ s) (hN : 2 * s ≤ N)

theorem gapG_sum {ι : Type} [Fintype ι] (G : ι → Tuple N s → ℂ) (r : Fin s) (y : Tuple N s) :
    gapG (fun z => ∑ i, G i z) r y = ∑ i, gapG (G i) r y := by
  unfold gapG
  rw [Finset.sum_comm]

theorem gapG_comp (F : Tuple N s → ℂ) (π : Equiv.Perm (Fin s)) (r : Fin s) (y : Tuple N s) :
    gapG (fun z => F (z ∘ π)) r y = gapG F (π.symm r) (y ∘ π) := by
  unfold gapG
  apply Finset.sum_congr rfl
  intro a _
  show F ((Function.update y r a) ∘ π) = _
  rw [Function.update_comp_equiv]

theorem L_comp (F : Tuple N s → ℂ) (π : Equiv.Perm (Fin s)) (y : Tuple N s) :
    ∑ r : Fin s, gapG (fun z => F (z ∘ π)) r y = ∑ r : Fin s, gapG F r (y ∘ π) := by
  simp only [gapG_comp]
  exact Equiv.sum_comp π.symm (fun r => gapG F r (y ∘ π))

include hN in
theorem seed_last (y : Tuple N s) (hy : Function.Injective y) :
    gapG (seed N s hs) (lastPos s hs) y = ((N : ℂ) - s + 1) * seed N s hs y := by
  unfold gapG
  have e : ∀ a : ZMod N, seed N s hs (Function.update y (lastPos s hs) a) =
      if Function.Injective (Function.update y (lastPos s hs) a) then
        ∏ k ∈ Finset.univ.erase (lastPos s hs), phi N k (y k) else 0 := by
    intro a
    unfold seed
    split_ifs with h
    · apply Finset.prod_congr rfl
      intro k hk
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    · rfl
  simp only [e]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, gap_good_card_eq _ y hy]
  unfold seed
  rw [if_pos hy]

include hN in
theorem seed_other (r : Fin s) (hr : r ≠ lastPos s hs) (y : Tuple N s) (hy : Function.Injective y) :
    gapG (seed N s hs) r y = -seed N s hs (y ∘ Equiv.swap r (lastPos s hs)) := by
  set ℓ := lastPos s hs with hℓ
  have hrmem : r ∈ Finset.univ.erase ℓ := Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩
  set C := ∏ k ∈ (Finset.univ.erase ℓ).erase r, phi N k (y k) with hC
  have hyswap : Function.Injective (y ∘ Equiv.swap r ℓ) := hy.comp (Equiv.injective _)
  have hrhs : seed N s hs (y ∘ Equiv.swap r ℓ) = phi N r (y ℓ) * C := by
    unfold seed
    rw [if_pos hyswap, ← Finset.mul_prod_erase _ _ hrmem]
    simp only [Function.comp_apply, Equiv.swap_apply_left]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    have hk1 : k ≠ r := Finset.ne_of_mem_erase hk
    have hk2 : k ≠ ℓ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  have hlhs : ∀ a : ZMod N, seed N s hs (Function.update y r a) =
      (if Function.Injective (Function.update y r a) then phi N r a else 0) * C := by
    intro a
    unfold seed
    split_ifs with h
    · rw [← Finset.mul_prod_erase _ _ hrmem, Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro k hk
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    · simp
  unfold gapG
  simp only [hlhs]
  rw [← Finset.sum_mul, hrhs]
  by_cases hC0 : C = 0
  · rw [hC0]; simp
  · have hpair : ∀ k ∈ (Finset.univ.erase ℓ).erase r, y k = pp N k ∨ y k = qq N k := by
      intro k hk
      apply phi_ne_zero
      intro h0
      exact hC0 (Finset.prod_eq_zero hk h0)
    have hpt : ∀ a : ZMod N,
        (if Function.Injective (Function.update y r a) then phi N r a else 0) =
          phi N r a - (if a = y ℓ then phi N r a else 0) := by
      intro a
      by_cases hφ : phi N r a = 0
      · rw [hφ]; simp
      · have ha := phi_ne_zero r a hφ
        by_cases hay : a = y ℓ
        · rw [if_pos hay, sub_self, if_neg]
          intro hinj
          have h1 : Function.update y r a r = Function.update y r a ℓ := by
            rw [Function.update_self, Function.update_of_ne (Ne.symm hr), hay]
          exact hr (hinj h1)
        · rw [if_neg hay, sub_zero, if_pos]
          intro i j hij
          by_contra hne
          by_cases hi : i = r <;> by_cases hj : j = r
          · exact hne (hi.trans hj.symm)
          · rw [hi, Function.update_self, Function.update_of_ne hj] at hij
            by_cases hjl : j = ℓ
            · rw [hjl] at hij; exact hay hij
            · have hjm : j ∈ (Finset.univ.erase ℓ).erase r :=
                Finset.mem_erase.mpr ⟨hj, Finset.mem_erase.mpr ⟨hjl, Finset.mem_univ j⟩⟩
              have := hpair j hjm
              rw [← hij] at this
              exact pair_disj hN hj this ha
          · rw [hj, Function.update_self, Function.update_of_ne hi] at hij
            by_cases hil : i = ℓ
            · rw [hil] at hij; exact hay hij.symm
            · have him : i ∈ (Finset.univ.erase ℓ).erase r :=
                Finset.mem_erase.mpr ⟨hi, Finset.mem_erase.mpr ⟨hil, Finset.mem_univ i⟩⟩
              have := hpair i him
              rw [hij] at this
              exact pair_disj hN hi this ha
          · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij
            exact hne (hy hij)
    simp only [hpt]
    rw [Finset.sum_sub_distrib, phi_sum hN r, Finset.sum_ite_eq']
    simp

include hN in
theorem L_seed (y : Tuple N s) (hy : Function.Injective y) :
    ∑ r : Fin s, gapG (seed N s hs) r y = ((N : ℂ) - s + 1) * seed N s hs y -
      ∑ r ∈ Finset.univ.erase (lastPos s hs), seed N s hs (y ∘ Equiv.swap r (lastPos s hs)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (lastPos s hs)), seed_last hs hN y hy]
  have h2 : ∑ r ∈ Finset.univ.erase (lastPos s hs), gapG (seed N s hs) r y =
      ∑ r ∈ Finset.univ.erase (lastPos s hs), -seed N s hs (y ∘ Equiv.swap r (lastPos s hs)) := by
    apply Finset.sum_congr rfl
    intro r hr
    exact seed_other hs hN r (Finset.ne_of_mem_erase hr) y hy
  rw [h2, Finset.sum_neg_distrib]
  ring

include hN in
theorem L_symSeed (y : Tuple N s) (hy : Function.Injective y) :
    ∑ r : Fin s, gapG (symSeed N s hs) r y = ((N : ℂ) - 2 * s + 2) * symSeed N s hs y := by
  have e1 : ∀ r, gapG (symSeed N s hs) r y =
      ∑ π : Equiv.Perm (Fin s), gapG (fun z => seed N s hs (z ∘ π)) r y := by
    intro r
    unfold symSeed gapG
    rw [Finset.sum_comm]
  simp only [e1]
  rw [Finset.sum_comm]
  simp only [L_comp]
  have e2 : ∀ π : Equiv.Perm (Fin s), ∑ r : Fin s, gapG (seed N s hs) r (y ∘ π) =
      ((N : ℂ) - s + 1) * seed N s hs (y ∘ π) -
        ∑ r ∈ Finset.univ.erase (lastPos s hs),
          seed N s hs (y ∘ ⇑(π * Equiv.swap r (lastPos s hs))) := by
    intro π
    rw [L_seed hs hN (y ∘ π) (hy.comp π.injective)]
    rfl
  simp only [e2]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have e3 : ∀ r : Fin s, ∑ π : Equiv.Perm (Fin s),
      seed N s hs (y ∘ ⇑(π * Equiv.swap r (lastPos s hs))) = symSeed N s hs y := by
    intro r
    unfold symSeed
    exact Equiv.sum_comp (Equiv.mulRight (Equiv.swap r (lastPos s hs)))
      (fun π => seed N s hs (y ∘ ⇑π))
  simp only [e3]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hs]
  unfold symSeed
  push_cast
  ring

theorem symSeed_supp (y : Tuple N s) (hy : ¬ Function.Injective y) : symSeed N s hs y = 0 := by
  unfold symSeed
  apply Finset.sum_eq_zero
  intro π _
  unfold seed
  rw [if_neg]
  intro h
  apply hy
  have : y = (y ∘ π) ∘ π.symm := by
    funext j; simp
  rw [this]
  exact h.comp π.symm.injective

include hN in
theorem symSeed_ne : symSeed N s hs (fun k => pp N k) = 1 := by
  set ℓ := lastPos s hs
  unfold symSeed
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin s))]
  · unfold seed
    rw [if_pos]
    · apply Finset.prod_eq_one
      intro k _
      simp only [Function.comp_apply, Equiv.Perm.coe_one, id]
      exact phi_pp hN k
    · intro i j h
      exact pp_inj hN h
  · intro π _ hπ
    unfold seed
    split_ifs
    · have hk : ∃ k ∈ Finset.univ.erase ℓ, π k ≠ k := by
        by_contra hc
        push_neg at hc
        apply hπ
        have hfix : ∀ k, π k = k := by
          intro k
          by_cases hkl : k = ℓ
          · rw [hkl]
            by_contra hne
            have h1 := hc (π ℓ) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
            exact hne (π.injective h1)
          · exact hc k (Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ _⟩)
        ext k
        simp [hfix k]
      obtain ⟨k, hkm, hk⟩ := hk
      apply Finset.prod_eq_zero hkm
      simp only [Function.comp_apply]
      unfold phi
      rw [if_neg, if_neg]
      · simp
      · exact pp_ne_qq hN (π k) k
      · intro h
        exact hk (pp_inj hN h)
    · rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

end Second

/-- Clause (iv): `N-(3s-2)` is an eigenvalue. -/
theorem eig_second (N s : ℕ) [NeZero N] (hs : 1 ≤ s) (hN : 2 * s ≤ N) :
    Eigen N s ((N : ℝ) - (3 * (s : ℝ) - 2)) := by
  apply gap_eigen_of_L (symSeed N s hs) (symSeed_supp hs) (fun k => pp N k)
    (fun i j h => pp_inj hN h) (by rw [symSeed_ne hs hN]; exact one_ne_zero)
  intro y hy
  rw [L_symSeed hs hN y hy]
  push_cast
  ring

end LabelSymmetricCollision215.Collision


open scoped ComplexConjugate

namespace LabelSymmetricCollision215.Collision
attribute [local instance] Classical.propDecidable

theorem ed_mat_apply {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ ℂ) (v : H κ)
    (a : ι) : mat m v a = ∑ b, m a b * v b := by
  simp [mat, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

theorem ed_iota_apply {N s : ℕ} [NeZero N] (w : H (InjectiveTuple N s)) (y : Tuple N s) :
    injectiveEmbedding N s w y = ∑ z : InjectiveTuple N s, (if y = z.val then (1 : ℂ) else 0) * w z :=
  ed_mat_apply _ w y

theorem ed_iota_val {N s : ℕ} [NeZero N] (w : H (InjectiveTuple N s)) (y : InjectiveTuple N s) :
    injectiveEmbedding N s w y.val = w y := by
  rw [ed_iota_apply, Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    rw [if_neg]
    · simp
    · intro h; exact hz (Subtype.ext h.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ed_iota_inj {N s : ℕ} [NeZero N] :
    Function.Injective (injectiveEmbedding N s).toLinearMap := by
  intro w w' h
  ext y
  have h1 := congrArg (fun x : H (Tuple N s) => x y.val) h
  simp only [ContinuousLinearMap.coe_coe] at h1
  rw [ed_iota_val, ed_iota_val] at h1
  exact h1

theorem ed_inj_apply {N s : ℕ} [NeZero N] (σ : Equiv.Perm (ZMod N)) (w : H (InjectiveTuple N s))
    (y : InjectiveTuple N s) :
    injectiveAction N s σ w y =
      ∑ z : InjectiveTuple N s, (if y.val = σ ∘ z.val then (1 : ℂ) else 0) * w z :=
  ed_mat_apply _ w y

theorem ed_tuple_apply {N s : ℕ} [NeZero N] (σ : Equiv.Perm (ZMod N)) (x : H (Tuple N s))
    (y : Tuple N s) :
    tupleAction N s σ x y = ∑ z : Tuple N s, (if y = σ ∘ z then (1 : ℂ) else 0) * x z :=
  ed_mat_apply _ x y

/-- The tuple action is the substitution `y ↦ σ⁻¹ ∘ y`. -/
theorem ed_tuple_apply' {N s : ℕ} [NeZero N] (σ : Equiv.Perm (ZMod N)) (x : H (Tuple N s))
    (y : Tuple N s) : tupleAction N s σ x y = x (σ.symm ∘ y) := by
  rw [ed_tuple_apply, Finset.sum_eq_single (σ.symm ∘ y)]
  · rw [if_pos]
    · simp
    · funext j; simp
  · intro z _ hz
    rw [if_neg]
    · simp
    · intro h
      apply hz
      rw [h]; funext j; simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Equivariance of the embedding of injective tuples. -/
theorem ed_equivariant {N s : ℕ} [NeZero N] (σ : Equiv.Perm (ZMod N)) (w : H (InjectiveTuple N s)) :
    injectiveEmbedding N s (injectiveAction N s σ w) =
      tupleAction N s σ (injectiveEmbedding N s w) := by
  ext y
  rw [ed_tuple_apply']
  by_cases hy : Function.Injective y
  · have hy' : Function.Injective (σ.symm ∘ y) := σ.symm.injective.comp hy
    have e1 := ed_iota_val (injectiveAction N s σ w) ⟨y, hy⟩
    have e2 := ed_iota_val w ⟨σ.symm ∘ y, hy'⟩
    simp only at e1 e2
    rw [e1, e2, ed_inj_apply, Finset.sum_eq_single ⟨σ.symm ∘ y, hy'⟩]
    · rw [if_pos]
      · simp
      · funext j; simp
    · intro z _ hz
      rw [if_neg]
      · simp
      · intro h
        apply hz
        apply Subtype.ext
        simp only at h ⊢
        funext j
        have hj := congrFun h j
        simp only [Function.comp_apply] at hj ⊢
        rw [hj]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hy' : ¬ Function.Injective (σ.symm ∘ y) := by
      intro h
      apply hy
      have : y = σ ∘ (σ.symm ∘ y) := by funext j; simp
      rw [this]
      exact σ.injective.comp h
    rw [ed_iota_apply, ed_iota_apply]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro z _
      rw [if_neg]
      · simp
      · intro h; exact hy' (h ▸ z.2)
    · intro z _
      rw [if_neg]
      · simp
      · intro h; exact hy (h ▸ z.2)

theorem ed_free_inv {N s : ℕ} [NeZero N] (σ : Equiv.Perm (ZMod N)) (x : H (Tuple N s))
    (hx : x ∈ freeTensor N s) : tupleAction N s σ x ∈ freeTensor N s := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y, rfl⟩ := hv
    have hinj : Function.Injective (σ ∘ y.val) := σ.injective.comp y.2
    have e : tupleAction N s σ (basis y.val) = basis (σ ∘ y.val) := by
      ext z
      rw [ed_tuple_apply']
      simp only [basis, PiLp.toLp_apply]
      by_cases h : z = σ ∘ y.val
      · rw [if_pos h, if_pos]
        rw [h]; funext j; simp
      · rw [if_neg h, if_neg]
        intro h2
        apply h
        rw [← h2]; funext j; simp
    rw [e]
    exact Submodule.subset_span ⟨⟨σ ∘ y.val, hinj⟩, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

theorem ed_zeroSum_comp {N : ℕ} [NeZero N] (σ : Equiv.Perm (ZMod N)) (u : H (ZMod N))
    (hu : u ∈ zeroSum N) :
    (WithLp.toLp 2 (fun a => u (σ.symm a)) : H (ZMod N)) ∈ zeroSum N := by
  simp only [zeroSum, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu ⊢
  ext i
  have h1 := congrArg (fun x : H Unit => x i) hu
  simp only [PiLp.zero_apply] at h1 ⊢
  have e1 := ed_mat_apply (fun (_ : Unit) (_ : ZMod N) => (1 / (Real.sqrt N : ℂ))) u i
  have e2 := ed_mat_apply (fun (_ : Unit) (_ : ZMod N) => (1 / (Real.sqrt N : ℂ)))
    (WithLp.toLp 2 (fun a => u (σ.symm a)) : H (ZMod N)) i
  rw [e1] at h1
  rw [e2, ← h1]
  simp only [PiLp.toLp_apply]
  exact Equiv.sum_comp σ.symm (fun a => (1 / (Real.sqrt N : ℂ)) * u a)

theorem ed_w_inv {N s : ℕ} [NeZero N] (σ : Equiv.Perm (ZMod N)) (x : H (Tuple N s))
    (hx : x ∈ wTensor N s) : tupleAction N s σ x ∈ wTensor N s := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u, hu, rfl⟩ := hv
    apply Submodule.subset_span
    refine ⟨fun r => WithLp.toLp 2 (fun a => u r (σ.symm a)), fun r => ed_zeroSum_comp σ (u r) (hu r), ?_⟩
    ext y
    rw [ed_tuple_apply']
    simp only [Function.comp_apply]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

theorem ed_K_inv {N s : ℕ} [NeZero N] (σ : Equiv.Perm (ZMod N)) (x : H (Tuple N s))
    (hx : x ∈ intersection N s) : tupleAction N s σ x ∈ intersection N s :=
  ⟨ed_free_inv σ x hx.1, ed_w_inv σ x hx.2⟩

theorem ed_E_eq_ker (N s : ℕ) [NeZero N] (hs : 1 ≤ s) :
    eigenSpace N s (-(s : ℝ)) = (deletion N s).toLinearMap.ker := by
  have h := claim_4_9 N s hs
  rw [h.1, h.2]
  unfold eigenSpace
  have e : arrangement N s - (((-(s : ℝ)) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (H (InjectiveTuple N s)) =
      arrangement N s + (s : ℂ) • ContinuousLinearMap.id ℂ (H (InjectiveTuple N s)) := by
    ext x : 1
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,
      show (((-(s : ℝ)) : ℝ) : ℂ) = -(s : ℂ) by push_cast; ring, neg_smul, sub_neg_eq_add]
  rw [e]

theorem ed_eigDecomp (N s : ℕ) [NeZero N] (hs : 1 ≤ s) (hN : 2 * s ≤ N) :
    EigenDecomposition hN (-(s : ℝ)) := by
  obtain ⟨e, he⟩ := theorem_4_6 N s hs hN
  have hE : eigenSpace N s (-(s : ℝ)) = (deletion N s).toLinearMap.ker := ed_E_eq_ker N s hs
  have hmap : (eigenSpace N s (-(s : ℝ))).map (injectiveEmbedding N s).toLinearMap =
      intersection N s := by
    rw [hE]; exact claim_4_8 N s hs
  let ψ : eigenSpace N s (-(s : ℝ)) ≃ₗ[ℂ] intersection N s :=
    (Submodule.equivMapOfInjective _ ed_iota_inj (eigenSpace N s (-(s : ℝ)))).trans
      (LinearEquiv.ofEq _ _ hmap)
  have hψ : ∀ v : eigenSpace N s (-(s : ℝ)), ((ψ v : intersection N s) : H (Tuple N s)) =
      injectiveEmbedding N s (v : H (InjectiveTuple N s)) := fun v => rfl
  have hEinv : ∀ σ (v : eigenSpace N s (-(s : ℝ))),
      injectiveAction N s σ (v : H (InjectiveTuple N s)) ∈ eigenSpace N s (-(s : ℝ)) := by
    intro σ v
    have h1 : injectiveEmbedding N s (injectiveAction N s σ (v : H (InjectiveTuple N s))) ∈
        intersection N s := by
      rw [ed_equivariant, ← hψ v]
      exact ed_K_inv σ _ (ψ v).2
    rw [← hmap] at h1
    obtain ⟨w, hw, hw'⟩ := Submodule.mem_map.mp h1
    have := ed_iota_inj hw'
    rw [← this]; exact hw
  refine ⟨ψ.trans e, ?_⟩
  intro σ v
  have hK : tupleAction N s σ ((ψ v : intersection N s) : H (Tuple N s)) ∈ intersection N s :=
    ed_K_inv σ _ (ψ v).2
  have p1 : (eigenSpace N s (-(s : ℝ))).orthogonalProjectionOnto
      (injectiveAction N s σ (v : H (InjectiveTuple N s))) = ⟨_, hEinv σ v⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hEinv σ v⟩
  have p2 : (intersection N s).orthogonalProjectionOnto
      (tupleAction N s σ ((ψ v : intersection N s) : H (Tuple N s))) = ⟨_, hK⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hK⟩
  have key := he σ (ψ v)
  rw [p2] at key
  rw [p1]
  show e (ψ ⟨_, hEinv σ v⟩) = bottomAction hN σ (e (ψ v))
  rw [← key]
  congr 1
  apply Subtype.ext
  rw [hψ]
  exact ed_equivariant σ (v : H (InjectiveTuple N s))

end LabelSymmetricCollision215.Collision

open LabelSymmetricCollision215.Collision in
/-- Magniez–Zur, Lemma 4.10, PDF 26 / printed 24. -/
theorem solution (N s : ℕ) [NeZero N] (hs : 1 ≤ s) (hN : 2*s ≤ N) :
    Eigen N s (-(s : ℝ)) ∧
    (∀ a : ℝ, Eigen N s a → -(s : ℝ) ≤ a) ∧
    EigenDecomposition hN (-(s : ℝ)) ∧
    Eigen N s ((N : ℝ) - (3*(s : ℝ)-2)) ∧
    (∀ a : ℝ, Eigen N s a → -(s : ℝ) < a → (N : ℝ)-(3*(s : ℝ)-2) ≤ a) ∧
    ((N : ℝ)-(3*(s : ℝ)-2)) - (-(s : ℝ)) = (N : ℝ)-2*s+2 ∧
    ((∀ a : ℝ, Eigen N s a → a < 0 → a = -(s : ℝ)) ↔ 3*s-2 ≤ N) := by
  have h2 : ∀ a : ℝ, Eigen N s a → -(s : ℝ) ≤ a :=
    fun a ⟨v, hv0, hav⟩ => (gap_eig a v hv0 hav).1
  have h5 : ∀ a : ℝ, Eigen N s a → -(s : ℝ) < a → (N : ℝ) - (3 * (s : ℝ) - 2) ≤ a :=
    fun a ⟨v, hv0, hav⟩ ha => (gap_eig a v hv0 hav).2 ha
  have h4 := eig_second N s hs hN
  refine ⟨eig_bottom N s hN, h2, ed_eigDecomp N s hs hN, h4, h5, by ring, ?_⟩
  constructor
  · intro h
    by_contra hlt
    have hlt' : N + 2 < 3 * s := by omega
    have hneg : (N : ℝ) - (3 * (s : ℝ) - 2) < 0 := by
      have : (N : ℝ) + 2 < 3 * s := by exact_mod_cast hlt'
      linarith
    have h6 := h _ h4 hneg
    have h7 : (2 * s : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  · intro hle a ha hneg
    rcases lt_or_eq_of_le (h2 a ha) with hlt | heq
    · have h6 := h5 a ha hlt
      have h3 : (3 : ℝ) * s - 2 ≤ N := by
        have h8 : 2 ≤ 3 * s := by omega
        have h9 : ((3 * s - 2 : ℕ) : ℝ) = 3 * (s : ℝ) - 2 := by
          rw [Nat.cast_sub h8]; push_cast; ring
        have hh : ((3 * s - 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hle
        linarith
      linarith
    · exact heq.symm
