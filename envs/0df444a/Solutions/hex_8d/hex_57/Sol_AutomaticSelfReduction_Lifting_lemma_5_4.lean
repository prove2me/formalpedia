-- Prove2me | solution 1 for AutomaticSelfReduction.Lifting.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:10:47.018352+00:00
-- url     : https://prove2.me/submissions/ec47de08-d248-4dfb-9161-7b3949918fa6

import Theorems.hex_f7.hex_10.Thm_AutomaticSelfReduction_Lifting_lemma_5_3
import Theorems.hex_75.hex_3e.Thm_AutomaticSelfReduction_Lifting_lemma_5_5
import Theorems.hex_a0.hex_d4.Thm_AutomaticSelfReduction_Lifting_lemma_5_6
open AutomaticSelfReduction.Lifting
set_option linter.unusedSectionVars false
namespace L54
section SA
variable {L : Type*} [Fintype L] [DecidableEq L] {δ : ℕ}
theorem tupleProb_nonneg {p : Fin δ → L → ℝ} (hp : IsProbVectors p) (Z : Fin δ → L) :
    0 ≤ tupleProb p Z := Finset.prod_nonneg fun i _ => hp.1 i (Z i)
theorem p_le_one {p : Fin δ → L → ℝ} (hp : IsProbVectors p) (i : Fin δ) (ℓ : L) : p i ℓ ≤ 1 := by
  rw [← hp.2 i]
  exact Finset.single_le_sum (fun k _ => hp.1 i k) (Finset.mem_univ ℓ)
theorem sum_tupleProb_mul (p : Fin δ → L → ℝ) (hp : IsProbVectors p) (i : Fin δ) (g : L → ℝ) :
    ∑ Z, tupleProb p Z * g (Z i) = ∑ ℓ, p i ℓ * g ℓ := by
  classical
  have h : ∀ Z : Fin δ → L, tupleProb p Z * g (Z i) =
      ∏ j, (p j (Z j) * (if j = i then g (Z j) else 1)) := by
    intro Z
    rw [Finset.prod_mul_distrib, tupleProb, Finset.prod_ite_eq' Finset.univ i (fun j => g (Z j))]
    simp
  simp_rw [h]
  rw [← Fintype.prod_sum (fun j ℓ => p j ℓ * (if j = i then g ℓ else 1))]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, hp.2 j]
  · simp
theorem sum_tupleProb (p : Fin δ → L → ℝ) (hp : IsProbVectors p) : ∑ Z, tupleProb p Z = 1 := by
  unfold tupleProb
  rw [← Fintype.prod_sum (fun j ℓ => p j ℓ)]
  simp [hp.2]
theorem push_bool (p : Fin δ → L → ℝ) (hp : IsProbVectors p) (ℓs : L)
    (G : (Fin δ → Bool) → ℝ) :
    ∑ Z, tupleProb p Z * G (fun i => decide (Z i ≠ ℓs)) =
      ∑ y : Fin δ → Bool, (∏ i, (if y i then 1 - p i ℓs else p i ℓs)) * G y := by
  classical
  have h1 : ∀ Z : Fin δ → L, G (fun i => decide (Z i ≠ ℓs)) =
      ∑ y : Fin δ → Bool, G y * ∏ i, (if decide (Z i ≠ ℓs) = y i then (1:ℝ) else 0) := by
    intro Z
    simp_rw [Finset.prod_boole]
    rw [Finset.sum_eq_single (fun i => decide (Z i ≠ ℓs))]
    · simp
    · intro y _ hy
      rw [if_neg]
      · simp
      · intro h; apply hy; funext i; exact (h i (Finset.mem_univ _)).symm
    · simp
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h2 : ∀ Z : Fin δ → L, tupleProb p Z * (G y * ∏ i, (if decide (Z i ≠ ℓs) = y i then (1:ℝ) else 0))
      = G y * ∏ i, (p i (Z i) * (if decide (Z i ≠ ℓs) = y i then (1:ℝ) else 0)) := by
    intro Z; rw [Finset.prod_mul_distrib, tupleProb]; ring
  simp_rw [h2]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun i ℓ => p i ℓ * (if decide (ℓ ≠ ℓs) = y i then (1:ℝ) else 0))]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hs := hp.2 i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓs)] at hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓs)]
  cases hy : y i
  · simp only [ne_eq, not_true_eq_false, decide_false, ↓reduceIte, mul_one, Bool.false_eq_true]
    rw [Finset.sum_eq_zero]
    · ring
    · intro ℓ hℓ
      have : ℓ ≠ ℓs := Finset.ne_of_mem_erase hℓ
      simp [this]
  · simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero,
      zero_add]
    rw [Finset.sum_congr rfl (g := fun ℓ => p i ℓ)]
    · linarith
    · intro ℓ hℓ
      have : ℓ ≠ ℓs := Finset.ne_of_mem_erase hℓ
      simp [this]
end SA
section SB
variable {δ : ℕ}
noncomputable def Wt (r : Fin δ → ℝ) (y : Fin δ → Bool) : ℝ := ∏ i, (if y i then r i else 1 - r i)
def cnt (y : Fin δ → Bool) : ℕ := (Finset.univ.filter (fun i => y i = true)).card
theorem Wt_nonneg {r : Fin δ → ℝ} (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i ≤ 1) (y : Fin δ → Bool) :
    0 ≤ Wt r y := Finset.prod_nonneg fun i _ => by
  split_ifs
  · exact h0 i
  · linarith [h1 i]
theorem sum_Wt_mul_upd (r : Fin δ → ℝ) (i : Fin δ) (H : (Fin δ → Bool) → ℝ) :
    ∑ y, Wt r y * (if y i then 1 else 0) * H y =
      r i * ∑ y, Wt r y * H (Function.update y i true) := by
  classical
  set V : (Fin δ → Bool) → ℝ := fun y => ∏ j ∈ Finset.univ.erase i, (if y j then r j else 1 - r j)
  have hW : ∀ y, Wt r y = (if y i then r i else 1 - r i) * V y := by
    intro y; unfold Wt; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hV : ∀ y b, V (Function.update y i b) = V y := by
    intro y b; refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  set G : (Fin δ → Bool) → ℝ := fun y => V y * H (Function.update y i true)
  let e : (Fin δ → Bool) ≃ (Fin δ → Bool) :=
    { toFun := fun y => Function.update y i (!y i)
      invFun := fun y => Function.update y i (!y i)
      left_inv := fun y => by funext j; by_cases hj : j = i <;> simp [Function.update, hj]
      right_inv := fun y => by funext j; by_cases hj : j = i <;> simp [Function.update, hj] }
  have hflip : ∑ y, (if y i then (0:ℝ) else 1) * G y = ∑ y, (if y i then (1:ℝ) else 0) * G y := by
    rw [← Fintype.sum_equiv e (fun y => (if y i then (0:ℝ) else 1) * G y)
      (fun y => (if y i then (1:ℝ) else 0) * G y)]
    intro y
    simp only [e, Equiv.coe_fn_mk, G, Function.update_self, hV]
    cases y i <;> simp [Function.update_idem]
  have hR : ∑ y, Wt r y * H (Function.update y i true) = ∑ y, (if y i then (1:ℝ) else 0) * G y := by
    have : ∀ y, Wt r y * H (Function.update y i true) =
        r i * ((if y i then (1:ℝ) else 0) * G y) + (1 - r i) * ((if y i then (0:ℝ) else 1) * G y) := by
      intro y; rw [hW]; simp only [G]; cases y i <;> simp <;> ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hflip]; ring
  rw [hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hW]; simp only [G]
  cases hy : y i
  · simp
  · simp only [if_true, mul_one, one_mul]
    rw [show Function.update y i true = y by
      funext j; by_cases hj : j = i
      · subst hj; simp [hy]
      · simp [Function.update_of_ne hj]]
    ring
theorem cnt_upd_le (y : Fin δ → Bool) (i : Fin δ) : cnt (Function.update y i true) ≤ cnt y + 1 := by
  classical
  unfold cnt
  have : Finset.univ.filter (fun j => Function.update y i true j = true) ⊆
      insert i (Finset.univ.filter (fun j => y j = true)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_cases h : j = i
    · simp [h]
    · rw [Function.update_of_ne h] at hj; simp [hj]
  exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
theorem cnt_eq_sum (y : Fin δ → Bool) : (cnt y : ℝ) = ∑ i, (if y i then (1:ℝ) else 0) := by
  unfold cnt
  rw [Finset.card_filter]; push_cast; rfl
theorem bern (r : Fin δ → ℝ) (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i ≤ 1) (m M : ℕ) (hmM : m + 1 ≤ M) :
    (M : ℝ) * ∑ y, Wt r y * (if M ≤ cnt y then 1 else 0) ≤
      ((∑ i, r i) + m + 1) * ∑ y, Wt r y * (if m + 1 ≤ cnt y then 1 else 0) := by
  classical
  set Pm := ∑ y, Wt r y * (if m + 1 ≤ cnt y then (1:ℝ) else 0)
  set E := ∑ y, Wt r y * ((cnt y : ℝ) * (if m + 1 ≤ cnt y then 1 else 0))
  have hM : (M : ℝ) * ∑ y, Wt r y * (if M ≤ cnt y then 1 else 0) ≤ E := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have hw := Wt_nonneg h0 h1 y
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hw
    by_cases h : M ≤ cnt y
    · rw [if_pos h, if_pos (le_trans hmM h)]; simp; exact_mod_cast h
    · rw [if_neg h]; simp only [mul_zero]; split_ifs <;> positivity
  have hE : E = ∑ i, r i * ∑ y, Wt r y * (if m + 1 ≤ cnt (Function.update y i true) then 1 else 0) := by
    have : E = ∑ i, ∑ y, Wt r y * (if y i then 1 else 0) * (if m + 1 ≤ cnt y then (1:ℝ) else 0) := by
      simp only [E]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [cnt_eq_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [this]; exact Finset.sum_congr rfl fun i _ => sum_Wt_mul_upd r i _
  have hpt : ∀ (i : Fin δ) (y : Fin δ → Bool), (if m + 1 ≤ cnt (Function.update y i true) then (1:ℝ) else 0) ≤
      (if m + 1 ≤ cnt y then 1 else 0) + (if cnt (Function.update y i true) = m + 1 then 1 else 0) := by
    intro i y
    have := cnt_upd_le y i
    by_cases h1 : m + 1 ≤ cnt (Function.update y i true)
    · rw [if_pos h1]
      by_cases h2 : cnt (Function.update y i true) = m + 1
      · rw [if_pos h2]; split_ifs <;> norm_num
      · rw [if_neg h2, if_pos (by omega)]; norm_num
    · rw [if_neg h1]; split_ifs <;> norm_num
  have hB : ∑ i, r i * ∑ y, Wt r y * (if cnt (Function.update y i true) = m + 1 then 1 else 0) ≤
      (m + 1) * Pm := by
    have : ∑ i, r i * ∑ y, Wt r y * (if cnt (Function.update y i true) = m + 1 then (1:ℝ) else 0) =
        ∑ y, Wt r y * ((cnt y : ℝ) * (if cnt y = m + 1 then 1 else 0)) := by
      rw [Finset.sum_congr rfl fun i _ => (sum_Wt_mul_upd r i (fun y => if cnt y = m + 1 then (1:ℝ) else 0)).symm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [cnt_eq_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [this, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have hw := Wt_nonneg h0 h1 y
    by_cases h : cnt y = m + 1
    · rw [if_pos h, if_pos (le_of_eq h.symm), h]; push_cast; nlinarith
    · rw [if_neg h]; simp only [mul_zero]
      split_ifs <;> nlinarith
  have hPm0 : 0 ≤ Pm := Finset.sum_nonneg fun y _ => mul_nonneg (Wt_nonneg h0 h1 y) (by split_ifs <;> norm_num)
  calc (M : ℝ) * ∑ y, Wt r y * (if M ≤ cnt y then 1 else 0) ≤ E := hM
    _ ≤ ∑ i, r i * (Pm + ∑ y, Wt r y * (if cnt (Function.update y i true) = m + 1 then 1 else 0)) := by
        rw [hE]
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (h0 i)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hpt i y) (Wt_nonneg h0 h1 y)
    _ = (∑ i, r i) * Pm + ∑ i, r i * ∑ y, Wt r y * (if cnt (Function.update y i true) = m + 1 then 1 else 0) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (∑ i, r i) * Pm + (m + 1) * Pm := by linarith
    _ = ((∑ i, r i) + m + 1) * Pm := by ring
end SB
section MS
variable {L : Type*} [Fintype L] [DecidableEq L] {δ : ℕ}
theorem two_abs_le_sum (C₁ C₂ : Multiset L) (h : Multiset.card C₁ = Multiset.card C₂) (ℓ : L) :
    2 * Int.natAbs ((C₁.count ℓ : ℤ) - (C₂.count ℓ : ℤ)) ≤
      ∑ a ∈ (C₁ + C₂).toFinset, Int.natAbs ((C₁.count a : ℤ) - (C₂.count a : ℤ)) := by
  set s := (C₁ + C₂).toFinset
  set x : L → ℤ := fun a => (C₁.count a : ℤ) - (C₂.count a : ℤ)
  by_cases hℓ : ℓ ∈ s
  · have h1 : ∑ a ∈ s, C₁.count a = Multiset.card C₁ :=
      Multiset.sum_count_eq_card (fun a ha => by simp [s, ha])
    have h2 : ∑ a ∈ s, C₂.count a = Multiset.card C₂ :=
      Multiset.sum_count_eq_card (fun a ha => by simp [s, ha])
    have hx : ∑ a ∈ s, x a = 0 := by
      simp only [x, Finset.sum_sub_distrib]; rw [← Nat.cast_sum, ← Nat.cast_sum, h1, h2, h]; ring
    have hS : ((∑ a ∈ s, Int.natAbs (x a) : ℕ) : ℤ) = ∑ a ∈ s, |x a| := by
      push_cast; simp
    have hp : |x ℓ| + x ℓ ≤ ∑ a ∈ s, |x a| := by
      have : ∑ a ∈ s, (|x a| + x a) = ∑ a ∈ s, |x a| := by rw [Finset.sum_add_distrib, hx, add_zero]
      rw [← this]
      exact Finset.single_le_sum (f := fun a => |x a| + x a) (fun a _ => by have := neg_abs_le (x a); linarith) hℓ
    have hn : |x ℓ| - x ℓ ≤ ∑ a ∈ s, |x a| := by
      have : ∑ a ∈ s, (|x a| - x a) = ∑ a ∈ s, |x a| := by rw [Finset.sum_sub_distrib, hx, sub_zero]
      rw [← this]
      exact Finset.single_le_sum (f := fun a => |x a| - x a) (fun a _ => by have := le_abs_self (x a); linarith) hℓ
    have h5 : ((2 * Int.natAbs (x ℓ) : ℕ) : ℤ) ≤ ((∑ a ∈ s, Int.natAbs (x a) : ℕ) : ℤ) := by
      rw [hS]; push_cast
      try rw [Int.natCast_natAbs]
      rcases abs_cases (x ℓ) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith
    show 2 * Int.natAbs (x ℓ) ≤ ∑ a ∈ s, Int.natAbs (x a)
    exact_mod_cast h5
  · have h1 : C₁.count ℓ = 0 := Multiset.count_eq_zero.2 (fun hh => hℓ (by simp [s, hh]))
    have h2 : C₂.count ℓ = 0 := Multiset.count_eq_zero.2 (fun hh => hℓ (by simp [s, hh]))
    simp [h1, h2]
theorem count_diff_le (C₁ C₂ : Multiset L) (h : Multiset.card C₁ = Multiset.card C₂) (ℓ : L) :
    Int.natAbs ((C₁.count ℓ : ℤ) - (C₂.count ℓ : ℤ)) ≤ multisetDist C₁ C₂ := by
  unfold multisetDist
  rw [Nat.le_div_iff_mul_le (by norm_num), mul_comm]
  exact two_abs_le_sum C₁ C₂ h ℓ
theorem eq_of_dist_zero (C₁ C₂ : Multiset L) (h : Multiset.card C₁ = Multiset.card C₂)
    (h0 : multisetDist C₁ C₂ = 0) : C₁ = C₂ := by
  ext ℓ
  have := count_diff_le C₁ C₂ h ℓ
  rw [h0] at this
  omega
theorem exists_tuple (C : Multiset L) (h : Multiset.card C = δ) : ∃ Z : Fin δ → L, tupleMs Z = C := by
  subst h
  refine ⟨fun i => C.toList.get (Fin.cast (Multiset.length_toList C).symm i), ?_⟩
  unfold tupleMs
  rw [Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList C]
  congr 1
  apply List.ext_get <;> simp
def cntEq (ℓ : L) (Z : Fin δ → L) : ℕ := (Finset.univ.filter (fun i => Z i = ℓ)).card
theorem count_tupleMs (ℓ : L) (Z : Fin δ → L) : (tupleMs Z).count ℓ = cntEq ℓ Z := by
  unfold tupleMs cntEq
  rw [Multiset.count_map]
  rw [← Finset.filter_val, Finset.card_val]
  congr 1; ext i; simp [eq_comm]
theorem card_tupleMs (Z : Fin δ → L) : Multiset.card (tupleMs Z) = δ := by
  simp [tupleMs]
theorem cntEq_le (ℓ : L) (Z : Fin δ → L) : cntEq ℓ Z ≤ δ := by
  unfold cntEq; exact (Finset.card_filter_le _ _).trans (by simp)
theorem cntEq_add_le (ℓ ℓ' : L) (h : ℓ ≠ ℓ') (Z : Fin δ → L) : cntEq ℓ Z + cntEq ℓ' Z ≤ δ := by
  unfold cntEq
  rw [← Finset.card_union_of_disjoint]
  · exact (Finset.card_le_univ _).trans (by simp)
  · rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact h (h1.2.symm.trans h2.2)
theorem cntEq_real (ℓ : L) (Z : Fin δ → L) : (cntEq ℓ Z : ℝ) = ∑ i, (if Z i = ℓ then (1:ℝ) else 0) := by
  unfold cntEq; rw [Finset.card_filter]; push_cast; rfl
theorem nz_add (ℓ : L) (Z : Fin δ → L) :
    (∑ i, (if Z i = ℓ then (0:ℝ) else 1)) + cntEq ℓ Z = δ := by
  rw [cntEq_real, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun i _ => by split_ifs <;> norm_num)]
  simp
theorem minDisc_le (p : Fin δ → L → ℝ) (𝒞 : Set (Multiset L)) (C : Fin δ → L) (h : tupleMs C ∈ 𝒞) :
    minDisc p 𝒞 ≤ disc p C :=
  ciInf_le (Set.finite_range _).bddBelow (⟨C, h⟩ : {Z : Fin δ → L // tupleMs Z ∈ 𝒞})
theorem dist_attained (M : Multiset L) (𝒞 : Set (Multiset L)) (h : 𝒞.Nonempty) :
    ∃ C ∈ 𝒞, multisetDist M C = distToSet M 𝒞 := by
  have hne : ((fun C₂ => multisetDist M C₂) '' 𝒞).Nonempty := h.image _
  obtain ⟨C, hC, hd⟩ := Nat.sInf_mem hne
  exact ⟨C, hC, hd⟩
theorem sum_p_ne (p : Fin δ → L → ℝ) (hp : IsProbVectors p) (i : Fin δ) (ℓ : L) :
    ∑ ℓ', p i ℓ' * (if ℓ' = ℓ then (0:ℝ) else 1) = 1 - p i ℓ := by
  have hs := hp.2 i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ)] at hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ)]
  simp only [if_true, mul_zero, zero_add]
  rw [Finset.sum_congr rfl (g := fun ℓ' => p i ℓ')]
  · linarith
  · intro ℓ' hℓ'; rw [if_neg (Finset.ne_of_mem_erase hℓ')]; ring
theorem nodeError_nonneg (p : Fin δ → L → ℝ) (hp : IsProbVectors p) (𝒞 : Set (Multiset L)) :
    0 ≤ nodeError p 𝒞 :=
  Finset.sum_nonneg fun Z _ => mul_nonneg (tupleProb_nonneg hp Z) (by positivity)
theorem minDisc_le_two {Δ : ℕ} (P : Problem L Δ δ) (hCB : P.CB.Nonempty) (p : Fin δ → L → ℝ)
    (hp : IsProbVectors p) (ℓ : L) :
    minDisc p P.CB ≤ 2 * constDisc p ℓ + nodeError p P.CB := by
  have key : ∀ Z : Fin δ → L, minDisc p P.CB ≤ constDisc p ℓ +
      (∑ i, (if Z i = ℓ then (0:ℝ) else 1)) + (distToSet (tupleMs Z) P.CB : ℝ) := by
    intro Z
    obtain ⟨C, hC, hd⟩ := dist_attained (tupleMs Z) P.CB hCB
    obtain ⟨T, hT⟩ := exists_tuple C (P.CB_card C hC)
    have h1 := minDisc_le p P.CB T (hT ▸ hC)
    have h2 : disc p T ≤ constDisc p ℓ + ∑ i, (if T i = ℓ then (0:ℝ) else 1) := by
      unfold constDisc disc
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : T i = ℓ
      · rw [if_pos h, h]; simp
      · rw [if_neg h]; linarith [hp.1 i (T i), p_le_one hp i ℓ]
    have h3 := count_diff_le (tupleMs Z) C (by rw [card_tupleMs, P.CB_card C hC]) ℓ
    rw [hd, count_tupleMs, ← hT, count_tupleMs] at h3
    have h4 : (cntEq ℓ Z : ℝ) ≤ cntEq ℓ T + distToSet (tupleMs Z) P.CB := by
      have : (cntEq ℓ Z : ℤ) - cntEq ℓ T ≤ distToSet (tupleMs Z) P.CB := by
        have := Int.le_natAbs (a := (cntEq ℓ Z : ℤ) - cntEq ℓ T); omega
      have : (cntEq ℓ Z : ℤ) ≤ cntEq ℓ T + distToSet (tupleMs Z) P.CB := by linarith
      exact_mod_cast this
    have e1 := nz_add ℓ Z
    have e2 := nz_add ℓ T
    linarith
  have hsum : ∑ Z, tupleProb p Z * (∑ i, (if Z i = ℓ then (0:ℝ) else 1)) = constDisc p ℓ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold constDisc disc
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_tupleProb_mul p hp i (fun ℓ' => if ℓ' = ℓ then (0:ℝ) else 1), sum_p_ne p hp i ℓ]
  calc minDisc p P.CB = ∑ Z, tupleProb p Z * minDisc p P.CB := by
        rw [← Finset.sum_mul, sum_tupleProb p hp, one_mul]
    _ ≤ ∑ Z, tupleProb p Z * (constDisc p ℓ +
      (∑ i, (if Z i = ℓ then (0:ℝ) else 1)) + (distToSet (tupleMs Z) P.CB : ℝ)) :=
        Finset.sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left (key Z) (tupleProb_nonneg hp Z)
    _ = constDisc p ℓ + constDisc p ℓ + nodeError p P.CB := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, sum_tupleProb p hp, one_mul, hsum]; rfl
    _ = 2 * constDisc p ℓ + nodeError p P.CB := by ring
end MS
section MQ
variable {L : Type*} [Fintype L] [DecidableEq L] {δ : ℕ}
def kne (ℓ : L) (Z : Fin δ → L) : ℕ := (Finset.univ.filter (fun i => Z i ≠ ℓ)).card
theorem kne_add (ℓ : L) (Z : Fin δ → L) : kne ℓ Z + cntEq ℓ Z = δ := by
  unfold kne cntEq
  rw [add_comm, Finset.card_filter_add_card_filter_not]; simp
theorem prob_k_eq (p : Fin δ → L → ℝ) (hp : IsProbVectors p) (ℓ : L) (M : ℕ) :
    ∑ Z, tupleProb p Z * (if M ≤ kne ℓ Z then (1:ℝ) else 0) =
      ∑ y, Wt (fun i => 1 - p i ℓ) y * (if M ≤ cnt y then 1 else 0) := by
  have h := push_bool p hp ℓ (fun y => if M ≤ cnt y then (1:ℝ) else 0)
  have hk : ∀ Z : Fin δ → L, cnt (fun i => decide (Z i ≠ ℓ)) = kne ℓ Z := by
    intro Z; unfold cnt kne; congr 1; ext i; simp
  simp only [hk] at h
  rw [h]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  unfold Wt
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> ring
theorem q_bound {Δ : ℕ} (P : Problem L Δ δ) (hCB : P.CB.Nonempty) (b : ℕ) (hb : P.Dominant b)
    (p : Fin δ → L → ℝ) (hp : IsProbVectors p) (ℓs : L) (hδ : 8 * (b + 1) ≤ δ)
    (hD : constDisc p ℓs < 2 * b + 3 / 2) :
    restrictedFailure p P.CB b ℓs ≤ 2 * nodeError p P.CB := by
  classical
  set w := tupleProb p
  set Pinv := ∑ Z, w Z * (if tupleMs Z ∈ P.CB then (0:ℝ) else 1)
  have hPinv : Pinv ≤ nodeError p P.CB := by
    refine Finset.sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left ?_ (tupleProb_nonneg hp Z)
    split_ifs with h
    · positivity
    · obtain ⟨C, hC, hd⟩ := dist_attained (tupleMs Z) P.CB hCB
      have : distToSet (tupleMs Z) P.CB ≠ 0 := by
        intro h0; rw [h0] at hd
        exact h (eq_of_dist_zero _ _ (by rw [card_tupleMs, P.CB_card C hC]) hd ▸ hC)
      have : (1:ℝ) ≤ distToSet (tupleMs Z) P.CB := by exact_mod_cast Nat.one_le_iff_ne_zero.2 this
      exact this
  have hval : ∀ Z : Fin δ → L, tupleMs Z ∈ P.CB →
      (δ ≤ cntEq ℓs Z + b) ∨ (δ - b ≤ kne ℓs Z) := by
    intro Z hZ
    obtain ⟨ℓ', hℓ'⟩ := hb.2 _ hZ
    rw [count_tupleMs] at hℓ'
    by_cases he : ℓ' = ℓs
    · left; rw [← he]; exact hℓ'
    · right
      have h1 := cntEq_add_le ℓs ℓ' (Ne.symm he) Z
      have h2 := kne_add ℓs Z
      omega
  set X := ∑ Z, w Z * (if δ - b ≤ kne ℓs Z then (1:ℝ) else 0)
  set Y := ∑ Z, w Z * (if b + 1 ≤ kne ℓs Z then (1:ℝ) else 0)
  set Mid := ∑ Z, w Z * (if b + 1 ≤ kne ℓs Z ∧ kne ℓs Z < δ - b then (1:ℝ) else 0)
  have hY : Y = Mid + X := by
    simp only [Y, Mid, X]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [← mul_add]; congr 1
    by_cases h1 : δ - b ≤ kne ℓs Z
    · rw [if_pos h1, if_pos (by omega), if_neg (by omega)]; ring
    · rw [if_neg h1]; split_ifs <;> simp_all <;> omega
  have hMid : Mid ≤ Pinv := by
    refine Finset.sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left ?_ (tupleProb_nonneg hp Z)
    by_cases h : tupleMs Z ∈ P.CB
    · rw [if_pos h]
      have := hval Z h
      have h2 := kne_add ℓs Z
      rw [if_neg (by omega)]
    · rw [if_neg h]; split_ifs <;> norm_num
  have hr0 : ∀ i, 0 ≤ 1 - p i ℓs := fun i => by linarith [p_le_one hp i ℓs]
  have hr1 : ∀ i, 1 - p i ℓs ≤ 1 := fun i => by linarith [hp.1 i ℓs]
  have hB := bern (fun i => 1 - p i ℓs) hr0 hr1 b (δ - b) (by omega)
  rw [← prob_k_eq p hp ℓs, ← prob_k_eq p hp ℓs] at hB
  change ((δ - b : ℕ) : ℝ) * X ≤ ((∑ i, (1 - p i ℓs)) + b + 1) * Y at hB
  have hDs : (∑ i, (1 - p i ℓs)) = constDisc p ℓs := rfl
  rw [hDs] at hB
  have hD0 : 0 ≤ constDisc p ℓs := by
    unfold constDisc disc; exact Finset.sum_nonneg fun i _ => hr0 i
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun Z _ => mul_nonneg (tupleProb_nonneg hp Z) (by split_ifs <;> norm_num)
  have hcast : ((δ - b : ℕ) : ℝ) = (δ : ℝ) - b := by rw [Nat.cast_sub (by omega)]
  have hδr : (8 : ℝ) * (b + 1) ≤ δ := by exact_mod_cast hδ
  have h2X : 2 * X ≤ Y := by
    rw [hcast] at hB
    have hK : 0 < constDisc p ℓs + b + 1 := by positivity
    have : 2 * (constDisc p ℓs + b + 1) ≤ (δ : ℝ) - b := by linarith
    have h3 : 2 * (constDisc p ℓs + b + 1) * X ≤ (constDisc p ℓs + b + 1) * Y :=
      le_trans (mul_le_mul_of_nonneg_right this hX0) hB
    nlinarith
  have hXP : X ≤ Pinv := by linarith
  have hq : restrictedFailure p P.CB b ℓs ≤ Pinv + X := by
    unfold restrictedFailure
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun Z _ => ?_
    rw [← mul_add]
    have hw := tupleProb_nonneg hp Z
    by_cases hd : Z ∈ dominatedTuples P.CB b ℓs
    · rw [if_neg (not_not.2 hd)]; positivity
    · rw [if_pos hd]
      by_cases h : tupleMs Z ∈ P.CB
      · rw [if_pos h]
        have hnd : ¬ δ ≤ cntEq ℓs Z + b := fun hh => hd ⟨h, by rw [count_tupleMs]; exact hh⟩
        rcases hval Z h with h1 | h1
        · exact absurd h1 hnd
        · rw [if_pos h1]; simp [w]
      · rw [if_neg h]; split_ifs <;> simp [w] <;> linarith
  linarith
end MQ
theorem main_5_4 {L : Type*} [Fintype L] [DecidableEq L] {Δ δ : ℕ} (P : Problem L Δ δ)
    (hN : P.IsNormalized) (h2 : P.TwoSeparated) (b : ℕ) (hb : P.Dominant b)
    (p : Fin δ → L → ℝ) (hp : IsProbVectors p) :
    minDisc p P.CB ≤ 16 * ((b : ℝ) + 1) * nodeError p P.CB := by
  have hCB : P.CB.Nonempty := hN.2.1
  have hε0 : 0 ≤ nodeError p P.CB := nodeError_nonneg p hp _
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  obtain ⟨ℓs, hℓ⟩ := lemma_5_5 P hN b hb p hp
  by_cases hδ : δ < 8 * (b + 1)
  · have h53 := lemma_5_3 P hN h2 p hp
    have : (δ : ℝ) ≤ 8 * (b + 1) := by exact_mod_cast hδ.le
    nlinarith
  by_cases hε : 1 / 4 ≤ nodeError p P.CB
  · have hA := minDisc_le_two P hCB p hp ℓs
    nlinarith
  push Not at hε hδ
  have hD : constDisc p ℓs < 2 * b + 3 / 2 := by linarith
  have hq := q_bound P hCB b hb p hp ℓs hδ hD
  set q := restrictedFailure p P.CB b ℓs
  have hq1 : q < 1 := by linarith
  have hq0 : 0 ≤ q := by
    unfold q restrictedFailure
    exact Finset.sum_nonneg fun Z _ => tupleProb_nonneg hp Z
  have hne : Nonempty (dominatedTuples (δ := δ) P.CB b ℓs) := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have : q = 1 := by
      classical
      unfold q restrictedFailure
      rw [Finset.sum_filter, ← sum_tupleProb p hp]
      refine Finset.sum_congr rfl fun Z _ => ?_
      rw [if_pos (fun hZ => hcon.false ⟨Z, hZ⟩)]
    linarith
  have hle : minDisc p P.CB ≤ restrictedMinDisc p P.CB b ℓs :=
    le_ciInf fun C => minDisc_le p P.CB C.1 C.2.1
  have h56 := lemma_5_6 P hN h2 b ℓs p hp hq1
  have hD0 : 0 ≤ constDisc p ℓs := by
    unfold constDisc disc; exact Finset.sum_nonneg fun i _ => by linarith [p_le_one hp i ℓs]
  have hdiv : (constDisc p ℓs + b + 1) * q / (1 - q) ≤ 2 * ((constDisc p ℓs + b + 1) * q) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ (constDisc p ℓs + b + 1) * q := by positivity
    nlinarith
  have hfin : 2 * ((constDisc p ℓs + b + 1) * q) ≤ 16 * ((b : ℝ) + 1) * nodeError p P.CB := by
    have h1 : (constDisc p ℓs + b + 1) * q ≤ (constDisc p ℓs + b + 1) * (2 * nodeError p P.CB) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    nlinarith
  linarith
end L54
theorem solution {L : Type*} [Fintype L] [DecidableEq L] {Δ δ : ℕ} (P : Problem L Δ δ)
    (hN : P.IsNormalized) (h2 : P.TwoSeparated) (b : ℕ) (hb : P.Dominant b)
    (p : Fin δ → L → ℝ) (hp : IsProbVectors p) :
    minDisc p P.CB ≤ 16 * ((b : ℝ) + 1) * nodeError p P.CB :=
  L54.main_5_4 P hN h2 b hb p hp
