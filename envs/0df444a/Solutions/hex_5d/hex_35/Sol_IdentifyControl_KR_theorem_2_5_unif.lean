-- Prove2me | solution 1 for IdentifyControl.KR.theorem_2_5_unif
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:30:59.240485+00:00
-- url     : https://prove2.me/submissions/98de361e-eb53-41ef-86e3-cadfba09148e

import Theorems.hex_22.hex_30.Thm_OAI_Problem313_BiasedFourier_booleanDifference_project_energy_le
import Theorems.hex_a6.hex_00.Thm_OAI_Problem313_BiasedFourier_synthesis_fourth_bound
import Theorems.hex_d9.hex_00.Thm_OAI_Problem313_BiasedFourier_coeff_insert_eq_sqrt_mul_delta
import Theorems.hex_10.hex_43.Thm_OAI_Problem313_BiasedFourier_parseval
import Theorems.hex_74.hex_a4.Thm_OAI_Problem313_BiasedFourier_project_inner
import Theorems.hex_f4.hex_1e.Thm_OAI_Problem313_BiasedFourier_char_inner_product
import Definitions.hex_1b.hex_04.Def_IdentifyControl_KRBiased

set_option autoImplicit false

-- ===== Solutions/IC25A.lean =====
section

set_option autoImplicit false

/-! # Friedgut's junta theorem on the `p`-biased cube: the Fourier tail estimate -/

namespace IC25

open OAI OAI.Problem313 OAI.Problem313.BiasedFourier Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

lemma synth_sq {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (L : Finset (Finset ι)) (c : Finset ι → ℝ) :
    ∑ x, weight p x * (∑ S ∈ L, c S * char p S x) ^ 2 = ∑ S ∈ L, c S ^ 2 := by
  have h1 : ∀ x, weight p x * (∑ S ∈ L, c S * char p S x) ^ 2 =
      ∑ S ∈ L, ∑ T ∈ L, c S * c T * (weight p x * char p S x * char p T x) := by
    intro x
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun T _ => ?_
    ring
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun S hS => ?_
  rw [sum_comm]
  have h2 : ∀ T ∈ L, ∑ x, c S * c T * (weight p x * char p S x * char p T x) =
      if S = T then c S ^ 2 else 0 := by
    intro T _
    rw [← mul_sum, char_inner_product hp hp1]
    split_ifs with h
    · subst h; ring
    · ring
  rw [sum_congr rfl h2, sum_ite_eq L S]
  simp [hS]

lemma err_eq {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (L : Finset (Finset ι)) (g : (ι → Bool) → ℝ) :
    ∑ x, weight p x * (g x - project p L g x) ^ 2 =
      ∑ S, coeff p g S ^ 2 - ∑ S ∈ L, coeff p g S ^ 2 := by
  have hpar := parseval hp hp1 g
  have hin := project_inner p L g
  have hsq := synth_sq hp hp1 L (coeff p g)
  have hproj : ∀ x, project p L g x = ∑ S ∈ L, coeff p g S * char p S x := fun x => rfl
  have : ∀ x, weight p x * (g x - project p L g x) ^ 2 =
      weight p x * g x ^ 2 - 2 * (weight p x * g x * project p L g x) +
        weight p x * (∑ S ∈ L, coeff p g S * char p S x) ^ 2 := by
    intro x; rw [← hproj]; ring
  simp_rw [this]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hin, hsq, ← hpar]
  ring

lemma reindex (i : ι) (P : Finset ι → Prop) [DecidablePred P] (F : Finset ι → ℝ) :
    ∑ S, (if i ∈ S ∧ P S then F S else 0) =
      ∑ A, (if i ∉ A ∧ P (insert i A) then F (insert i A) else 0) := by
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun S => S.erase i) (fun A => insert i A) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    exact ⟨notMem_erase i S, by rw [insert_erase hS.1]; exact hS.2⟩
  · intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA ⊢
    exact ⟨mem_insert_self i A, hA.2⟩
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    exact insert_erase hS.1
  · intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA
    exact erase_insert hA.1
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    rw [insert_erase hS.1]

lemma incident {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (g : (ι → Bool) → ℝ) (i : ι)
    (P : Finset ι → Prop) [DecidablePred P] :
    ∑ S, (if i ∈ S ∧ P S then coeff p g S ^ 2 else 0) =
      p * (1 - p) * ∑ A, (if i ∉ A ∧ P (insert i A) then coeff p (delta i g) A ^ 2 else 0) := by
  rw [reindex, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  split_ifs with h
  · rw [coeff_insert_eq_sqrt_mul_delta hp hp1 g i A h.1, mul_pow,
      Real.sq_sqrt (by nlinarith)]
  · ring

lemma weight_eq (p : ℝ) (x : ι → Bool) : weight p x = Reindex.weight p x := rfl

lemma delta_sq_sum {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → Bool) (i : ι) :
    ∑ A, coeff p (delta i fun x => boolReal (f x)) A ^ 2 = Reindex.influence p f i := by
  rw [parseval hp hp1]
  unfold Reindex.influence
  refine sum_congr rfl fun x _ => ?_
  rw [weight_eq]
  unfold delta
  dsimp only
  cases h1 : f (Function.update x i true) <;> cases h2 : f (Function.update x i false) <;>
    simp [boolReal]

lemma infl_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → Bool) (i : ι) :
    0 ≤ Reindex.influence p f i := by
  rw [← delta_sq_sum hp hp1]
  exact sum_nonneg fun _ _ => sq_nonneg _

/-- the noise rate for which the platform's Bonami-type bound holds -/
noncomputable def rho (p : ℝ) : ℝ := Real.sqrt (p * (1 - p)) / 4

lemma rho_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : 0 < rho p := by
  unfold rho; have := Real.sqrt_pos.mpr (by nlinarith : 0 < p * (1 - p)); positivity

lemma rho_le_one {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : rho p ≤ 1 := by
  unfold rho
  have : Real.sqrt (p * (1 - p)) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  linarith

lemma low_deg {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → Bool) (i : ι) (d : ℕ)
    (L : Finset (Finset ι)) (hL : ∀ A ∈ L, A.card ≤ d) :
    ∑ A ∈ L, coeff p (delta i fun x => boolReal (f x)) A ^ 2 ≤
      rho p ^ (-2 * (d : ℝ)) * Reindex.influence p f i ^ (3 / 2 : ℝ) := by
  have h := booleanDifference_project_energy_le hp hp1 (rho p) d (rho_pos hp hp1) (rho_le_one hp hp1)
    (fun a => synthesis_fourth_bound hp hp1 a) L f i (fun S hS => by exact_mod_cast hL S hS)
  convert h using 3
  rfl

end IC25

end

-- ===== Solutions/IC25B.lean =====
section

set_option autoImplicit false

namespace IC25

open OAI OAI.Problem313 OAI.Problem313.BiasedFourier Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

lemma rpow_three_halves_le {x θ : ℝ} (hx : 0 ≤ x) (hxθ : x ≤ θ) :
    x ^ (3 / 2 : ℝ) ≤ x * Real.sqrt θ := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxθ) hx

lemma pq_le_one {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : p * (1 - p) ≤ 1 := by nlinarith

lemma per_i_total {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → Bool) (i : ι) :
    ∑ S, (if i ∈ S ∧ True then coeff p (fun x => boolReal (f x)) S ^ 2 else 0) ≤
      Reindex.influence p f i := by
  rw [incident hp hp1 _ i (fun _ => True)]
  have h1 : ∑ A, (if i ∉ A ∧ True then coeff p (delta i fun x => boolReal (f x)) A ^ 2 else 0) ≤
      Reindex.influence p f i := by
    rw [← delta_sq_sum hp hp1]
    refine sum_le_sum fun A _ => ?_
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have h0 : 0 ≤ ∑ A, (if i ∉ A ∧ True then coeff p (delta i fun x => boolReal (f x)) A ^ 2 else 0) :=
    sum_nonneg fun A _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  have h2 : 0 ≤ p * (1 - p) := by nlinarith
  calc _ ≤ 1 * ∑ A, (if i ∉ A ∧ True then coeff p (delta i fun x => boolReal (f x)) A ^ 2 else 0) :=
        mul_le_mul_of_nonneg_right (pq_le_one hp hp1) h0
    _ ≤ _ := by linarith

lemma per_i_low {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → Bool) (i : ι) (d : ℕ) :
    ∑ S, (if i ∈ S ∧ S.card ≤ d then coeff p (fun x => boolReal (f x)) S ^ 2 else 0) ≤
      rho p ^ (-2 * (d : ℝ)) * Reindex.influence p f i ^ (3 / 2 : ℝ) := by
  rw [incident hp hp1 _ i (fun S => S.card ≤ d), ← sum_filter]
  have hL := low_deg hp hp1 f i d (univ.filter fun A => i ∉ A ∧ (insert i A).card ≤ d) (by
    intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA
    exact le_trans (card_le_card (subset_insert i A)) hA.2)
  have h0 : 0 ≤ ∑ A ∈ univ.filter (fun A => i ∉ A ∧ (insert i A).card ≤ d),
      coeff p (delta i fun x => boolReal (f x)) A ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ p * (1 - p) := by nlinarith
  calc _ ≤ 1 * ∑ A ∈ univ.filter (fun A => i ∉ A ∧ (insert i A).card ≤ d),
        coeff p (delta i fun x => boolReal (f x)) A ^ 2 :=
        mul_le_mul_of_nonneg_right (pq_le_one hp hp1) h0
    _ ≤ _ := by linarith

lemma card_eq_sum (S : Finset ι) : (S.card : ℝ) = ∑ i, if i ∈ S then (1 : ℝ) else 0 := by
  rw [sum_boole]
  congr 2
  ext i; simp

/-- **Fourier tail estimate.** With `J` the set of coordinates of influence at least `θ`, the
Fourier weight of `f` outside the subsets of `J` is at most `K / d + ρ^{-2d} √θ K`. -/
theorem tail_bound {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → Bool) (K θ : ℝ) (d : ℕ)
    (hd : 0 < d) (hK : ∑ i, Reindex.influence p f i ≤ K) (hθ : 0 ≤ θ) :
    ∑ S, coeff p (fun x => boolReal (f x)) S ^ 2 -
      ∑ S ∈ (univ.filter fun i => θ ≤ Reindex.influence p f i).powerset,
        coeff p (fun x => boolReal (f x)) S ^ 2 ≤
      K / d + rho p ^ (-2 * (d : ℝ)) * Real.sqrt θ * K := by
  set J := univ.filter fun i => θ ≤ Reindex.influence p f i with hJ
  set a : Finset ι → ℝ := fun S => coeff p (fun x => boolReal (f x)) S ^ 2 with ha
  have ha0 : ∀ S, 0 ≤ a S := fun S => sq_nonneg _
  have hI0 : ∀ i, 0 ≤ Reindex.influence p f i := infl_nonneg hp hp1 f
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  -- step 0
  have e0 : ∑ S ∈ J.powerset, a S = ∑ S, if S ⊆ J then a S else 0 := by
    rw [← sum_filter]; congr 1; ext S; simp
  have e1 : ∑ S, a S - ∑ S ∈ J.powerset, a S = ∑ S, if S ⊆ J then 0 else a S := by
    rw [e0, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    split_ifs <;> ring
  show ∑ S, a S - ∑ S ∈ J.powerset, a S ≤ _
  rw [e1]
  -- step 1
  have s1 : ∑ S, (if S ⊆ J then 0 else a S) ≤
      ∑ S, (if d < S.card then a S else 0) + ∑ S, (if ¬ S ⊆ J ∧ S.card ≤ d then a S else 0) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    have := ha0 S
    by_cases h1 : S ⊆ J
    · simp only [h1, if_true, not_true_eq_false, false_and, if_false, add_zero]
      split_ifs <;> linarith
    · by_cases h2 : d < S.card
      · simp only [h1, h2, if_false, if_true, not_false_eq_true, true_and]
        split_ifs <;> linarith
      · have h3 : S.card ≤ d := by omega
        simp only [h1, h2, h3, if_false, not_false_eq_true, and_self, if_true, zero_add]
        exact le_rfl
  -- step 2: high degree
  have s2 : ∑ S, (if d < S.card then a S else 0) ≤ K / d := by
    have h1 : ∑ S, (if d < S.card then a S else 0) ≤ ∑ S, (S.card : ℝ) / d * a S := by
      refine sum_le_sum fun S _ => ?_
      split_ifs with h
      · have : (1 : ℝ) ≤ S.card / d := by
          rw [le_div_iff₀ hd', one_mul]; exact_mod_cast (by omega : d ≤ S.card)
        nlinarith [ha0 S]
      · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hd'.le) (ha0 S)
    have h2 : ∑ S, (S.card : ℝ) / d * a S = (∑ i, ∑ S, (if i ∈ S ∧ True then a S else 0)) / d := by
      have : ∀ S : Finset ι, (S.card : ℝ) / d * a S =
          (∑ i, if i ∈ S ∧ True then a S else 0) / d := by
        intro S
        rw [card_eq_sum, div_mul_eq_mul_div, sum_mul]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> simp_all
      rw [sum_congr rfl (fun S _ => this S), ← sum_div, sum_comm]
    have h3 : ∑ i, ∑ S, (if i ∈ S ∧ True then a S else 0) ≤ K :=
      le_trans (sum_le_sum fun i _ => per_i_total hp hp1 f i) hK
    rw [h2] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right h3 hd'.le)
  -- step 3: low degree outside `J`
  have s3 : ∑ S, (if ¬ S ⊆ J ∧ S.card ≤ d then a S else 0) ≤
      rho p ^ (-2 * (d : ℝ)) * Real.sqrt θ * K := by
    have h1 : ∑ S, (if ¬ S ⊆ J ∧ S.card ≤ d then a S else 0) ≤
        ∑ S, ∑ i, (if i ∉ J then (if i ∈ S ∧ S.card ≤ d then a S else 0) else 0) := by
      refine sum_le_sum fun S _ => ?_
      split_ifs with h
      · obtain ⟨i, hiS, hiJ⟩ := not_subset.mp h.1
        have hnn : ∀ j ∈ (univ : Finset ι),
            0 ≤ (if j ∉ J then (if j ∈ S ∧ S.card ≤ d then a S else 0) else 0) := by
          intro j _; split_ifs <;> first | exact ha0 S | exact le_rfl
        have := single_le_sum hnn (mem_univ i)
        calc a S = (if i ∉ J then (if i ∈ S ∧ S.card ≤ d then a S else 0) else 0) := by
              rw [if_pos hiJ, if_pos ⟨hiS, h.2⟩]
          _ ≤ _ := this
      · exact sum_nonneg fun j _ => by split_ifs <;> first | exact ha0 S | exact le_rfl
    rw [sum_comm] at h1
    have h2 : ∀ i, ∑ S, (if i ∉ J then (if i ∈ S ∧ S.card ≤ d then a S else 0) else 0) ≤
        rho p ^ (-2 * (d : ℝ)) * Real.sqrt θ * Reindex.influence p f i := by
      intro i
      have hρ : 0 ≤ rho p ^ (-2 * (d : ℝ)) := Real.rpow_nonneg (rho_pos hp hp1).le _
      by_cases hi : i ∈ J
      · simp only [hi, not_true_eq_false, if_false, sum_const_zero]
        exact mul_nonneg (mul_nonneg hρ (Real.sqrt_nonneg _)) (hI0 i)
      · simp only [hi, not_false_eq_true, if_true]
        have hlt : Reindex.influence p f i ≤ θ := by
          simp only [hJ, mem_filter, mem_univ, true_and, not_le] at hi; exact hi.le
        calc _ ≤ rho p ^ (-2 * (d : ℝ)) * Reindex.influence p f i ^ (3 / 2 : ℝ) := per_i_low hp hp1 f i d
          _ ≤ rho p ^ (-2 * (d : ℝ)) * (Reindex.influence p f i * Real.sqrt θ) :=
            mul_le_mul_of_nonneg_left (rpow_three_halves_le (hI0 i) hlt) hρ
          _ = _ := by ring
    calc _ ≤ _ := h1
      _ ≤ ∑ i, rho p ^ (-2 * (d : ℝ)) * Real.sqrt θ * Reindex.influence p f i := sum_le_sum fun i _ => h2 i
      _ = rho p ^ (-2 * (d : ℝ)) * Real.sqrt θ * ∑ i, Reindex.influence p f i := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hK
          (mul_nonneg (Real.rpow_nonneg (rho_pos hp hp1).le _) (Real.sqrt_nonneg _))
  linarith

end IC25

end

-- ===== Solutions/IC25C.lean =====
section

set_option autoImplicit false

namespace IC25

open OAI OAI.Problem313 OAI.Problem313.BiasedFourier Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

lemma weight_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (x : ι → Bool) : 0 ≤ weight p x := by
  unfold weight
  refine prod_nonneg fun i _ => ?_
  unfold scalarWeight; split_ifs <;> linarith

lemma project_local (p : ℝ) (J : Finset ι) (g : (ι → Bool) → ℝ) (x y : ι → Bool)
    (hxy : ∀ j ∈ J, x j = y j) : project p J.powerset g x = project p J.powerset g y := by
  unfold project
  refine sum_congr rfl fun S hS => ?_
  congr 1
  unfold char
  refine prod_congr rfl fun i hi => ?_
  rw [hxy i (mem_powerset.mp hS hi)]

/-- **Friedgut's junta theorem on the cube** (quantitative form). -/
theorem cube_junta {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → Bool) (K θ : ℝ) (d : ℕ)
    (hd : 0 < d) (hK : ∑ i, Reindex.influence p f i ≤ K) (hθ : 0 < θ) :
    ∃ J : Finset ι, θ * J.card ≤ K ∧ ∃ r : (ι → Bool) → Bool,
      (∀ x y, (∀ j ∈ J, x j = y j) → r x = r y) ∧
      ∑ x, (if f x ≠ r x then weight p x else 0) ≤
        4 * (K / d + rho p ^ (-2 * (d : ℝ)) * Real.sqrt θ * K) := by
  set J := univ.filter fun i => θ ≤ Reindex.influence p f i with hJ
  set g : (ι → Bool) → ℝ := fun x => boolReal (f x) with hg
  set h := project p J.powerset g with hh
  refine ⟨J, ?_, fun x => decide (1 / 2 ≤ h x), ?_, ?_⟩
  · have hI0 : ∀ i, 0 ≤ Reindex.influence p f i := infl_nonneg hp hp1 f
    calc θ * J.card = ∑ i ∈ J, θ := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ J, Reindex.influence p f i := sum_le_sum fun i hi => by
          simp only [hJ, mem_filter, mem_univ, true_and] at hi; exact hi
      _ ≤ ∑ i, Reindex.influence p f i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun i _ _ => hI0 i)
      _ ≤ K := hK
  · intro x y hxy
    simp only [hh, project_local p J g x y hxy]
  · have hT := tail_bound hp hp1 f K θ d hd hK hθ.le
    rw [← hJ, ← err_eq hp hp1] at hT
    have hpt : ∀ x, (if f x ≠ decide (1 / 2 ≤ h x) then weight p x else 0) ≤
        4 * (weight p x * (g x - h x) ^ 2) := by
      intro x
      have hw := weight_nonneg hp hp1 x
      split_ifs with hne
      · have : 1 ≤ 4 * (g x - h x) ^ 2 := by
          cases hf : f x
          · rw [hf] at hne
            have h1 : 1 / 2 ≤ h x := by
              by_contra hc; exact hne (decide_eq_false hc).symm
            simp only [hg, hf, boolReal]
            nlinarith
          · rw [hf] at hne
            have h1 : h x < 1 / 2 := by
              by_contra hc; exact hne (decide_eq_true (not_lt.mp hc)).symm
            simp only [hg, hf, boolReal]
            nlinarith
        nlinarith
      · exact mul_nonneg (by norm_num) (mul_nonneg hw (sq_nonneg _))
    calc _ ≤ ∑ x, 4 * (weight p x * (g x - h x) ^ 2) := sum_le_sum fun x _ => hpt x
      _ = 4 * ∑ x, weight p x * (g x - h x) ^ 2 := by rw [mul_sum]
      _ ≤ _ := by linarith

end IC25

end

-- ===== Solutions/IC25D.lean =====
section

set_option autoImplicit false

namespace IC25

open OAI OAI.Problem313 OAI.Problem313.BiasedFourier Finset IdentifyControl.KR
open scoped Classical

variable {N : ℕ}

/-- a subset of `[N]` as a point of the cube -/
def enc (F : Finset (Fin N)) : Fin N → Bool := fun i => decide (i ∈ F)

def encE : Finset (Fin N) ≃ (Fin N → Bool) where
  toFun := enc
  invFun x := univ.filter fun i => x i = true
  left_inv F := by ext i; simp [enc]
  right_inv x := by funext i; simp [enc]

lemma encE_apply (F : Finset (Fin N)) : encE F = enc F := rfl

lemma weight_enc (p : ℝ) (F : Finset (Fin N)) :
    weight p (enc F) = p ^ F.card * (1 - p) ^ (N - F.card) := by
  unfold weight
  have : ∀ i, scalarWeight p (enc F i) = if i ∈ F then p else 1 - p := by
    intro i; unfold enc scalarWeight; by_cases h : i ∈ F <;> simp [h]
  simp_rw [this]
  rw [prod_ite, prod_const, prod_const]
  have h1 : (univ.filter fun i => i ∈ F) = F := by ext; simp
  have h2 : (univ.filter fun i => i ∉ F) = Fᶜ := by ext; simp
  rw [h1, h2, card_compl, Fintype.card_fin]

lemma upd_enc_true (inst : DecidableEq (Fin N)) (F : Finset (Fin N)) (i : Fin N) :
    @Function.update _ _ inst (enc F) i true =
      enc (@insert _ _ (@Finset.instInsert _ (instDecidableEqFin N)) i F) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [enc]
  · rw [Function.update_of_ne hj]; simp [enc, hj]

lemma upd_enc_false (inst : DecidableEq (Fin N)) (F : Finset (Fin N)) (i : Fin N) :
    @Function.update _ _ inst (enc F) i false = enc (@Finset.erase _ (instDecidableEqFin N) F i) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [enc]
  · rw [Function.update_of_ne hj]; simp [enc, hj]

lemma muP_eq_sum (p : ℝ) (𝓕 : Finset (Finset (Fin N))) :
    muP p 𝓕 = ∑ F, if F ∈ 𝓕 then p ^ F.card * (1 - p) ^ (N - F.card) else 0 := by
  unfold muP
  rw [← sum_filter]
  congr 1; ext; simp

lemma inflP_eq (p : ℝ) (𝓕 : Finset (Finset (Fin N))) (i : Fin N) :
    inflP p 𝓕 i = Reindex.influence p (fun x => decide (encE.symm x ∈ 𝓕)) i := by
  unfold inflP Reindex.influence
  rw [muP_eq_sum]
  refine Finset.sum_nbij' enc encE.symm (fun _ _ => by simp only [mem_univ]) (fun _ _ => by simp only [mem_univ])
    (fun F _ => encE.left_inv F) (fun x _ => encE.right_inv x) (fun F _ => ?_)
  rw [upd_enc_true, upd_enc_false, ← encE_apply, ← encE_apply]
  simp only [Equiv.symm_apply_apply]
  rw [← weight_eq, weight_enc]
  simp only [mem_filter, mem_univ, true_and]
  by_cases h1 : insert i F ∈ 𝓕 <;> by_cases h2 : F.erase i ∈ 𝓕 <;> simp [h1, h2]

lemma sd_eq (p : ℝ) (𝓕 : Finset (Finset (Fin N))) (r : (Fin N → Bool) → Bool) :
    muP p (symmDiff 𝓕 (univ.filter fun F => r (enc F) = true)) =
      ∑ x, if decide (encE.symm x ∈ 𝓕) ≠ r x then weight p x else 0 := by
  rw [muP_eq_sum]
  apply Fintype.sum_equiv encE
  intro F
  rw [Equiv.symm_apply_apply, encE_apply, weight_enc]
  simp only [mem_symmDiff, mem_filter, mem_univ, true_and]
  by_cases h1 : F ∈ 𝓕 <;> cases h2 : r (enc F) <;> simp [h1]

lemma rho_ge {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hap : a ≤ p) (hpb : p ≤ b) :
    min (rho a) (rho b) ≤ rho p := by
  unfold rho
  by_cases h : p + a ≤ 1
  · refine min_le_of_left_le ?_
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.sqrt_le_sqrt (by nlinarith)
  · refine min_le_of_right_le ?_
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.sqrt_le_sqrt (by nlinarith)

theorem theorem_2_5_main (a b k γ : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hγ : 0 < γ) :
    ∃ T : ℕ, ∀ p : ℝ, a ≤ p → p ≤ b → ∀ (N : ℕ) (𝓕 : Finset (Finset (Fin N))),
      ∑ i, inflP p 𝓕 i ≤ k →
        ∃ (C : Finset (Fin N)) (𝓕c : Finset (Finset (Fin N))), C.card ≤ T ∧
          (∀ F G : Finset (Fin N), F ∩ C = G ∩ C → (F ∈ 𝓕c ↔ G ∈ 𝓕c)) ∧
          muP p (symmDiff 𝓕 𝓕c) ≤ γ := by
  set K := max k 1 with hKdef
  have hK0 : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ρ0 := min (rho a) (rho b) with hρ0
  have hρ0pos : 0 < ρ0 := lt_min (rho_pos ha (by linarith)) (rho_pos (by linarith) hb)
  set d : ℕ := ⌈8 * K / γ⌉₊ + 1 with hd
  have hd0 : 0 < d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  set M := ρ0 ^ (-2 * (d : ℝ)) with hM
  have hM0 : 0 < M := Real.rpow_pos_of_pos hρ0pos _
  set θ := (γ / (8 * M * K)) ^ 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hsθ : Real.sqrt θ = γ / (8 * M * K) := by rw [hθ, Real.sqrt_sq (by positivity)]
  refine ⟨⌈K / θ⌉₊, fun p hap hpb N 𝓕 has => ?_⟩
  have hp : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  set f : (Fin N → Bool) → Bool := fun x => decide (encE.symm x ∈ 𝓕) with hf
  have hKf : ∑ i, Reindex.influence p f i ≤ K := by
    have : ∑ i, Reindex.influence p f i = ∑ i, inflP p 𝓕 i := by
      refine sum_congr rfl fun i _ => ?_; rw [inflP_eq]
    rw [this]; exact le_trans has (le_max_left _ _)
  obtain ⟨J, hJcard, r, hloc, hbound⟩ := cube_junta hp hp1 f K θ d hd0 hKf hθ0
  refine ⟨J, univ.filter fun F => r (enc F) = true, ?_, ?_, ?_⟩
  · have : (J.card : ℝ) ≤ K / θ := by rw [le_div_iff₀ hθ0]; linarith
    exact_mod_cast le_trans this (Nat.le_ceil _)
  · intro F G hFG
    have : r (enc F) = r (enc G) := by
      apply hloc
      intro j hj
      unfold enc
      have h1 : j ∈ F ↔ j ∈ F ∩ J := by simp [hj]
      have h2 : j ∈ G ↔ j ∈ G ∩ J := by simp [hj]
      rw [decide_eq_decide, h1, h2, hFG]
    simp only [mem_filter, mem_univ, true_and, this]
  · rw [sd_eq]
    have hb' : ∑ x, (if decide (encE.symm x ∈ 𝓕) ≠ r x then weight p x else 0) ≤
        4 * (K / d + rho p ^ (-2 * (d : ℝ)) * Real.sqrt θ * K) := by
      convert hbound
    refine le_trans hb' ?_
    have h1 : K / d ≤ γ / 8 := by
      have : 8 * K / γ ≤ d := by
        have := Nat.le_ceil (8 * K / γ)
        have : (⌈8 * K / γ⌉₊ : ℝ) ≤ d := by rw [hd]; push_cast; linarith
        linarith
      rw [div_le_iff₀ hdpos]
      rw [div_le_iff₀ hγ] at this
      linarith
    have h2 : rho p ^ (-2 * (d : ℝ)) ≤ M :=
      Real.rpow_le_rpow_of_nonpos hρ0pos (rho_ge ha hab hb hap hpb) (by linarith)
    have h3 : rho p ^ (-2 * (d : ℝ)) * Real.sqrt θ * K ≤ γ / 8 := by
      calc _ ≤ M * Real.sqrt θ * K := by
            apply mul_le_mul_of_nonneg_right _ hK0.le
            exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
        _ = γ / 8 := by rw [hsθ]; field_simp
    linarith

end IC25

end

open IdentifyControl.KR

theorem solution (a b k γ : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hγ : 0 < γ) :
    ∃ T : ℕ, ∀ p : ℝ, a ≤ p → p ≤ b → ∀ (N : ℕ) (𝓕 : Finset (Finset (Fin N))),
      ∑ i, inflP p 𝓕 i ≤ k →
        ∃ (C : Finset (Fin N)) (𝓕c : Finset (Finset (Fin N))), C.card ≤ T ∧
          (∀ F G : Finset (Fin N), F ∩ C = G ∩ C → (F ∈ 𝓕c ↔ G ∈ 𝓕c)) ∧
          muP p (symmDiff 𝓕 𝓕c) ≤ γ :=
  IC25.theorem_2_5_main a b k γ ha hab hb hγ
