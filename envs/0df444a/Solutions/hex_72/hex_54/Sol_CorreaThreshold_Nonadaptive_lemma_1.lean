-- Prove2me | solution 1 for CorreaThreshold.Nonadaptive.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T15:03:06.127265+00:00
-- url     : https://prove2.me/submissions/de20adeb-af54-4460-9f91-ec5ae4d8181a

import Mathlib
import Definitions.hex_2e.hex_9e.Def_CorreaThreshold_Nonadaptive_Bernoulli

set_option autoImplicit false

open CorreaThreshold.Nonadaptive

/-! ### Basic algebra of `bernExp` -/

private lemma bsl_w_nonneg {n : ℕ} (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (T : Finset (Fin n)) : 0 ≤ (∏ i ∈ T, q i) * (∏ i ∈ Tᶜ, (1 - q i)) :=
  mul_nonneg (Finset.prod_nonneg fun i _ => (hq i).1)
    (Finset.prod_nonneg fun i _ => sub_nonneg.2 (hq i).2)

private lemma bsl_mono {n : ℕ} (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (f g : Finset (Fin n) → ℝ) (h : ∀ T, f T ≤ g T) : bernExp q f ≤ bernExp q g := by
  unfold bernExp
  exact Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (h T) (bsl_w_nonneg q hq T)

private lemma bsl_add {n : ℕ} (q : Fin n → ℝ) (f g : Finset (Fin n) → ℝ) :
    bernExp q (fun T => f T + g T) = bernExp q f + bernExp q g := by
  unfold bernExp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  ring

private lemma bsl_smul {n : ℕ} (q : Fin n → ℝ) (c : ℝ) (f : Finset (Fin n) → ℝ) :
    bernExp q (fun T => c * f T) = c * bernExp q f := by
  unfold bernExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  ring

private lemma bsl_sum {n : ℕ} (q : Fin n → ℝ) {ι : Type} (s : Finset ι)
    (f : ι → Finset (Fin n) → ℝ) :
    bernExp q (fun T => ∑ i ∈ s, f i T) = ∑ i ∈ s, bernExp q (f i) := by
  unfold bernExp
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private lemma bsl_gf {n : ℕ} (q α β : Fin n → ℝ) :
    bernExp q (fun T => (∏ j ∈ T, α j) * ∏ j ∈ Tᶜ, β j) =
      ∏ j, (q j * α j + (1 - q j) * β j) := by
  unfold bernExp
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Finset.compl_eq_univ_sdiff]
  ring

private lemma bsl_one {n : ℕ} (q : Fin n → ℝ) : bernExp q (fun _ => 1) = 1 := by
  have h := bsl_gf q (fun _ => 1) (fun _ => 1)
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]
  simp

private lemma bsl_mem {n : ℕ} (q : Fin n → ℝ) (i : Fin n) :
    bernExp q (fun T => if i ∈ T then 1 else 0) = q i := by
  have h := bsl_gf q (fun _ => 1) (fun j => if j = i then 0 else 1)
  have e1 : (fun T : Finset (Fin n) => (∏ j ∈ T, (fun _ => (1 : ℝ)) j) *
      ∏ j ∈ Tᶜ, (fun j => if j = i then (0 : ℝ) else 1) j) =
      (fun T => if i ∈ T then 1 else 0) := by
    funext T
    simp only [Finset.prod_const_one, one_mul]
    rw [Finset.prod_ite_eq']
    simp [Finset.mem_compl]
  rw [e1] at h
  rw [h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [if_true, mul_one, mul_zero, add_zero]
  rw [Finset.prod_eq_one]
  · ring
  · intro j hj
    rw [if_neg (Finset.ne_of_mem_erase hj)]
    ring

/-- `Π_S` : probability that no element of `S` is accepted. -/
private lemma bsl_empty {n : ℕ} (q : Fin n → ℝ) (S : Finset (Fin n)) :
    bernExp q (fun T => ∏ j ∈ T, (if j ∈ S then (0 : ℝ) else 1)) = ∏ j ∈ S, (1 - q j) := by
  have h := bsl_gf q (fun j => if j ∈ S then 0 else 1) (fun _ => 1)
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]
  have e : ∏ j ∈ S, (1 - q j) = ∏ j, (if j ∈ S then (1 - q j) else 1) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [e]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-! ### Integral representation of the selected average -/

private lemma bsl_F {n : ℕ} (q : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (s : ℝ) :
    bernExp q (fun T => (if i ∈ T then (1 : ℝ) else 0) * s ^ ((S ∩ T).card - 1)) =
      q i * ∏ j ∈ S.erase i, (1 - q j + q j * s) := by
  have h := bsl_gf q (fun j => if j ∈ S.erase i then s else 1)
    (fun j => if j = i then 0 else 1)
  have e1 : (fun T : Finset (Fin n) =>
      (∏ j ∈ T, (fun j => if j ∈ S.erase i then s else 1) j) *
      ∏ j ∈ Tᶜ, (fun j => if j = i then (0 : ℝ) else 1) j) =
      (fun T => (if i ∈ T then (1 : ℝ) else 0) * s ^ ((S ∩ T).card - 1)) := by
    funext T
    simp only
    rw [Finset.prod_ite_mem, Finset.prod_const, Finset.prod_ite_eq']
    by_cases hiT : i ∈ T
    · have hc : T ∩ S.erase i = (S ∩ T).erase i := by
        ext j
        simp only [Finset.mem_inter, Finset.mem_erase]
        tauto
      rw [hc, Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨hi, hiT⟩)]
      simp [hiT]
    · simp [hiT]
  rw [e1] at h
  rw [h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hni : i ∉ S.erase i := Finset.notMem_erase i S
  have h1 : q i * (if i ∈ S.erase i then s else 1) + (1 - q i) * (if i = i then (0:ℝ) else 1)
      = q i := by simp [hni]
  rw [h1]
  congr 1
  have hsub : (Finset.univ.erase i) ∩ (S.erase i) = S.erase i :=
    Finset.inter_eq_right.2 (Finset.erase_subset_erase i (Finset.subset_univ S))
  have e2 : ∏ j ∈ S.erase i, (1 - q j + q j * s) =
      ∏ j ∈ Finset.univ.erase i, (if j ∈ S.erase i then (1 - q j + q j * s) else 1) := by
    rw [Finset.prod_ite_mem, hsub]
  rw [e2]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [if_neg (Finset.ne_of_mem_erase hj)]
  split_ifs <;> ring

private lemma bsl_inv_card (k : ℕ) (hk : k ≠ 0) :
    (1 : ℝ) / k = ∫ s in (0:ℝ)..1, s ^ (k - 1) := by
  rw [integral_pow]
  have h1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
  have : ((k - 1 : ℕ) : ℝ) + 1 = k := by
    rw [Nat.cast_sub h1]
    push_cast
    ring
  rw [Nat.sub_add_cancel h1, this]
  simp [hk]

private lemma bsl_sel_eq {n : ℕ} (c : Fin n → ℝ) (S T : Finset (Fin n)) :
    selRatio c S T = ∑ i ∈ S, c i * ((if i ∈ T then (1:ℝ) else 0) *
      ∫ s in (0:ℝ)..1, s ^ ((S ∩ T).card - 1)) := by
  unfold selRatio
  rcases Nat.eq_zero_or_pos (S ∩ T).card with h | h
  · have he : S ∩ T = ∅ := Finset.card_eq_zero.1 h
    rw [he, Finset.sum_empty, zero_div]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hiT : i ∉ T := by
      intro hT
      have : i ∈ S ∩ T := Finset.mem_inter.2 ⟨hi, hT⟩
      rw [he] at this
      simp at this
    simp [hiT]
  · rw [← bsl_inv_card _ h.ne', Finset.sum_div, ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

private lemma bsl_V {n : ℕ} (q c : Fin n → ℝ) (S : Finset (Fin n)) :
    bernExp q (selRatio c S) =
      ∑ i ∈ S, c i * ∫ s in (0:ℝ)..1, q i * ∏ j ∈ S.erase i, (1 - q j + q j * s) := by
  have e : selRatio c S = fun T => ∑ i ∈ S, c i * ((if i ∈ T then (1:ℝ) else 0) *
      ∫ s in (0:ℝ)..1, s ^ ((S ∩ T).card - 1)) := funext (bsl_sel_eq c S)
  rw [e, bsl_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [bsl_smul]
  congr 1
  simp_rw [← bsl_F q S i hi]
  unfold bernExp
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun T _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · intro T _
    exact Continuous.intervalIntegrable (by fun_prop) _ _


/-! ### Lower bound for a deterministic set above a threshold -/

private lemma bsl_L1 {n : ℕ} (q b : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (S : Finset (Fin n)) (τ : ℝ) (hτ : ∀ i ∈ S, τ ≤ b i) :
    τ * (1 - ∏ j ∈ S, (1 - q j)) +
      (∑ i ∈ S, (b i - τ) * q i) * ∫ s in (0:ℝ)..1, ∏ j ∈ S, (1 - q j + q j * s)
      ≤ bernExp q (selRatio b S) := by
  have hsplit : selRatio b S = fun T => τ * (1 + (-1) * ∏ j ∈ T, (if j ∈ S then (0:ℝ) else 1)) +
      selRatio (fun i => b i - τ) S T := by
    funext T
    unfold selRatio
    by_cases h : S ∩ T = ∅
    · have hp : ∏ j ∈ T, (if j ∈ S then (0:ℝ) else 1) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        have hjS : j ∉ S := fun hS => by
          have : j ∈ S ∩ T := Finset.mem_inter.2 ⟨hS, hj⟩
          rw [h] at this
          simp at this
        simp [hjS]
      rw [h, hp]
      simp
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 h
      have hp : ∏ j ∈ T, (if j ∈ S then (0:ℝ) else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_inter.1 hj).2 (by simp [(Finset.mem_inter.1 hj).1])
      have hc : ((S ∩ T).card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.2 ⟨j, hj⟩).ne'
      rw [hp, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp
      ring
  rw [hsplit, bsl_add, bsl_smul, bsl_add, bsl_smul, bsl_one, bsl_empty, bsl_V]
  have hmain : ∑ i ∈ S, (b i - τ) * (q i * ∫ s in (0:ℝ)..1, ∏ j ∈ S, (1 - q j + q j * s)) ≤
      ∑ i ∈ S, (b i - τ) * ∫ s in (0:ℝ)..1, q i * ∏ j ∈ S.erase i, (1 - q j + q j * s) := by
    refine Finset.sum_le_sum fun i hi => ?_
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (hτ i hi))
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hq i).1
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro s hs
      obtain ⟨hs0, hs1⟩ := hs
      rw [← Finset.mul_prod_erase S (fun j => 1 - q j + q j * s) hi]
      have hG : 0 ≤ ∏ j ∈ S.erase i, (1 - q j + q j * s) :=
        Finset.prod_nonneg fun j _ => by nlinarith [(hq j).1, (hq j).2]
      have hf : 1 - q i + q i * s ≤ 1 := by nlinarith [(hq i).1, (hq i).2]
      calc (1 - q i + q i * s) * ∏ j ∈ S.erase i, (1 - q j + q j * s)
          ≤ 1 * ∏ j ∈ S.erase i, (1 - q j + q j * s) := mul_le_mul_of_nonneg_right hf hG
        _ = _ := one_mul _
  have hsum : (∑ i ∈ S, (b i - τ) * q i) * ∫ s in (0:ℝ)..1, ∏ j ∈ S, (1 - q j + q j * s) =
      ∑ i ∈ S, (b i - τ) * (q i * ∫ s in (0:ℝ)..1, ∏ j ∈ S, (1 - q j + q j * s)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith [hmain, hsum]

/-! ### The analytic estimate -/

private lemma bsl_pt (r s : ℝ) (_hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - r) ^ (1 - s) ≤ 1 - r + r * s := by
  have h := rpow_one_add_le_one_add_mul_self (s := -r) (by linarith) (p := 1 - s)
    (by linarith) (by linarith)
  have e : (1 : ℝ) + -r = 1 - r := by ring
  rw [e] at h
  nlinarith [h]

private lemma bsl_int {n : ℕ} (r : Fin n → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j ≤ 1)
    (A : Finset (Fin n)) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h : Real.exp (-1) ≤ (∏ j ∈ A, (1 - r j)) * (1 - u)) :
    1 - Real.exp (-1) ≤
      ∫ s in (0:ℝ)..1, (∏ j ∈ A, (1 - r j + r j * s)) * (1 - u + u * s) := by
  have hI : ∫ s in (0:ℝ)..1, Real.exp (s - 1) = 1 - Real.exp (-1) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => Real.exp x)]
    simp [integral_exp]
  rw [← hI]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro s hs
    obtain ⟨hs0, hs1⟩ := hs
    have hP0 : 0 ≤ ∏ j ∈ A, (1 - r j) := Finset.prod_nonneg fun j _ => by linarith [(hr j).2]
    calc Real.exp (s - 1) = (Real.exp (-1)) ^ (1 - s) := by
          rw [← Real.exp_mul]
          congr 1
          ring
      _ ≤ ((∏ j ∈ A, (1 - r j)) * (1 - u)) ^ (1 - s) :=
          Real.rpow_le_rpow (Real.exp_pos _).le h (by linarith)
      _ = (∏ j ∈ A, (1 - r j) ^ (1 - s)) * (1 - u) ^ (1 - s) := by
          rw [Real.mul_rpow hP0 (by linarith),
            ← Real.finsetProd_rpow A _ (fun j _ => by linarith [(hr j).2])]
      _ ≤ (∏ j ∈ A, (1 - r j + r j * s)) * (1 - u + u * s) := by
          apply mul_le_mul
          · exact Finset.prod_le_prod (fun j _ => Real.rpow_nonneg (by linarith [(hr j).2]) _)
              (fun j _ => bsl_pt (r j) s (hr j).1 (hr j).2 hs0 hs1)
          · exact bsl_pt u s hu0 hu1 hs0 hs1
          · exact Real.rpow_nonneg (by linarith) _
          · exact Finset.prod_nonneg fun j _ => by nlinarith [(hr j).1, (hr j).2]

/-! ### Part 1 -/

private lemma bsl_le_objP {n : ℕ} [NeZero n] (q b : Fin n → ℝ) (S : Finset (Fin n)) :
    bernExp q (selRatio b S) ≤ objP q b :=
  Finset.le_sup' (fun S : Finset (Fin n) => bernExp q (selRatio b S)) (Finset.mem_univ S)

private lemma bsl_part1 {n : ℕ} [NeZero n] (q b : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ q i) (hs : (∑ i, z i) ≤ 1) :
    (1 - Real.exp (-1)) * (∑ i, b i * z i) ≤ objP q b := by
  classical
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have he1 : Real.exp (-1) < 1 := by
    have := Real.exp_lt_exp.2 (show (-1:ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at this
  set P : Finset (Fin n) := Finset.univ.filter (fun i => 0 < b i) with hPdef
  by_cases hP : Real.exp (-1) ≤ ∏ j ∈ P, (1 - q j)
  · have hL := bsl_L1 q b hq P 0 (fun i hi => (Finset.mem_filter.1 hi).2.le)
    have hI := bsl_int q hq P 0 le_rfl zero_le_one (by simpa using hP)
    simp only [zero_mul, zero_add, add_zero, sub_zero, mul_one] at hL hI
    have hR0 : 0 ≤ ∑ i ∈ P, b i * q i :=
      Finset.sum_nonneg fun i hi => mul_nonneg (Finset.mem_filter.1 hi).2.le (hq i).1
    have hbz : ∑ i, b i * z i ≤ ∑ i ∈ P, b i * q i := by
      rw [hPdef, Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left (hz i).2 h.le
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (hz i).1
    calc (1 - Real.exp (-1)) * (∑ i, b i * z i)
        ≤ (1 - Real.exp (-1)) * ∑ i ∈ P, b i * q i :=
          mul_le_mul_of_nonneg_left hbz (by linarith)
      _ ≤ (∑ i ∈ P, b i * q i) * ∫ s in (0:ℝ)..1, ∏ j ∈ P, (1 - q j + q j * s) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hI hR0
      _ ≤ _ := hL.trans (bsl_le_objP q b P)
  · push Not at hP
    set F : Finset (Finset (Fin n)) := Finset.univ.filter (fun A : Finset (Fin n) =>
      A ⊆ P ∧ (∀ i ∈ A, ∀ j, b i < b j → j ∈ A) ∧
        Real.exp (-1) ≤ ∏ j ∈ A, (1 - q j)) with hFdef
    have hF0 : (∅ : Finset (Fin n)) ∈ F := by
      rw [hFdef, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.empty_subset _, by simp, ?_⟩
      rw [Finset.prod_empty]
      exact he1.le
    obtain ⟨A, hAF, hAmax⟩ := Finset.exists_max_image F Finset.card ⟨∅, hF0⟩
    rw [hFdef, Finset.mem_filter] at hAF
    obtain ⟨-, hAP, hAup, hAprod⟩ := hAF
    have hAne : A ≠ P := by
      rintro rfl
      linarith
    obtain ⟨k0, hk0P, hk0A⟩ : ∃ k ∈ P, k ∉ A :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hAP, hAne⟩)
    obtain ⟨k, hkPA, hkmax⟩ :=
      Finset.exists_max_image (P \ A) b ⟨k0, Finset.mem_sdiff.2 ⟨hk0P, hk0A⟩⟩
    obtain ⟨hkP, hkA⟩ := Finset.mem_sdiff.1 hkPA
    have hbk : 0 < b k := (Finset.mem_filter.1 hkP).2
    have hAτ : ∀ i ∈ A, b k ≤ b i := by
      intro i hi
      by_contra hlt
      push Not at hlt
      exact hkA (hAup i hi k hlt)
    have hnotA : ∀ i, i ∉ A → b i ≤ b k := by
      intro i hi
      by_cases hiP : i ∈ P
      · exact hkmax i (Finset.mem_sdiff.2 ⟨hiP, hi⟩)
      · have : ¬ 0 < b i := fun h => hiP (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        push Not at this
        linarith
    have hB : ¬ (Real.exp (-1) ≤ ∏ j ∈ insert k A, (1 - q j)) := by
      intro hle
      have hmem : insert k A ∈ F := by
        rw [hFdef, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.insert_subset hkP hAP, ?_, hle⟩
        intro i hi j hij
        rcases Finset.mem_insert.1 hi with rfl | hi
        · by_cases hjA : j ∈ A
          · exact Finset.mem_insert_of_mem hjA
          · exfalso
            have hjP : j ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith⟩
            have := hkmax j (Finset.mem_sdiff.2 ⟨hjP, hjA⟩)
            linarith
        · exact Finset.mem_insert_of_mem (hAup i hi j hij)
      have := hAmax _ hmem
      rw [Finset.card_insert_of_notMem hkA] at this
      omega
    rw [Finset.prod_insert hkA] at hB
    push Not at hB
    have hPpos : 0 < ∏ j ∈ A, (1 - q j) := lt_of_lt_of_le he0 hAprod
    obtain ⟨u, hu⟩ : ∃ u, u = 1 - Real.exp (-1) / ∏ j ∈ A, (1 - q j) := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by
      rw [hu, sub_nonneg, div_le_one hPpos]
      exact hAprod
    have hPu : (∏ j ∈ A, (1 - q j)) * (1 - u) = Real.exp (-1) := by
      rw [hu]
      field_simp
      ring
    have huq : u < q k := by
      by_contra hc
      push Not at hc
      have : (1 - q k) * ∏ j ∈ A, (1 - q j) ≥ (∏ j ∈ A, (1 - q j)) * (1 - u) := by
        nlinarith
      linarith
    have hqk : 0 < q k := lt_of_le_of_lt hu0 huq
    have hu1 : u ≤ 1 := by linarith [(hq k).2]
    have hLA := bsl_L1 q b hq A (b k) hAτ
    have hLB := bsl_L1 q b hq (insert k A) (b k) (by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact le_rfl
      · exact hAτ i hi)
    rw [Finset.prod_insert hkA, Finset.sum_insert hkA, sub_self, zero_mul, zero_add] at hLB
    simp_rw [Finset.prod_insert hkA] at hLB
    have hR0 : 0 ≤ ∑ i ∈ A, (b i - b k) * q i :=
      Finset.sum_nonneg fun i hi => mul_nonneg (sub_nonneg.2 (hAτ i hi)) (hq i).1
    have hmix : (q k - u) * (∫ s in (0:ℝ)..1, ∏ j ∈ A, (1 - q j + q j * s)) +
        u * (∫ s in (0:ℝ)..1, (1 - q k + q k * s) * ∏ j ∈ A, (1 - q j + q j * s)) =
        q k * ∫ s in (0:ℝ)..1, (∏ j ∈ A, (1 - q j + q j * s)) * (1 - u + u * s) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · congr 1
        funext s
        ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hI := bsl_int q hq A u hu0 hu1 hPu.ge
    have hbz : ∑ i, b i * z i ≤ b k + ∑ i ∈ A, (b i - b k) * q i := by
      have hpt : ∀ i, b i * z i ≤ (if i ∈ A then (b i - b k) * q i else 0) + b k * z i := by
        intro i
        split_ifs with hi
        · have h1 := mul_le_mul_of_nonneg_left (hz i).2 (sub_nonneg.2 (hAτ i hi))
          have e : b i * z i = (b i - b k) * z i + b k * z i := by ring
          linarith
        · have h1 := mul_le_mul_of_nonneg_right (hnotA i hi) (hz i).1
          linarith
      calc ∑ i, b i * z i
          ≤ ∑ i, ((if i ∈ A then (b i - b k) * q i else 0) + b k * z i) :=
            Finset.sum_le_sum fun i _ => hpt i
        _ = (∑ i ∈ A, (b i - b k) * q i) + b k * ∑ i, z i := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
        _ ≤ (∑ i ∈ A, (b i - b k) * q i) + b k * 1 := by
            have := mul_le_mul_of_nonneg_left hs hbk.le
            linarith
        _ = b k + ∑ i ∈ A, (b i - b k) * q i := by ring
    have h1 := mul_le_mul_of_nonneg_left (hLA.trans (bsl_le_objP q b A))
      (sub_nonneg.2 huq.le)
    have h2 := mul_le_mul_of_nonneg_left (hLB.trans (bsl_le_objP q b (insert k A))) hu0
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI hqk.le) hR0
    have key : q k * ((1 - Real.exp (-1)) * (∑ i, b i * z i)) ≤ q k * objP q b := by
      have hbz' := mul_le_mul_of_nonneg_left hbz
        (mul_nonneg hqk.le (sub_nonneg.2 he1.le))
      calc q k * ((1 - Real.exp (-1)) * (∑ i, b i * z i))
          ≤ q k * (1 - Real.exp (-1)) * (b k + ∑ i ∈ A, (b i - b k) * q i) := by
            nlinarith [hbz']
        _ = b k * q k * (1 - (∏ j ∈ A, (1 - q j)) * (1 - u)) +
            (∑ i ∈ A, (b i - b k) * q i) * (q k * (1 - Real.exp (-1))) := by
            rw [hPu]
            ring
        _ ≤ b k * q k * (1 - (∏ j ∈ A, (1 - q j)) * (1 - u)) +
            (∑ i ∈ A, (b i - b k) * q i) * (q k * ∫ s in (0:ℝ)..1,
              (∏ j ∈ A, (1 - q j + q j * s)) * (1 - u + u * s)) := by
            linarith [h3]
        _ = (q k - u) * (b k * (1 - ∏ j ∈ A, (1 - q j)) +
              (∑ i ∈ A, (b i - b k) * q i) *
                ∫ s in (0:ℝ)..1, ∏ j ∈ A, (1 - q j + q j * s)) +
            u * (b k * (1 - (1 - q k) * ∏ j ∈ A, (1 - q j)) +
              (∑ i ∈ A, (b i - b k) * q i) *
                ∫ s in (0:ℝ)..1, (1 - q k + q k * s) * ∏ j ∈ A, (1 - q j + q j * s)) := by
            rw [← hmix]
            ring
        _ ≤ (q k - u) * objP q b + u * objP q b := add_le_add h1 h2
        _ = q k * objP q b := by ring
    exact le_of_mul_le_mul_left key hqk

/-! ### Part 2 -/

private lemma bsl_part2 {n : ℕ} [NeZero n] (q b : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    ∃ z : Fin n → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ q i) ∧
      (∑ i, z i) ≤ 1 ∧
      bernExp q (fun T => Finset.univ.sup' Finset.univ_nonempty
        (fun i => if i ∈ T then b i else 0)) ≤ ∑ i, b i * z i := by
  classical
  -- `E i T` : `i` is the first maximiser of `b` over `T`, and `b i > 0`.
  let E : Fin n → Finset (Fin n) → Prop := fun i T =>
    i ∈ T ∧ 0 < b i ∧ ∀ j ∈ T, b j < b i ∨ (b j = b i ∧ i ≤ j)
  let f : Fin n → Finset (Fin n) → ℝ := fun i T => if E i T then 1 else 0
  have hf0 : ∀ i T, 0 ≤ f i T := fun i T => by
    simp only [f]
    split_ifs <;> norm_num
  have hfmem : ∀ i T, f i T ≤ if i ∈ T then 1 else 0 := fun i T => by
    simp only [f]
    by_cases h1 : E i T
    · rw [if_pos h1, if_pos h1.1]
    · rw [if_neg h1]
      split_ifs <;> norm_num
  have hfsum : ∀ T, ∑ i, f i T ≤ 1 := by
    intro T
    simp only [f]
    rw [Finset.sum_boole]
    have : (Finset.univ.filter (fun i => E i T)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha c hc
      obtain ⟨haT, -, ha⟩ := (Finset.mem_filter.1 ha).2
      obtain ⟨hcT, -, hc⟩ := (Finset.mem_filter.1 hc).2
      rcases ha c hcT with h1 | ⟨h1, h1'⟩ <;> rcases hc a haT with h2 | ⟨h2, h2'⟩
      · linarith
      · linarith
      · linarith
      · exact le_antisymm h1' h2'
    exact_mod_cast this
  have hpos : ∀ T, 0 ≤ ∑ i, b i * f i T := by
    intro T
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [f]
    split_ifs with h
    · rw [mul_one]
      exact h.2.1.le
    · rw [mul_zero]
  have hsup : ∀ T, Finset.univ.sup' Finset.univ_nonempty (fun i => if i ∈ T then b i else 0)
      ≤ ∑ i, b i * f i T := by
    intro T
    refine Finset.sup'_le _ _ fun j _ => ?_
    split_ifs with hjT
    · by_cases hbj : b j ≤ 0
      · exact hbj.trans (hpos T)
      push Not at hbj
      have hTne : T.Nonempty := ⟨j, hjT⟩
      obtain ⟨m, hmT, hm⟩ := Finset.exists_max_image T b hTne
      have hFne : (T.filter (fun i => b i = b m)).Nonempty :=
        ⟨m, Finset.mem_filter.2 ⟨hmT, rfl⟩⟩
      set i0 := (T.filter (fun i => b i = b m)).min' hFne with hi0
      have hi0mem := Finset.min'_mem _ hFne
      rw [← hi0] at hi0mem
      obtain ⟨hi0T, hi0b⟩ := Finset.mem_filter.1 hi0mem
      have hE : E i0 T := by
        refine ⟨hi0T, by linarith [hm j hjT], fun j' hj' => ?_⟩
        rcases lt_or_eq_of_le (hm j' hj') with h | h
        · left
          linarith
        · right
          refine ⟨by linarith, ?_⟩
          rw [hi0]
          exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hj', h⟩)
      have hterm : b i0 * f i0 T = b i0 := by
        simp only [f, if_pos hE, mul_one]
      calc b j ≤ b i0 := by linarith [hm j hjT]
        _ = b i0 * f i0 T := hterm.symm
        _ ≤ ∑ i, b i * f i T := by
          refine Finset.single_le_sum (f := fun i => b i * f i T) (fun i _ => ?_)
            (Finset.mem_univ i0)
          simp only [f]
          split_ifs with h
          · rw [mul_one]
            exact h.2.1.le
          · rw [mul_zero]
    · exact hpos T
  refine ⟨fun i => bernExp q (f i), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · have := bsl_mono q hq (fun _ => 0) (f i) (fun T => hf0 i T)
    have h0 : bernExp q (fun _ => (0:ℝ)) = 0 := by
      have := bsl_smul q 0 (fun _ => (1:ℝ))
      simpa using this
    linarith
  · have := bsl_mono q hq (f i) (fun T => if i ∈ T then 1 else 0) (fun T => hfmem i T)
    rw [bsl_mem] at this
    exact this
  · rw [← bsl_sum]
    have := bsl_mono q hq (fun T => ∑ i, f i T) (fun _ => 1) hfsum
    rw [bsl_one] at this
    exact this
  · have h1 := bsl_mono q hq _ _ hsup
    rw [bsl_sum] at h1
    simp_rw [bsl_smul] at h1
    exact h1

/-- The Bernoulli Selection Lemma. -/
theorem solution {n : ℕ} [NeZero n] (q b : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    (∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ q i) →
      (∑ i, z i) ≤ 1 →
      (1 - Real.exp (-1)) * (∑ i, b i * z i) ≤ objP q b) ∧
    (∃ z : Fin n → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ q i) ∧
      (∑ i, z i) ≤ 1 ∧
      bernExp q (fun T => Finset.univ.sup' Finset.univ_nonempty
        (fun i => if i ∈ T then b i else 0)) ≤ ∑ i, b i * z i) :=
  ⟨fun z hz hs => bsl_part1 q b hq z hz hs, bsl_part2 q b hq⟩
