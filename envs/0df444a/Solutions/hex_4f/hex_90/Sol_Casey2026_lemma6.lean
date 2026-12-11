-- Prove2me | solution 1 for Casey2026.lemma6
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:29:18.37929+00:00
-- url     : https://prove2.me/submissions/d0e36cf3-5836-4250-a4ff-2a971d22e08a

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

set_option autoImplicit false

open Casey2026 Finset

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
  (E : Election V C) (W : Finset C) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)

/-- `0 ≤ maxPay`. -/
theorem maxPay_nonneg {P : PaymentSystem V C} (i : V) : 0 ≤ maxPay P W i := by
  unfold maxPay
  induction W using Finset.induction with
  | empty => simp
  | insert c s _ ih =>
      rw [Finset.fold_insert (by assumption)]
      exact le_trans ih (le_max_right _ _)

/-- `pay i c ≤ maxPay` for `c ∈ W`. -/
theorem pay_le_maxPay {P : PaymentSystem V C} (i : V) {c : C} (hc : c ∈ W) :
    P.pay i c ≤ maxPay P W i := by
  unfold maxPay
  induction W using Finset.induction with
  | empty => simp at hc
  | insert d s hd ih =>
      rw [Finset.fold_insert hd]
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact le_max_left _ _
      · exact le_trans (ih hc') (le_max_right _ _)

/-- `maxPay` is bounded by any uniform bound on payments to `W`. -/
theorem maxPay_le_of_forall {P : PaymentSystem V C} {i : V} {b : ℚ} (hb : 0 ≤ b)
    (h : ∀ c ∈ W, P.pay i c ≤ b) : maxPay P W i ≤ b := by
  unfold maxPay
  induction W using Finset.induction with
  | empty => simp [hb]
  | insert c s hc ih =>
      rw [Finset.fold_insert hc]
      apply max_le
      · exact h c (Finset.mem_insert_self c s)
      · apply ih
        intro d hd
        exact h d (Finset.mem_insert_of_mem hd)

/-- For supported `P`, `pay i c = 0` off `W` and off `A_i`. -/
theorem pay_eq_zero_of_supports {P : PaymentSystem V C} (hP : Supports E P W) (i : V) :
    ∀ c, c ∉ W → P.pay i c = 0 := by
  intro c hc
  have h5 := hP.2.2.2.2 c hc
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hP.1 j c)).mp h5 i (Finset.mem_univ i)

theorem pay_eq_zero_off_approves {P : PaymentSystem V C} (hP : Supports E P W) (i : V) :
    ∀ c, c ∉ E.approves i → P.pay i c = 0 := by
  intro c hc
  have h3 := hP.2.2.1 i
  rw [Finset.sum_eq_zero_iff_of_nonneg] at h3
  · exact h3 c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)
  · intro d _
    exact hP.1 i d

theorem uniformLevel_pay (i : V) (c : C) :
    (uniformLevel E W ℓ).pay i c =
      if sat E W i < ℓ ∧ c ∈ E.approves i ∩ W then 1 / (ℓ : ℚ) else 0 := rfl

theorem uniformLevel_rem (i : V) :
    (uniformLevel E W ℓ).rem i =
      if sat E W i < ℓ then ((ℓ : ℚ) - sat E W i) / ℓ else 1 := rfl

/-- `uniformLevel` supports `W`. -/
theorem uniformLevel_supports (hℓ : 1 ≤ ℓ) : Supports E (uniformLevel E W ℓ) W := by
  have hℓq : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c
    rw [uniformLevel_pay]
    split_ifs
    · positivity
    · exact le_rfl
  · intro i
    rw [uniformLevel_rem]
    split_ifs with hsi
    · have h2 : (sat E W i : ℚ) ≤ ℓ := by exact_mod_cast le_of_lt hsi
      exact div_nonneg (by linarith) (le_of_lt hℓq)
    · norm_num
  · intro i
    apply Finset.sum_eq_zero
    intro c hc
    rw [uniformLevel_pay]
    rw [Finset.mem_filter] at hc
    rw [if_neg]
    rintro ⟨-, hc2⟩
    exact hc.2 (Finset.mem_inter.mp hc2).1
  · intro i
    by_cases hsi : sat E W i < ℓ
    · rw [uniformLevel_rem, if_pos hsi]
      have hpay : ∀ c, (uniformLevel E W ℓ).pay i c =
          if c ∈ E.approves i ∩ W then 1 / (ℓ : ℚ) else 0 := by
        intro c
        rw [uniformLevel_pay]
        by_cases hc : c ∈ E.approves i ∩ W
        · rw [if_pos ⟨hsi, hc⟩, if_pos hc]
        · rw [if_neg (fun h => hc h.2), if_neg hc]
      have hsum : ∑ c, (uniformLevel E W ℓ).pay i c = (sat E W i : ℚ) / ℓ := by
        rw [Finset.sum_congr rfl (fun c _ => hpay c)]
        rw [← Finset.sum_filter]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [Finset.sum_const, sat, nsmul_eq_mul]
        ring
      rw [hsum, ← add_div]
      have hℓeq : ((ℓ : ℚ) - sat E W i) + sat E W i = ℓ := by ring
      rw [hℓeq, div_self (ne_of_gt hℓq)]
    · rw [uniformLevel_rem, if_neg hsi]
      have hsum : ∑ c, (uniformLevel E W ℓ).pay i c = 0 := by
        apply Finset.sum_eq_zero
        intro c _
        rw [uniformLevel_pay, if_neg]
        rintro ⟨h, -⟩
        exact hsi h
      rw [hsum]
      norm_num
  · intro c hcW
    apply Finset.sum_eq_zero
    intro i _
    rw [uniformLevel_pay, if_neg]
    rintro ⟨-, hc2⟩
    exact hcW (Finset.mem_inter.mp hc2).2

/-- For `i ∈ levelSet`, uniform's `devPot` is exactly `1/ℓ`. -/
theorem uniformLevel_devPot_eq (hℓ : 1 ≤ ℓ) {i : V} (hi : i ∈ levelSet E W ℓ) :
    devPot E (uniformLevel E W ℓ) W i ℓ = 1 / (ℓ : ℚ) := by
  have hℓq : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
  have hsi : sat E W i < ℓ := by
    rw [levelSet, Finset.mem_filter] at hi
    exact hi.2
  unfold devPot
  rw [uniformLevel_rem, if_pos hsi]
  have hcast : (sat E W i : ℚ) < ℓ := by exact_mod_cast hsi
  have hne : ((ℓ : ℚ) - sat E W i) ≠ 0 := ne_of_gt (by linarith)
  have hrem : ((ℓ : ℚ) - sat E W i) / ℓ / ((ℓ : ℚ) - sat E W i) = 1 / ℓ := by
    field_simp
  rw [hrem]
  apply le_antisymm
  · apply max_le (le_refl _)
    apply maxPay_le_of_forall (W := W) (b := 1 / (ℓ : ℚ))
    · positivity
    · intro c _
      rw [uniformLevel_pay]
      split_ifs
      · exact le_refl _
      · positivity
  · exact le_max_left _ _

/-- For any supported `P`, `devPot P i ℓ ≥ 1/ℓ` when `i ∈ levelSet`. -/
theorem devPot_ge_of_supports (hℓ : 1 ≤ ℓ) {P : PaymentSystem V C} (hP : Supports E P W)
    {i : V} (hi : i ∈ levelSet E W ℓ) : 1 / (ℓ : ℚ) ≤ devPot E P W i ℓ := by
  have hℓq : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
  have hsi : sat E W i < ℓ := by
    rw [levelSet, Finset.mem_filter] at hi
    exact hi.2
  have hP' := hP
  obtain ⟨hpaynn, -, -, hsum1, -⟩ := hP'
  set s : ℕ := sat E W i with hs
  set m : ℚ := maxPay P W i with hm
  have hcast : (s : ℚ) < ℓ := by exact_mod_cast hsi
  -- total payments equal payments on `A_i ∩ W`
  have htot : ∑ c, P.pay i c = ∑ c ∈ E.approves i ∩ W, P.pay i c := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c _ hc
    rw [Finset.mem_inter] at hc
    push_neg at hc
    by_cases hcW : c ∈ W
    · exact pay_eq_zero_off_approves E W hP i c (fun h => hc h hcW)
    · exact pay_eq_zero_of_supports E W hP i c hcW
  have hbound : ∑ c ∈ E.approves i ∩ W, P.pay i c ≤ (s : ℚ) * m := by
    calc ∑ c ∈ E.approves i ∩ W, P.pay i c
        ≤ ∑ _c ∈ E.approves i ∩ W, m := by
          apply Finset.sum_le_sum
          intro c hc
          exact pay_le_maxPay W i (Finset.mem_inter.mp hc).2
      _ = (s : ℚ) * m := by
          rw [Finset.sum_const, nsmul_eq_mul, hs]
          rfl
  have hrem : P.rem i = 1 - ∑ c, P.pay i c := by
    have := hsum1 i
    linarith [this]
  by_contra hlt
  push_neg at hlt
  unfold devPot at hlt
  have hm' : m < 1 / (ℓ : ℚ) := lt_of_le_of_lt (le_max_right _ _) hlt
  have hrem' : P.rem i / ((ℓ : ℚ) - s) < 1 / (ℓ : ℚ) :=
    lt_of_le_of_lt (le_max_left _ _) hlt
  have hpos : (0 : ℚ) < (ℓ : ℚ) - s := by linarith
  have hrem'' : P.rem i < ((ℓ : ℚ) - s) / ℓ := by
    have h1 : P.rem i / ((ℓ : ℚ) - s) * ((ℓ : ℚ) - s) < (1 / (ℓ : ℚ)) * ((ℓ : ℚ) - s) :=
      mul_lt_mul_of_pos_right hrem' hpos
    rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at h1
    have h2 : (1 / (ℓ : ℚ)) * ((ℓ : ℚ) - s) = ((ℓ : ℚ) - s) / ℓ := by ring
    linarith [h1]
  have htotal : (1 : ℚ) < 1 := by
    have hmnn : 0 ≤ m := maxPay_nonneg W i
    have hsm : (s : ℚ) * m ≤ (s : ℚ) * (1 / (ℓ : ℚ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hm') (by positivity)
    have h1 : (1 : ℚ) = P.rem i + ∑ c, P.pay i c := (hsum1 i).symm
    have h2 : ∑ c, P.pay i c ≤ (s : ℚ) * m := by rw [htot]; exact hbound
    have h3 : (s : ℚ) / (ℓ : ℚ) + ((ℓ : ℚ) - s) / ℓ = 1 := by
      rw [← add_div]
      have he : (s : ℚ) + ((ℓ : ℚ) - s) = ℓ := by ring
      rw [he, div_self (ne_of_gt hℓq)]
    have h4 : (s : ℚ) * (1 / (ℓ : ℚ)) = (s : ℚ) / ℓ := by ring
    linarith [h1, h2, hrem'', hsm, h3, h4]
  exact lt_irrefl 1 htotal



theorem pay_eq_zero_of_supports2 {P : PaymentSystem V C} (hP : Supports E P W) (i : V) :
    ∀ c, c ∉ W → P.pay i c = 0 := by
  intro c hc
  have h5 := hP.2.2.2.2 c hc
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hP.1 j c)).mp h5 i (Finset.mem_univ i)

theorem pay_le_bpiPot {P : PaymentSystem V C} (i : V) {c : C} (hc : c ∈ W) :
    P.pay i c ≤ bpiPot P W i :=
  le_trans (pay_le_maxPay W i hc) (le_max_right _ _)

theorem rem_le_bpiPot {P : PaymentSystem V C} (i : V) :
    P.rem i ≤ bpiPot P W i := le_max_left _ _

theorem bpiPot_nonneg {P : PaymentSystem V C} (hP : Supports E P W) (i : V) :
    0 ≤ bpiPot P W i :=
  le_trans (hP.2.1 i) (rem_le_bpiPot W i)

theorem pay_eq_zero_off2 {P : PaymentSystem V C} (hP : Supports E P W) (i : V) :
    ∀ c, c ∉ E.approves i ∩ W → P.pay i c = 0 := by
  intro c hc
  by_cases hcW : c ∈ W
  · apply pay_eq_zero_off_approves E W hP i c
    intro ha
    exact hc (Finset.mem_inter.mpr ⟨ha, hcW⟩)
  · exact pay_eq_zero_of_supports2 E W hP i c hcW

/-- Swap a candidate sum of approver sums into a voter sum over `A_i ∩ X`. -/
theorem swap_sum (X : Finset C) (S : Finset V) (f : V → C → ℚ) :
    ∑ c ∈ X, ∑ i ∈ approversIn E S c, f i c
      = ∑ i ∈ S, ∑ c ∈ X ∩ E.approves i, f i c := by
  have h1 : ∀ c, ∑ i ∈ approversIn E S c, f i c
      = ∑ i ∈ S, if c ∈ E.approves i then f i c else 0 := by
    intro c
    rw [approversIn, Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]

/-- Partition card: `(A ∩ W).card = (A ∩ (T ∩ W)).card + (A ∩ (W \ T)).card`. -/
theorem card_part1 (A T : Finset C) :
    (A ∩ W).card = (A ∩ (T ∩ W)).card + (A ∩ (W \ T)).card := by
  have e1 : A ∩ (T ∩ W) = (A ∩ W) ∩ T := by
    ext c
    simp only [Finset.mem_inter]
    tauto
  have e2 : A ∩ (W \ T) = (A ∩ W) \ T := by
    ext c
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [e1, e2]
  have h := Finset.card_sdiff_add_card_inter (s := A ∩ W) (t := T)
  omega

/-- Partition card: `(A ∩ T).card = (A ∩ (T ∩ W)).card + (A ∩ (T \ W)).card`. -/
theorem card_part2 (A T : Finset C) :
    (A ∩ T).card = (A ∩ (T ∩ W)).card + (A ∩ (T \ W)).card := by
  have e1 : A ∩ (T ∩ W) = (A ∩ T) ∩ W := by
    ext c
    simp only [Finset.mem_inter]
    tauto
  have e2 : A ∩ (T \ W) = (A ∩ T) \ W := by
    ext c
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [e1, e2]
  have h := Finset.card_sdiff_add_card_inter (s := A ∩ T) (t := W)
  omega

theorem sum_partW {P : PaymentSystem V C} (A T : Finset C) (i : V) :
    ∑ c ∈ A ∩ W, P.pay i c
      = (∑ c ∈ A ∩ (T ∩ W), P.pay i c) + ∑ c ∈ A ∩ (W \ T), P.pay i c := by
  have e1 : A ∩ (T ∩ W) = (A ∩ W) ∩ T := by
    ext c
    simp only [Finset.mem_inter]
    tauto
  have e2 : A ∩ (W \ T) = (A ∩ W) \ T := by
    ext c
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [e1, e2]
  have h := Finset.sum_sdiff (s₁ := (A ∩ W) ∩ T) (s₂ := A ∩ W)
    (f := fun c => P.pay i c) Finset.inter_subset_left
  rw [← h]
  have e3 : (A ∩ W) \ ((A ∩ W) ∩ T) = (A ∩ W) \ T := by
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [e3]
  ring

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : Election V C) (W : Finset C) (h : CorePlus E W) : Core E W := by
  obtain ⟨P, hP, hcap, hpower⟩ := h
  intro S T hdev
  obtain ⟨Sne, hcard, hbetter⟩ := hdev
  -- (A) capped payments into `T ∩ W` over `S`
  have hA : ∑ i ∈ S, ∑ c ∈ E.approves i ∩ (T ∩ W), P.pay i c
      ≤ (T ∩ W).card * quota E := by
    have h1 : ∑ i ∈ S, ∑ c ∈ E.approves i ∩ (T ∩ W), P.pay i c
        ≤ ∑ c ∈ T ∩ W, ∑ i ∈ approversIn E Finset.univ c, P.pay i c := by
      rw [swap_sum E (T ∩ W) Finset.univ (fun i c => P.pay i c)]
      have hterm : ∀ i : V, (∑ c ∈ E.approves i ∩ (T ∩ W), P.pay i c)
          ≤ ∑ c ∈ (T ∩ W) ∩ E.approves i, P.pay i c := by
        intro i
        rw [Finset.inter_comm (T ∩ W) (E.approves i)]
      have hnn : ∀ i : V, 0 ≤ ∑ c ∈ (T ∩ W) ∩ E.approves i, P.pay i c := by
        intro i
        apply Finset.sum_nonneg
        intro c _
        exact hP.1 i c
      calc ∑ i ∈ S, ∑ c ∈ E.approves i ∩ (T ∩ W), P.pay i c
          ≤ ∑ i ∈ S, ∑ c ∈ (T ∩ W) ∩ E.approves i, P.pay i c :=
            Finset.sum_le_sum fun i _ => hterm i
        _ ≤ ∑ i, ∑ c ∈ (T ∩ W) ∩ E.approves i, P.pay i c :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              (fun i _ _ => hnn i)
    have h2 : ∑ c ∈ T ∩ W, ∑ i ∈ approversIn E Finset.univ c, P.pay i c
        ≤ (T ∩ W).card * quota E := by
      calc ∑ c ∈ T ∩ W, ∑ i ∈ approversIn E Finset.univ c, P.pay i c
          ≤ ∑ _c ∈ T ∩ W, quota E :=
            Finset.sum_le_sum fun c hc => hcap c (Finset.mem_inter.mp hc).2
        _ = (T ∩ W).card * quota E := by rw [Finset.sum_const, nsmul_eq_mul]
    exact le_trans h1 h2
  -- (B) bpiPower over `T \ W` dominating the `S`-sum of `cardT' * D`
  have hB : ∑ i ∈ S, (E.approves i ∩ (T \ W)).card * bpiPot P W i
      ≤ (T \ W).card * quota E := by
    have h1 : ∑ i ∈ S, (E.approves i ∩ (T \ W)).card * bpiPot P W i
        = ∑ c ∈ T \ W, ∑ i ∈ approversIn E S c, bpiPot P W i := by
      rw [swap_sum E (T \ W) S (fun i _ => bpiPot P W i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.inter_comm (T \ W) (E.approves i), Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ c ∈ T \ W, ∑ i ∈ approversIn E S c, bpiPot P W i
        ≤ ∑ c ∈ T \ W, bpiPower E P W c := by
      apply Finset.sum_le_sum
      intro c _
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (s := approversIn E S c) (t := approversIn E Finset.univ c)
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          (Finset.mem_filter.mp hi).2⟩
      · intro i _ _
        exact bpiPot_nonneg E W hP i
    have h3 : ∑ c ∈ T \ W, bpiPower E P W c ≤ (T \ W).card * quota E := by
      calc ∑ c ∈ T \ W, bpiPower E P W c
          ≤ ∑ _c ∈ T \ W, quota E := by
            apply Finset.sum_le_sum
            intro c hc
            exact le_of_lt (hpower c (Finset.mem_sdiff.mp hc).2)
        _ = (T \ W).card * quota E := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    exact le_trans h2 h3
  -- (C) per-voter: `1 ≤ payTW + cardWT * D + rem`, and `cardWT * D + rem ≤ cardT' * D`
  have hC : ∀ i ∈ S, (1 : ℚ) ≤
      (∑ c ∈ E.approves i ∩ (T ∩ W), P.pay i c)
        + (E.approves i ∩ (T \ W)).card * bpiPot P W i := by
    intro i hiS
    have hsum1 : P.rem i + ∑ c, P.pay i c = 1 := hP.2.2.2.1 i
    have htot : ∑ c, P.pay i c = ∑ c ∈ E.approves i ∩ W, P.pay i c := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c _ hc
      rw [Finset.mem_inter] at hc
      push Not at hc
      by_cases hcW : c ∈ W
      · exact pay_eq_zero_off_approves E W hP i c (fun ha => hc ha hcW)
      · exact pay_eq_zero_of_supports2 E W hP i c hcW
    have hsplit := sum_partW (P := P) W (E.approves i) T i
    have hpayWT : ∑ c ∈ E.approves i ∩ (W \ T), P.pay i c
        ≤ (E.approves i ∩ (W \ T)).card * bpiPot P W i := by
      calc ∑ c ∈ E.approves i ∩ (W \ T), P.pay i c
          ≤ ∑ _c ∈ E.approves i ∩ (W \ T), bpiPot P W i := by
            apply Finset.sum_le_sum
            intro c hc
            exact pay_le_bpiPot W i (Finset.mem_sdiff.mp (Finset.mem_inter.mp hc).2).1
        _ = (E.approves i ∩ (W \ T)).card * bpiPot P W i := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hrem : P.rem i ≤ bpiPot P W i := rem_le_bpiPot W i
    have hD0 : 0 ≤ bpiPot P W i := bpiPot_nonneg E W hP i
    have hcardT : (E.approves i ∩ T).card
        = (E.approves i ∩ (T ∩ W)).card + (E.approves i ∩ (T \ W)).card :=
      card_part2 W (E.approves i) T
    have hcardW : sat E W i
        = (E.approves i ∩ (T ∩ W)).card + (E.approves i ∩ (W \ T)).card :=
      card_part1 W (E.approves i) T
    have hsat : sat E W i + 1 ≤ (E.approves i ∩ T).card := hbetter i hiS
    -- `cardWT + 1 ≤ cardT'` in ℕ, then multiply by `D ≥ 0`
    have hkey : (E.approves i ∩ (W \ T)).card + 1
        ≤ (E.approves i ∩ (T \ W)).card := by omega
    have hkeyq : ((E.approves i ∩ (W \ T)).card : ℚ) * bpiPot P W i + bpiPot P W i
        ≤ (E.approves i ∩ (T \ W)).card * bpiPot P W i := by
      have hle : (((E.approves i ∩ (W \ T)).card : ℚ) + 1)
          ≤ (E.approves i ∩ (T \ W)).card := by exact_mod_cast hkey
      have := mul_le_mul_of_nonneg_right hle hD0
      push_cast at this ⊢
      linarith [this]
    linarith [hsum1, htot, hsplit, hpayWT, hrem, hkeyq]
  -- (D) sum (C) over S and conclude
  have hD : (S.card : ℚ) ≤
      (∑ i ∈ S, ∑ c ∈ E.approves i ∩ (T ∩ W), P.pay i c)
        + ∑ i ∈ S, (E.approves i ∩ (T \ W)).card * bpiPot P W i := by
    calc (S.card : ℚ) = ∑ _i ∈ S, (1 : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hC
  -- (E) `|T| * quota = |T∩W| * quota + |T\W| * quota ≤ |S|` contradicts `hcard` needs strict:
  -- `hcard : |T| * quota ≤ |S|`; chains give `|S| ≤ |T| * quota` with equality possible?!
  -- Sharpen (B): the bpiPower bound is strict (`< quota`) when `T \ W` nonempty;
  -- if `T \ W` empty then `cardT' = 0` for all i, and (C) gives `1 ≤ payTW`, whence
  -- `|S| ≤ Σ payTW ≤ |T∩W| * quota = |T| * quota` — still not strict. But if `T ⊆ W`,
  -- `sat_T = sat_W` for every voter, contradicting `hbetter` on the nonempty `S`.
  by_cases hne : (T \ W).Nonempty
  · have hB' : ∑ i ∈ S, (E.approves i ∩ (T \ W)).card * bpiPot P W i
        < (T \ W).card * quota E := by
      have h1 : ∑ i ∈ S, (E.approves i ∩ (T \ W)).card * bpiPot P W i
          = ∑ c ∈ T \ W, ∑ i ∈ approversIn E S c, bpiPot P W i := by
        rw [swap_sum E (T \ W) S (fun i _ => bpiPot P W i)]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.inter_comm (T \ W) (E.approves i), Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ c ∈ T \ W, ∑ i ∈ approversIn E S c, bpiPot P W i
          ≤ ∑ c ∈ T \ W, bpiPower E P W c := by
        apply Finset.sum_le_sum
        intro c _
        unfold bpiPower
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (s := approversIn E S c) (t := approversIn E Finset.univ c)
        · intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            (Finset.mem_filter.mp hi).2⟩
        · intro i _ _
          exact bpiPot_nonneg E W hP i
      have h3 : ∑ c ∈ T \ W, bpiPower E P W c < (T \ W).card * quota E := by
        have hsum_eq : (T \ W).card * quota E
            = ∑ _c ∈ T \ W, quota E := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [hsum_eq]
        obtain ⟨c0, hc0⟩ := hne
        have hle : ∀ c ∈ T \ W, bpiPower E P W c ≤ quota E :=
          fun c hc => le_of_lt (hpower c (Finset.mem_sdiff.mp hc).2)
        have hlt : bpiPower E P W c0 < quota E :=
          hpower c0 (Finset.mem_sdiff.mp hc0).2
        exact Finset.sum_lt_sum hle ⟨c0, hc0, hlt⟩
      rw [h1]
      exact lt_of_le_of_lt h2 h3
    have hTcard : (T.card : ℚ) * quota E
        = (T ∩ W).card * quota E + (T \ W).card * quota E := by
      have h1 : T.card = (T ∩ W).card + (T \ W).card := by
        have h := Finset.card_sdiff_add_card_inter (s := T) (t := W)
        omega
      have h2 : ((T.card : ℚ)) = (T ∩ W).card + (T \ W).card := by exact_mod_cast h1
      push_cast at h2
      rw [h2]; ring
    have hcontra : (T.card : ℚ) * quota E < S.card := by
      rw [hTcard]
      linarith [hD, hA, hB']
    linarith [hcard, hcontra]
  · -- T ⊆ W: sat_T ≤ sat_W everywhere, contradicting hbetter on nonempty S
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsubW : T ⊆ W := by
      rwa [Finset.sdiff_eq_empty_iff_subset] at hne
    obtain ⟨i, hiS⟩ := Sne
    have hle : (E.approves i ∩ T).card ≤ (E.approves i ∩ W).card :=
      Finset.card_le_card (Finset.inter_subset_inter (le_refl _) hsubW)
    have := hbetter i hiS
    unfold sat at this
    omega

