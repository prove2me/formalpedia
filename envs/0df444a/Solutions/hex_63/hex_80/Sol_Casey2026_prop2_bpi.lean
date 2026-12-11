-- Prove2me | solution 1 for Casey2026.prop2_bpi
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-11T09:03:39.182863+00:00
-- url     : https://prove2.me/submissions/0b328aee-66d2-4426-98c2-569b61d28ffc

import Mathlib
import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Casey2026

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]

section basics
variable {E : Election V C} {P : PaymentSystem V C} {W : Finset C}

theorem pay_zero_of_not_approved (h : Supports E P W) {i : V} {c : C}
    (hc : c ∉ E.approves i) : P.pay i c = 0 := by
  have h3 := h.2.2.1 i
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun c _ => h.1 i c)] at h3
  exact h3 c (by simp [hc])

theorem pay_zero_of_not_mem (h : Supports E P W) {i : V} {c : C} (hc : c ∉ W) :
    P.pay i c = 0 := by
  have h5 := h.2.2.2.2 c hc
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h.1 i c)] at h5
  exact h5 i (Finset.mem_univ i)

theorem sum_pay_eq (h : Supports E P W) (i : V) :
    ∑ c, P.pay i c = ∑ c ∈ E.approves i ∩ W, P.pay i c := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) (fun c _ hc => ?_)
  rw [Finset.mem_inter, not_and_or] at hc
  rcases hc with hc | hc
  · exact pay_zero_of_not_approved h hc
  · exact pay_zero_of_not_mem h hc

theorem rem_add_sum (h : Supports E P W) (i : V) :
    P.rem i + ∑ c ∈ E.approves i ∩ W, P.pay i c = 1 := by
  rw [← sum_pay_eq h]; exact h.2.2.2.1 i

theorem maxPay_nonneg (i : V) : 0 ≤ maxPay P W i :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem pay_le_maxPay {i : V} {c : C} (hc : c ∈ W) : P.pay i c ≤ maxPay P W i :=
  (Finset.le_fold_max _).2 (Or.inr ⟨c, hc, le_rfl⟩)

theorem sum_approvers_pay (h : Supports E P W) (c : C) :
    ∑ i, P.pay i c = ∑ i ∈ approversIn E Finset.univ c, P.pay i c := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => ?_)
  simp only [approversIn, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact pay_zero_of_not_approved h hi

omit [Fintype C] [DecidableEq C] in
theorem quota_nonneg (E : Election V C) : 0 ≤ quota E := by unfold quota; positivity

omit [Fintype V] [Fintype C] in
/-- Double counting over approvals. -/
theorem double_count (E : Election V C) (S : Finset V) (T : Finset C) (f : V → ℚ) :
    ∑ c ∈ T, ∑ i ∈ approversIn E S c, f i = ∑ i ∈ S, ((E.approves i ∩ T).card : ℚ) * f i := by
  simp only [approversIn, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.inter_comm]

end basics

/-- Lemma 7: a core-deviating group has a candidate `c ∈ T` with
`∑_{i ∈ S ∩ N_c} 1/(s_i + 1) ≥ n/k`. -/
theorem lemma7 (E : Election V C) {W : Finset C} {S : Finset V} {T : Finset C}
    (h : IsCoreDeviating E W S T) :
    ∃ c ∈ T, quota E ≤ ∑ i ∈ approversIn E S c, (1 : ℚ) / (sat E W i + 1) := by
  obtain ⟨⟨i0, hi0⟩, hsize, hpref⟩ := h
  have hT : T.Nonempty := by
    have := hpref i0 hi0
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < (E.approves i0 ∩ T).card)
    exact ⟨c, (Finset.mem_inter.1 hc).2⟩
  refine Finset.exists_le_of_sum_le hT ?_
  rw [Finset.sum_const, nsmul_eq_mul, double_count]
  refine le_trans hsize ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hlt := hpref i hi
  have hpos : (0 : ℚ) < sat E W i + 1 := by positivity
  rw [Nat.cast_one, mul_one_div, le_div_iff₀ hpos, one_mul]
  unfold sat
  exact_mod_cast hlt

/-- Lemma 13: an FJR-deviating group at level `ℓ ≥ 1` has a candidate `c ∈ T` with
`∑_{i ∈ S_ℓ ∩ N_c} 1/ℓ ≥ n/k`. -/
theorem lemma13 (E : Election V C) {W : Finset C} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {S : Finset V}
    {T : Finset C} (h : IsFJRDeviating E W ℓ S T) :
    ∃ c ∈ T, quota E ≤ ((approversIn E (levelSet E W ℓ) c).card : ℚ) / ℓ := by
  obtain ⟨⟨i0, hi0⟩, hsize, hlow, hcnt⟩ := h
  have hT : T.Nonempty := by
    have := hcnt i0 hi0
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < (E.approves i0 ∩ T).card)
    exact ⟨c, (Finset.mem_inter.1 hc).2⟩
  refine Finset.exists_le_of_sum_le hT ?_
  have hcard : ∀ c, ((approversIn E (levelSet E W ℓ) c).card : ℚ) / ℓ =
      ∑ i ∈ approversIn E (levelSet E W ℓ) c, (1 : ℚ) / ℓ := by
    intro c; rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  simp_rw [hcard]
  rw [Finset.sum_const, nsmul_eq_mul, double_count]
  have hSsub : S ⊆ levelSet E W ℓ := fun i hi => by
    simp [levelSet, hlow i hi]
  refine le_trans hsize (le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hSsub
    (fun i _ _ => by positivity)))
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hpos : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
  rw [Nat.cast_one, mul_one_div, le_div_iff₀ hpos, one_mul]
  exact_mod_cast hcnt i hi


theorem card_relation (A W T : Finset C)
    (h : (A ∩ W).card < (A ∩ T).card) :
    ((A ∩ W).filter (fun c => c ∉ T)).card + 1 ≤ (A ∩ (T \ W)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := A ∩ W) (fun c => c ∈ T)
  have h2 := Finset.card_filter_add_card_filter_not (s := A ∩ T) (fun c => c ∈ W)
  have e1 : (A ∩ W).filter (fun c => c ∈ T) = (A ∩ T).filter (fun c => c ∈ W) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
  have e2 : (A ∩ T).filter (fun c => ¬ c ∈ W) = A ∩ (T \ W) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]; tauto
  rw [e1] at h1
  rw [e2] at h2
  omega

/-- Lemma 6: Core+ implies Core. -/
theorem lemma6 (E : Election V C) (W : Finset C) (h : CorePlus E W) : Core E W := by
  rintro S T ⟨⟨i0, hi0⟩, hsize, hpref⟩
  obtain ⟨P, hsup, hcap, hpow⟩ := h
  set d : V → ℚ := fun i => bpiPot P W i with hd
  have hd0 : ∀ i, 0 ≤ d i := fun i => le_trans (maxPay_nonneg i) (le_max_right _ _)
  have hvoter : ∀ i ∈ S, (1 : ℚ) ≤ ∑ c ∈ T ∩ W, P.pay i c +
      ((E.approves i ∩ (T \ W)).card : ℚ) * d i := by
    intro i hi
    have hcr := card_relation (E.approves i) W T (hpref i hi)
    rw [← rem_add_sum hsup i, ← Finset.sum_filter_add_sum_filter_not (E.approves i ∩ W)
      (fun c => c ∈ T)]
    have a1 : ∑ c ∈ (E.approves i ∩ W).filter (fun c => c ∈ T), P.pay i c ≤
        ∑ c ∈ T ∩ W, P.pay i c := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) (fun c _ _ => hsup.1 i c)
      simp only [Finset.mem_filter, Finset.mem_inter] at hc ⊢; exact ⟨hc.2, hc.1.2⟩
    have a2 : ∑ c ∈ (E.approves i ∩ W).filter (fun c => c ∉ T), P.pay i c ≤
        ((E.approves i ∩ W).filter (fun c => c ∉ T)).card * d i := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ (fun c hc => ?_)
      simp only [Finset.mem_filter, Finset.mem_inter] at hc
      exact le_trans (pay_le_maxPay hc.1.2) (le_max_right _ _)
    have a3 : P.rem i ≤ d i := le_max_left _ _
    have a4 : (((E.approves i ∩ W).filter (fun c => c ∉ T)).card : ℚ) + 1 ≤
        (E.approves i ∩ (T \ W)).card := by exact_mod_cast hcr
    nlinarith [hd0 i]
  have hTW : (T \ W).Nonempty := by
    have := card_relation (E.approves i0) W T (hpref i0 hi0)
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < (E.approves i0 ∩ (T \ W)).card)
    exact ⟨c, (Finset.mem_inter.1 hc).2⟩
  have hsum : (S.card : ℚ) ≤ ∑ c ∈ T ∩ W, ∑ i ∈ S, P.pay i c +
      ∑ c ∈ T \ W, ∑ i ∈ approversIn E S c, d i := by
    rw [double_count, Finset.sum_comm, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones,
      Nat.cast_sum]
    exact Finset.sum_le_sum (fun i hi => by simpa using hvoter i hi)
  have hA : ∑ c ∈ T ∩ W, ∑ i ∈ S, P.pay i c ≤ ∑ c ∈ T ∩ W, quota E := by
    refine Finset.sum_le_sum (fun c hc => ?_)
    have hcW := (Finset.mem_inter.1 hc).2
    calc ∑ i ∈ S, P.pay i c ≤ ∑ i, P.pay i c :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => hsup.1 i c)
      _ = ∑ i ∈ approversIn E Finset.univ c, P.pay i c := sum_approvers_pay hsup c
      _ ≤ quota E := hcap c hcW
  have hB : ∑ c ∈ T \ W, ∑ i ∈ approversIn E S c, d i < ∑ c ∈ T \ W, quota E := by
    refine Finset.sum_lt_sum_of_nonempty hTW (fun c hc => ?_)
    have hcW := (Finset.mem_sdiff.1 hc).2
    refine lt_of_le_of_lt ?_ (hpow c hcW)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => hd0 i)
    simp only [approversIn, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2
  have hT : (T.card : ℚ) = (T ∩ W).card + (T \ W).card := by
    exact_mod_cast (Finset.card_inter_add_card_sdiff T W).symm
  rw [Finset.sum_const, nsmul_eq_mul] at hA hB
  have : (S.card : ℚ) < T.card * quota E := by rw [hT]; linarith
  linarith

/-- The zero-payment system: every voter keeps remainder `1`. -/
def zeroPay : PaymentSystem V C where
  pay _ _ := 0
  rem _ := 1

theorem zeroPay_supports (E : Election V C) (W : Finset C) : Supports E zeroPay W := by
  refine ⟨fun _ _ => le_rfl, fun _ => zero_le_one, fun _ => ?_, fun _ => ?_, fun _ _ => ?_⟩ <;>
    simp [zeroPay]

theorem zeroPay_capped (E : Election V C) (W : Finset C) : Capped E zeroPay W := by
  intro c _; simp [zeroPay, quota_nonneg]

theorem maxPay_zeroPay (W : Finset C) (i : V) : maxPay (zeroPay (V := V) (C := C)) W i = 0 :=
  le_antisymm ((Finset.fold_max_le _).2 ⟨le_rfl, fun _ _ => le_rfl⟩) (maxPay_nonneg i)

/-- Proposition 1: BPI implies 2-Core+. -/
theorem prop1 (E : Election V C) (W : Finset C) (h : BPI E W) : TwoCorePlus E W := by
  refine ⟨zeroPay, zeroPay_supports E W, zeroPay_capped E W, fun c hc => ?_⟩
  refine lt_of_le_of_lt (le_of_eq ?_) (h c hc)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold devPot
  rw [maxPay_zeroPay]
  have : ((2 * sat E W i + 1 : ℕ) : ℚ) - sat E W i = sat E W i + 1 := by push_cast; ring
  rw [this]
  simp only [zeroPay]
  exact max_eq_left (by positivity)

/-- Proposition 5: EJR+ implies 2-FJR+. -/
theorem prop5 (E : Election V C) (W : Finset C) (h : EJRPlus E W) : TwoFJRPlus E W := by
  intro ℓ hℓ hℓk
  refine ⟨zeroPay, zeroPay_supports E W, zeroPay_capped E W, fun c hc => ?_⟩
  set X := approversIn E (levelSet E W ℓ) c
  have hXlt : (X.card : ℚ) < ℓ * quota E := by
    by_contra hcon
    refine h ℓ hℓ hℓk X ⟨not_lt.1 hcon, fun i hi => ?_, c, hc, fun i hi => ?_⟩
    · simp only [X, approversIn, levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi.1
    · simp only [X, approversIn, Finset.mem_filter] at hi; exact hi.2
  have hℓpos : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
  have hterm : ∀ i ∈ X, devPot E zeroPay W i (2 * ℓ) ≤ 1 / ℓ := by
    intro i hi
    simp only [X, approversIn, levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hs : (sat E W i : ℚ) + 1 ≤ ℓ := by exact_mod_cast hi.1
    unfold devPot
    rw [maxPay_zeroPay]
    simp only [zeroPay]
    refine max_le ?_ (by positivity)
    rw [div_le_div_iff₀ (by push_cast; linarith) hℓpos]
    push_cast; linarith
  calc ∑ i ∈ X, devPot E zeroPay W i (2 * ℓ) ≤ ∑ i ∈ X, (1 : ℚ) / ℓ := Finset.sum_le_sum hterm
    _ = X.card / ℓ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ < quota E := by rw [div_lt_iff₀ hℓpos]; linarith


section uniform
variable (E : Election V C) (W : Finset C)

theorem rem_ge {P : PaymentSystem V C} (h : Supports E (P := P) W) (i : V) :
    1 - (sat E W i : ℚ) * maxPay P W i ≤ P.rem i := by
  have h1 := rem_add_sum h i
  have h2 : ∑ c ∈ E.approves i ∩ W, P.pay i c ≤ (sat E W i : ℚ) * maxPay P W i := by
    unfold sat; rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun c hc => pay_le_maxPay (Finset.mem_inter.1 hc).2)
  linarith

/-- The lower bound behind Lemma 1: every supporting payment system gives each voter of `S_ℓ` a
deviating potential of at least `1/ℓ`. -/
theorem devPot_ge {P : PaymentSystem V C} (h : Supports E P W) {i : V} {ℓ : ℕ}
    (hs : sat E W i < ℓ) : 1 / (ℓ : ℚ) ≤ devPot E P W i ℓ := by
  have hsℓ : (sat E W i : ℚ) < ℓ := by exact_mod_cast hs
  have hℓ : (0 : ℚ) < ℓ := lt_of_le_of_lt (Nat.cast_nonneg _) hsℓ
  by_cases hm : 1 / (ℓ : ℚ) ≤ maxPay P W i
  · exact le_trans hm (le_max_right _ _)
  · rw [not_le] at hm
    refine le_trans ?_ (le_max_left _ _)
    have hr := rem_ge E W h i
    have hsn : (0 : ℚ) ≤ sat E W i := Nat.cast_nonneg _
    rw [le_div_iff₀ (by linarith)]
    have : (sat E W i : ℚ) * maxPay P W i ≤ (sat E W i : ℚ) * (1 / ℓ) :=
      mul_le_mul_of_nonneg_left hm.le hsn
    have e : 1 / (ℓ : ℚ) * (ℓ - sat E W i) = 1 - sat E W i * (1 / ℓ) := by field_simp
    linarith

theorem uniformLevel_supports {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : Supports E (uniformLevel E W ℓ) W := by
  have hℓ' : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
  refine ⟨fun i c => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun c hc => ?_⟩
  · simp only [uniformLevel]; split_ifs <;> positivity
  · simp only [uniformLevel]; split_ifs with h
    · have : (sat E W i : ℚ) < ℓ := by exact_mod_cast h
      exact div_nonneg (by linarith) hℓ'.le
    · exact zero_le_one
  · refine Finset.sum_eq_zero (fun c hc => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp [uniformLevel, hc]
  · simp only [uniformLevel]
    by_cases h : sat E W i < ℓ
    · simp only [h, true_and, if_true]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      unfold sat at *
      field_simp
      ring
    · simp [h]
  · refine Finset.sum_eq_zero (fun i _ => ?_)
    simp [uniformLevel, hc]

theorem uniformLevel_devPot {ℓ : ℕ} {i : V} (hs : sat E W i < ℓ) :
    devPot E (uniformLevel E W ℓ) W i ℓ = 1 / ℓ := by
  have hsℓ : (sat E W i : ℚ) < ℓ := by exact_mod_cast hs
  have hℓ : (0 : ℚ) < ℓ := lt_of_le_of_lt (Nat.cast_nonneg _) hsℓ
  unfold devPot
  have h1 : (uniformLevel E W ℓ).rem i / ((ℓ : ℚ) - sat E W i) = 1 / ℓ := by
    simp only [uniformLevel, hs, if_true]
    have hne : (ℓ : ℚ) - sat E W i ≠ 0 := (by linarith : (0 : ℚ) < ℓ - sat E W i).ne'
    field_simp
  have h2 : maxPay (uniformLevel E W ℓ) W i ≤ 1 / ℓ := by
    refine (Finset.fold_max_le _).2 ⟨by positivity, fun c _ => ?_⟩
    simp only [uniformLevel]; split_ifs <;> first | exact le_rfl | positivity
  rw [h1]; exact max_eq_left h2

theorem uniformLevel_devPower {ℓ : ℕ} (c : C) :
    devPower E (uniformLevel E W ℓ) W ℓ c =
      ((approversIn E (levelSet E W ℓ) c).card : ℚ) / ℓ := by
  unfold devPower
  rw [Finset.sum_congr rfl (fun i hi => uniformLevel_devPot E W (by
    simp only [approversIn, levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi.1)), Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Lemma 1: the uniform payment system at level `ℓ` supports `W` and minimizes every deviating
potential `d_i(ℓ)` (`i ∈ S_ℓ`) and every deviation power `δ_c(ℓ)` simultaneously. -/
theorem lemma1 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Supports E (uniformLevel E W ℓ) W ∧
      ∀ P, Supports E P W →
        (∀ i ∈ levelSet E W ℓ, devPot E (uniformLevel E W ℓ) W i ℓ ≤ devPot E P W i ℓ) ∧
        ∀ c, devPower E (uniformLevel E W ℓ) W ℓ c ≤ devPower E P W ℓ c := by
  refine ⟨uniformLevel_supports E W hℓ, fun P hP => ⟨fun i hi => ?_, fun c => ?_⟩⟩
  · simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [uniformLevel_devPot E W hi]; exact devPot_ge E W hP hi
  · unfold devPower
    refine Finset.sum_le_sum (fun i hi => ?_)
    simp only [approversIn, levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [uniformLevel_devPot E W hi.1]; exact devPot_ge E W hP hi.1

theorem ejr_card_lt (h : EJRPlus E W) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hk : ℓ ≤ E.k) {c : C}
    (hc : c ∉ W) : ((approversIn E (levelSet E W ℓ) c).card : ℚ) < ℓ * quota E := by
  by_contra hcon
  refine h ℓ hℓ hk _ ⟨not_lt.1 hcon, fun i hi => ?_, c, hc, fun i hi => ?_⟩
  · simp only [approversIn, levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi.1
  · simp only [approversIn, Finset.mem_filter] at hi; exact hi.2

/-- Lemma 2: Definitions 3 and 4 (EJR+) are equivalent. -/
theorem lemma2 : EJRPlus E W ↔ EJRPlusPay E W := by
  constructor
  · intro h ℓ hℓ hk
    refine ⟨uniformLevel E W ℓ, uniformLevel_supports E W hℓ, fun c hc => ?_⟩
    have hℓ' : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
    rw [uniformLevel_devPower, div_lt_iff₀ hℓ', mul_comm]
    exact ejr_card_lt E W h hℓ hk hc
  · rintro h ℓ hℓ hk S ⟨hsize, hlow, c, hc, hall⟩
    obtain ⟨P, hP, hpow⟩ := h ℓ hℓ hk
    have hℓ' : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
    have hsub : S ⊆ approversIn E (levelSet E W ℓ) c := fun i hi => by
      simp [approversIn, levelSet, hlow i hi, hall i hi]
    have h1 := (lemma1 E W hℓ).2 P hP |>.2 c
    rw [uniformLevel_devPower] at h1
    have h2 : (S.card : ℚ) ≤ (approversIn E (levelSet E W ℓ) c).card := by
      exact_mod_cast Finset.card_le_card hsub
    have h3 := hpow c hc
    have h4 : quota E ≤ ((approversIn E (levelSet E W ℓ) c).card : ℚ) / ℓ := by
      rw [le_div_iff₀ hℓ']; linarith
    linarith

theorem uniformBPI_supports : Supports E (uniformBPI E W) W := by
  refine ⟨fun i c => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun c hc => ?_⟩
  · simp only [uniformBPI]; split_ifs <;> positivity
  · simp only [uniformBPI]; positivity
  · refine Finset.sum_eq_zero (fun c hc => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp [uniformBPI, hc]
  · simp only [uniformBPI]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    unfold sat
    field_simp
    ring
  · refine Finset.sum_eq_zero (fun i _ => ?_)
    simp [uniformBPI, hc]

theorem bpiPot_eq (P : PaymentSystem V C) (i : V) :
    bpiPot P W i = devPot E P W i (sat E W i + 1) := by
  unfold bpiPot devPot; push_cast; rw [add_sub_cancel_left, div_one]

theorem uniformBPI_bpiPot (i : V) : bpiPot (uniformBPI E W) W i = 1 / ((sat E W i : ℚ) + 1) := by
  unfold bpiPot
  have h2 : maxPay (uniformBPI E W) W i ≤ 1 / ((sat E W i : ℚ) + 1) := by
    refine (Finset.fold_max_le _).2 ⟨by positivity, fun c _ => ?_⟩
    simp only [uniformBPI]; split_ifs <;> first | exact le_rfl | positivity
  exact max_eq_left h2

/-- Lemma 3: the uniform payment system supports `W` and minimizes every BPI deviating potential
`d_i` and every BPI deviation power `δ_c` simultaneously. -/
theorem lemma3 :
    Supports E (uniformBPI E W) W ∧
      ∀ P, Supports E P W →
        (∀ i, bpiPot (uniformBPI E W) W i ≤ bpiPot P W i) ∧
        ∀ c, bpiPower E (uniformBPI E W) W c ≤ bpiPower E P W c := by
  have key : ∀ P, Supports E P W → ∀ i, bpiPot (uniformBPI E W) W i ≤ bpiPot P W i := by
    intro P hP i
    rw [uniformBPI_bpiPot, bpiPot_eq E W P i]
    have := devPot_ge E W hP (Nat.lt_succ_self (sat E W i))
    push_cast at this; exact this
  refine ⟨uniformBPI_supports E W, fun P hP => ⟨key P hP, fun c => ?_⟩⟩
  exact Finset.sum_le_sum (fun i _ => key P hP i)

/-- Lemma 4: Definitions 5 and 6 (BPI) are equivalent. -/
theorem lemma4 : BPIPay E W ↔ BPI E W := by
  constructor
  · rintro ⟨P, hP, hpow⟩ c hc
    refine lt_of_le_of_lt ?_ (hpow c hc)
    have := (lemma3 E W).2 P hP |>.2 c
    unfold bpiPower at this ⊢
    simp only [uniformBPI_bpiPot] at this
    exact this
  · intro h
    refine ⟨uniformBPI E W, uniformBPI_supports E W, fun c hc => ?_⟩
    unfold bpiPower
    simp only [uniformBPI_bpiPot]
    exact h c hc

end uniform

/-- Proposition 4: in the party-approval setting, where every committee member has a clone
outside the committee approved by exactly the same voters, EJR+ and FJR+ coincide. -/
theorem prop4 (E : Election V C) (W : Finset C)
    (hclone : ∀ c ∈ W, ∃ c' ∉ W, ∀ i, c' ∈ E.approves i ↔ c ∈ E.approves i) :
    EJRPlus E W ↔ FJRPlus E W := by
  constructor
  · intro h ℓ hℓ hk
    have hℓ' : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
    refine ⟨uniformLevel E W ℓ, uniformLevel_supports E W hℓ, fun c hcW => ?_, fun c hc => ?_⟩
    · obtain ⟨c', hc', hiff⟩ := hclone c hcW
      have hlt := ejr_card_lt E W h hℓ hk hc'
      have e : approversIn E (levelSet E W ℓ) c' = approversIn E (levelSet E W ℓ) c := by
        ext i; simp only [approversIn, Finset.mem_filter, hiff]
      rw [e] at hlt
      calc ∑ i ∈ approversIn E Finset.univ c, (uniformLevel E W ℓ).pay i c
          = ∑ i ∈ approversIn E (levelSet E W ℓ) c, (1 : ℚ) / ℓ := by
            rw [← Finset.sum_filter_add_sum_filter_not (approversIn E Finset.univ c)
              (fun i => sat E W i < ℓ)]
            have e1 : (approversIn E Finset.univ c).filter (fun i => sat E W i < ℓ) =
                approversIn E (levelSet E W ℓ) c := by
              ext i; simp [approversIn, levelSet, and_comm]
            rw [e1, Finset.sum_eq_zero (s := (approversIn E Finset.univ c).filter _)
              (fun i hi => by
                simp only [Finset.mem_filter] at hi
                simp [uniformLevel, hi.2]), add_zero]
            refine Finset.sum_congr rfl (fun i hi => ?_)
            simp only [approversIn, levelSet, Finset.mem_filter, Finset.mem_univ,
              true_and] at hi
            simp [uniformLevel, hi.1, hi.2, hcW]
        _ = ((approversIn E (levelSet E W ℓ) c).card : ℚ) / ℓ := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ quota E := by rw [div_le_iff₀ hℓ']; linarith
    · rw [uniformLevel_devPower, div_lt_iff₀ hℓ', mul_comm]
      exact ejr_card_lt E W h hℓ hk hc
  · intro h
    refine (lemma2 E W).2 (fun ℓ hℓ hk => ?_)
    obtain ⟨P, hP, -, hpow⟩ := h ℓ hℓ hk
    exact ⟨P, hP, hpow⟩

section pav

theorem sat_erase_of_mem (E : Election V C) {X : Finset C} {c : C} {i : V} (hcX : c ∈ X)
    (hc : c ∈ E.approves i) : sat E (X.erase c) i + 1 = sat E X i := by
  unfold sat; rw [Finset.inter_erase]
  exact Finset.card_erase_add_one (Finset.mem_inter.2 ⟨hc, hcX⟩)

theorem sat_erase_of_not (E : Election V C) {X : Finset C} {c : C} {i : V}
    (hc : c ∉ E.approves i) : sat E (X.erase c) i = sat E X i := by
  unfold sat; rw [Finset.inter_erase,
    Finset.erase_eq_of_notMem (fun h => hc (Finset.mem_inter.1 h).1)]

/-- Removing a committee member `c` lowers the PAV score by `∑_{i ∈ N_c} 1/s_i`. -/
theorem pav_erase (E : Election V C) {X : Finset C} {c : C} (hcX : c ∈ X) :
    PAV E X - PAV E (X.erase c) =
      ∑ i, if c ∈ E.approves i then 1 / (sat E X i : ℚ) else 0 := by
  unfold PAV; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs with hc
  · rw [← sat_erase_of_mem E hcX hc, harmonic_succ]; push_cast; ring
  · rw [sat_erase_of_not E hc]; ring

/-- Adding a candidate `c ∉ X` raises the PAV score by `∑_{i ∈ N_c} 1/(s_i + 1)`. -/
theorem pav_insert (E : Election V C) {X : Finset C} {c : C} (hc : c ∉ X) :
    PAV E (insert c X) - PAV E X =
      ∑ i ∈ approversIn E Finset.univ c, (1 : ℚ) / (sat E X i + 1) := by
  have h := pav_erase E (Finset.mem_insert_self c X)
  rw [Finset.erase_insert hc] at h
  rw [h, approversIn, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs with hci
  · have := sat_erase_of_mem E (Finset.mem_insert_self c X) hci
    rw [Finset.erase_insert hc] at this
    rw [← this]; push_cast; ring
  · rfl

/-- The total marginal loss `∑_{c ∈ X} (PAV(X) - PAV(X \ {c}))` is at most `n`. -/
theorem sum_delta_le (E : Election V C) (X : Finset C) :
    ∑ c ∈ X, (PAV E X - PAV E (X.erase c)) ≤ Fintype.card V := by
  rw [Finset.sum_congr rfl (fun c hc => pav_erase E hc), Finset.sum_comm]
  have : ∀ i : V, ∑ c ∈ X, (if c ∈ E.approves i then 1 / (sat E X i : ℚ) else 0) ≤ 1 := by
    intro i
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, Finset.inter_comm]
    change (sat E X i : ℚ) * (1 / sat E X i) ≤ 1
    by_cases h0 : (sat E X i : ℚ) = 0
    · rw [h0]; norm_num
    · rw [mul_one_div_cancel h0]
  calc ∑ i, ∑ c ∈ X, (if c ∈ E.approves i then 1 / (sat E X i : ℚ) else 0)
      ≤ ∑ _i : V, (1 : ℚ) := Finset.sum_le_sum (fun i _ => this i)
    _ = Fintype.card V := by simp

/-- Proposition 2: for `|W| = k ≥ 1` and `c⁺ ∉ W` with `q = PAV(W ∪ {c⁺}) - PAV(W)`, some
`c⁻ ∈ W` gives `PAV(W ∪ {c⁺} \ {c⁻}) ≥ PAV(W) + ((k+1)q - n)/k`. -/
theorem prop2 (E : Election V C) {W : Finset C} {cp : C} (hk : 1 ≤ E.k) (hW : W.card = E.k)
    (hcp : cp ∉ W) :
    ∃ cm ∈ W, PAV E W + (((E.k : ℚ) + 1) * (PAV E (insert cp W) - PAV E W) - Fintype.card V) / E.k
      ≤ PAV E ((insert cp W).erase cm) := by
  have hk' : (0 : ℚ) < E.k := by exact_mod_cast hk
  have hsum := sum_delta_le E (insert cp W)
  rw [Finset.sum_insert hcp, Finset.erase_insert hcp] at hsum
  have hWne : W.Nonempty := Finset.card_pos.1 (by omega)
  set q := PAV E (insert cp W) - PAV E W with hq
  obtain ⟨cm, hcm, hle⟩ := Finset.exists_le_of_sum_le hWne
    (f := fun c => PAV E (insert cp W) - PAV E ((insert cp W).erase c))
    (g := fun _ => ((Fintype.card V : ℚ) - q) / E.k) (by
      rw [Finset.sum_const, nsmul_eq_mul, hW, mul_div_cancel₀ _ hk'.ne']
      linarith)
  refine ⟨cm, hcm, ?_⟩
  have e : (((E.k : ℚ) + 1) * q - Fintype.card V) / E.k = q - ((Fintype.card V : ℚ) - q) / E.k := by
    field_simp; ring
  rw [e]; linarith

/-- Proposition 2, second part: if `c⁺` witnesses a BPI violation, the swap gains at least
`n/k²`. -/
theorem prop2_bpi_arch (E : Election V C) {W : Finset C} {cp : C} (hk : 1 ≤ E.k) (hW : W.card = E.k)
    (hcp : cp ∉ W)
    (hviol : quota E ≤ ∑ i ∈ approversIn E Finset.univ cp, (1 : ℚ) / (sat E W i + 1)) :
    ∃ cm ∈ W, PAV E W + (Fintype.card V : ℚ) / (E.k : ℚ) ^ 2 ≤ PAV E ((insert cp W).erase cm) := by
  have hk' : (0 : ℚ) < E.k := by exact_mod_cast hk
  obtain ⟨cm, hcm, h⟩ := prop2 E hk hW hcp
  refine ⟨cm, hcm, le_trans ?_ h⟩
  rw [← pav_insert E hcp] at hviol
  set q := PAV E (insert cp W) - PAV E W
  have hQ : (Fintype.card V : ℚ) = quota E * E.k := by unfold quota; field_simp
  have h1 : quota E ≤ ((E.k : ℚ) + 1) * q - Fintype.card V := by
    rw [hQ]; nlinarith
  have h2 : (Fintype.card V : ℚ) / (E.k : ℚ) ^ 2 = quota E / E.k := by
    unfold quota; field_simp
  rw [h2]
  have := div_le_div_of_nonneg_right h1 hk'.le
  linarith

/-- A committee of size `k ≥ 1` with maximum PAV score among all size-`k` committees satisfies BPI
(Section 2.3.1). -/
theorem pav_bpi [Nonempty V] (E : Election V C) {W : Finset C} (hk : 1 ≤ E.k)
    (hW : W.card = E.k) (hopt : ∀ W' : Finset C, W'.card = E.k → PAV E W' ≤ PAV E W) :
    BPI E W := by
  intro c hc
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨cm, hcm, h⟩ := prop2_bpi_arch E hk hW hc hcon
  have hcard : ((insert c W).erase cm).card = E.k := by
    rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hcm), Finset.card_insert_of_notMem hc,
      hW, Nat.add_sub_cancel]
  have := hopt _ hcard
  have hk' : (0 : ℚ) < E.k := by exact_mod_cast hk
  have hn : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have : (0 : ℚ) < (Fintype.card V : ℚ) / (E.k : ℚ) ^ 2 := by positivity
  linarith

end pav

/-- BPI gives a 2-approximation of Core (Section 2.2): for every nonempty `S` and every `T` with
`|S| ≥ |T| · n/k`, some voter `i ∈ S` has `|A_i ∩ T| ≤ 2 |A_i ∩ W|`. -/
theorem bpi_two_approx_core (E : Election V C) {W : Finset C} (h : BPI E W) {S : Finset V}
    {T : Finset C} (hS : S.Nonempty) (hsize : (T.card : ℚ) * quota E ≤ S.card) :
    ∃ i ∈ S, (E.approves i ∩ T).card ≤ 2 * sat E W i := by
  by_contra hcon
  push Not at hcon
  have hdev : IsCoreDeviating E W S (T \ W) := by
    refine ⟨hS, le_trans ?_ hsize, fun i hi => ?_⟩
    · have : ((T \ W).card : ℚ) ≤ T.card := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      exact mul_le_mul_of_nonneg_right this (quota_nonneg E)
    · have h1 := hcon i hi
      have h2 : (E.approves i ∩ T).card ≤ (E.approves i ∩ (T \ W)).card + (E.approves i ∩ W).card := by
        refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
        intro c hc
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hc ⊢
        tauto
      unfold sat at h1
      omega
  obtain ⟨c, hcT, hc⟩ := lemma7 E hdev
  have hcW : c ∉ W := (Finset.mem_sdiff.1 hcT).2
  have hsub : approversIn E S c ⊆ approversIn E Finset.univ c := fun i hi => by
    simp only [approversIn, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun i => (1 : ℚ) / (sat E W i + 1)) (fun i _ _ => by positivity)
  have := h c hcW
  linarith

/-- Section 2.2: under BPI there is no core-deviating group `(S, T)` with `T ∩ W = ∅`. -/
theorem bpi_no_outside_deviation (E : Election V C) {W : Finset C} (h : BPI E W) {S : Finset V}
    {T : Finset C} (hTW : Disjoint T W) : ¬ IsCoreDeviating E W S T := by
  intro hdev
  obtain ⟨c, hcT, hc⟩ := lemma7 E hdev
  have hcW : c ∉ W := Finset.disjoint_left.1 hTW hcT
  have hsub : approversIn E S c ⊆ approversIn E Finset.univ c := fun i hi => by
    simp only [approversIn, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun i => (1 : ℚ) / (sat E W i + 1)) (fun i _ _ => by positivity)
  have := h c hcW
  linarith

/-- Example 1: `N = {1,2}`, `C = {a,b,c,d,e}` (as `Fin 5`), `k = 3`, `A₁ = {a,b}`, `A₂ = {a,c}`;
the committee `W = {a,d,e}` satisfies BPI but not Core. -/
theorem example1 :
    BPI (⟨![{0, 1}, {0, 2}], 3⟩ : Election (Fin 2) (Fin 5)) {0, 3, 4} ∧
      ¬ Core (⟨![{0, 1}, {0, 2}], 3⟩ : Election (Fin 2) (Fin 5)) {0, 3, 4} := by
  refine ⟨?_, ?_⟩
  · intro c hc
    have e1 : ({0, 1} ∩ {0, 3, 4} : Finset (Fin 5)).card = 1 := by decide
    have e2 : ({0, 2} ∩ {0, 3, 4} : Finset (Fin 5)).card = 1 := by decide
    fin_cases c <;> simp_all [approversIn, sat, quota, Finset.sum_filter, Fin.sum_univ_two] <;>
      norm_num
  · intro h
    refine h Finset.univ {0, 1, 2} ⟨Finset.univ_nonempty, ?_, ?_⟩
    · simp [quota]; norm_num
    · decide

end Casey2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Casey2026 in
theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) {W : Finset C} {cp : C} (hk : 1 ≤ E.k)
    (hW : W.card = E.k) (hcp : cp ∉ W)
    (hviol : quota E ≤ ∑ i ∈ approversIn E Finset.univ cp, (1 : ℚ) / (sat E W i + 1)) :
    ∃ cm ∈ W, PAV E W + (Fintype.card V : ℚ) / (E.k : ℚ) ^ 2 ≤ PAV E ((insert cp W).erase cm) := by
  apply Casey2026.prop2_bpi_arch <;> assumption
