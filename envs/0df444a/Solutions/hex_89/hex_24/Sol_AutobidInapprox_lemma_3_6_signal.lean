-- Prove2me | solution 1 for AutobidInapprox.lemma_3_6_signal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:00:06.059504+00:00
-- url     : https://prove2.me/submissions/c885571f-cc87-437c-83fd-0b8028adc0d2

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace AutobidInapprox.Instance
variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

theorem lib_highestOther_nonneg (m : N → ℝ) (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)

theorem lib_bid_le_highestOther (m : N → ℝ) {i i' : N} (h : i' ≠ i) (j : S) :
    I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

theorem lib_highestOther_le (m : N → ℝ) (i : N) (j : S) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) : I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem lib_highestOther_eq (m : N → ℝ) (i i' : N) (h : i' ≠ i) (j : S)
    (hc : 0 ≤ I.bid m i' j) (hle : ∀ i'', i'' ≠ i → I.bid m i'' j ≤ I.bid m i' j) :
    I.highestOther m i j = I.bid m i' j :=
  le_antisymm (I.lib_highestOther_le m i j hc hle) (I.lib_bid_le_highestOther m h j)

theorem lib_price_ge_highestOther (m : N → ℝ) (i : N) (j : S) :
    I.highestOther m i j ≤ I.price m i j := le_max_right _ _

theorem lib_price_ge_reserve (m : N → ℝ) (i : N) (j : S) :
    I.effReserve i j ≤ I.price m i j := le_max_left _ _

theorem lib_price_eq_of_zero (m : N → ℝ) (i : N) (j : S) (h : I.effReserve i j = 0) :
    I.price m i j = I.highestOther m i j := by
  unfold price; rw [h]; exact max_eq_right (I.lib_highestOther_nonneg m i j)

section eq
variable {I} {m : N → ℝ} {x : N → S → ℝ}

theorem lib_m_ge (h : I.IsEquilibrium m x) (i : N) : 1 ≤ m i := (h.1 i).1
theorem lib_m_le (h : I.IsEquilibrium m x) (i : N) : m i ≤ I.M := (h.1 i).2
theorem lib_x_nonneg (h : I.IsEquilibrium m x) (i : N) (j : S) : 0 ≤ x i j := (h.2.1 i j).1
theorem lib_x_le_one (h : I.IsEquilibrium m x) (i : N) (j : S) : x i j ≤ 1 := (h.2.1 i j).2
theorem lib_top_of_pos (h : I.IsEquilibrium m x) {i : N} {j : S} (hx : 0 < x i j) :
    I.IsTopBid m i j := (h.2.2.1 i j hx).1
theorem lib_res_of_pos (h : I.IsEquilibrium m x) {i : N} {j : S} (hx : 0 < x i j) :
    I.effReserve i j ≤ I.bid m i j := (h.2.2.1 i j hx).2
theorem lib_x_zero_of_lt (h : I.IsEquilibrium m x) {i i' : N} {j : S}
    (hlt : I.bid m i j < I.bid m i' j) : x i j = 0 := by
  rcases (lib_x_nonneg h i j).lt_or_eq with hx | hx
  · exact absurd ((lib_top_of_pos h hx) i') (not_le.2 hlt)
  · exact hx.symm
theorem lib_sum_le (h : I.IsEquilibrium m x) (j : S) : ∑ i, x i j ≤ 1 := (h.2.2.2.1 j).1
theorem lib_ros (h : I.IsEquilibrium m x) (i : N) :
    ∑ j, x i j * I.price m i j ≤ ∑ j, x i j * I.val i j := h.2.2.2.2.1 i
theorem lib_pacing (h : I.IsEquilibrium m x) (i : N) (hi : m i ≠ I.M) :
    ∑ j, x i j * I.val i j = ∑ j, x i j * I.price m i j := h.2.2.2.2.2 i hi

/-- Some autobidder has a highest bid on every item (when there is an autobidder). -/
theorem lib_exists_top [Nonempty N] (m : N → ℝ) (j : S) : ∃ i, I.IsTopBid m i j := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m i j) Finset.univ_nonempty
  exact ⟨i, fun i' => hi i' (Finset.mem_univ _)⟩

/-- An item whose top bidders face no reserve price is fully allocated. -/
theorem lib_sum_eq_one (h : I.IsEquilibrium m x) (j : S) (i : N) (hi : I.IsTopBid m i j)
    (hr : I.effReserve i j = 0) : ∑ i, x i j = 1 := by
  rcases (lib_sum_le h j).lt_or_eq with hlt | heq
  · have := ((h.2.2.2.1 j).2 hlt i hi).1; rw [hr] at this; exact absurd this (lt_irrefl 0)
  · exact heq
/-- An item whose top bidder bids strictly above its reserve is fully allocated. -/
theorem lib_sum_eq_one' (h : I.IsEquilibrium m x) (j : S) (i : N) (hi : I.IsTopBid m i j)
    (hr : I.effReserve i j < I.bid m i j) : ∑ i, x i j = 1 := by
  rcases (lib_sum_le h j).lt_or_eq with hlt | heq
  · have := ((h.2.2.2.1 j).2 hlt i hi).2; linarith
  · exact heq
end eq

end AutobidInapprox.Instance

open AutobidInapprox AutobidInapprox.Instance in
theorem solution {L : Type} [Fintype L] (η M K γ : ℝ) (hη : 0 < η) (hM : 1 ≤ M)
    (hK : 0 < K) (hγ0 : 0 ≤ γ) (sig : L → Option L → ℝ) :
    let I : Instance L (Option L) := { labelGadget L η M K with signal := sig }
    I.GammaSignals γ → (∀ σ, sig σ (some σ) < η * M) →
    (∀ σ : L, ∃ x : L → Option L → ℝ, I.IsEquilibrium (fun σ' => if σ' = σ then M else 1) x) ∧
    ∀ (m : L → ℝ) (x : L → Option L → ℝ), I.IsEquilibrium m x →
      (∀ σ, m σ ≤ (M * Fintype.card L + K) / (Fintype.card L + K)) ∨
      (∃ σ, m σ = M ∧ ∀ σ', σ' ≠ σ → m σ' ≤ 1 + (M + Fintype.card L) / K) := by
  intro I hsig hstrict
  have hb : ∀ (m : L → ℝ) σ j, I.bid m σ j = m σ * I.val σ j := fun _ _ _ => rfl
  have hvs : ∀ σ σ', I.val σ (some σ') = η * (if σ = σ' then M else 1) := fun _ _ => rfl
  have hvn : ∀ σ, I.val σ none = η * K := fun _ => rfl
  have hsig_nonneg : ∀ σ j, 0 ≤ sig σ j := by
    intro σ j
    have h1 := (hsig σ j).1
    have hv0 : 0 ≤ I.val σ j := by
      cases j with
      | none => rw [hvn]; positivity
      | some σ' => rw [hvs]; split_ifs <;> nlinarith
    exact le_trans (mul_nonneg hγ0 hv0) h1
  have hsig_le : ∀ σ j, sig σ j ≤ I.val σ j := fun σ j => (hsig σ j).2
  have hres : ∀ σ j, I.effReserve σ j = sig σ j := by
    intro σ j
    show max 0 (sig σ j) = sig σ j
    exact max_eq_right (hsig_nonneg σ j)
  have hpr : ∀ (m : L → ℝ) σ j, I.price m σ j = max (sig σ j) (I.highestOther m σ j) := by
    intro m σ j; unfold Instance.price; rw [hres]
  have hIM : I.M = M := rfl
  have hsn : ∀ σ, sig σ none ≤ η * K := fun σ => by have := hsig_le σ none; rwa [hvn] at this
  have hso : ∀ σ, sig σ (some σ) ≤ η * M := fun σ => (hstrict σ).le
  constructor
  · -- existence
    intro σ
    set m : L → ℝ := fun σ' => if σ' = σ then M else 1 with hm
    set X : L → Option L → ℝ := fun σ' j => j.elim (if σ' = σ then 1 else 0)
      (fun σ'' => if σ' = σ'' then 1 else 0) with hX
    refine ⟨X, ?_⟩
    have hXn : ∀ σ', X σ' none = if σ' = σ then 1 else 0 := fun _ => rfl
    have hXs : ∀ σ' σ'', X σ' (some σ'') = if σ' = σ'' then 1 else 0 := fun _ _ => rfl
    have hxsum : ∀ σ' (g : Option L → ℝ), ∑ j, X σ' j * g j =
        (if σ' = σ then g none else 0) + g (some σ') := by
      intro σ' g; rw [Fintype.sum_option, hXn]
      simp only [hXs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hmge : ∀ σ', 1 ≤ m σ' := by intro σ'; simp only [hm]; split_ifs <;> linarith
    have hmle : ∀ σ', m σ' ≤ M := by intro σ'; simp only [hm]; split_ifs <;> linarith
    have hmσ : m σ = M := by simp [hm]
    have hmo : ∀ σ', σ' ≠ σ → m σ' = 1 := by intro σ' h; simp [hm, h]
    have hval_nonneg : ∀ σ' j, 0 ≤ I.val σ' j := by
      intro σ' j
      cases j with
      | none => rw [hvn]; positivity
      | some σ'' => rw [hvs]; split_ifs <;> nlinarith
    have hbid_nonneg : ∀ σ' j, 0 ≤ I.bid m σ' j := by
      intro σ' j; rw [hb]; exact mul_nonneg (by linarith [hmge σ']) (hval_nonneg σ' j)
    have hres_le : ∀ σ' j, I.effReserve σ' j ≤ I.bid m σ' j := by
      intro σ' j; rw [hres, hb]
      exact (hsig_le σ' j).trans (le_mul_of_one_le_left (hval_nonneg σ' j) (hmge σ'))
    -- prices of the intended allocation
    have hp_other : ∀ σ', σ' ≠ σ → I.price m σ' (some σ') = η * M := by
      intro σ' hne; rw [hpr]
      have hbs : I.bid m σ (some σ') = η * M := by
        rw [hb, hvs, hmσ, if_neg (Ne.symm hne)]; ring
      have hho : I.highestOther m σ' (some σ') = η * M := by
        rw [← hbs]
        apply I.lib_highestOther_eq m σ' σ (Ne.symm hne) _ (hbid_nonneg _ _)
        intro i'' hi''
        rw [hbs, hb, hvs, if_neg hi'']
        by_cases h1 : i'' = σ
        · rw [h1, hmσ]; linarith
        · rw [hmo i'' h1]; nlinarith
      rw [hho]; exact max_eq_right (hso σ')
    have hp_own : I.price m σ (some σ) ≤ η * M := by
      rw [hpr]; refine max_le (hso σ) ?_
      apply I.lib_highestOther_le m σ _ (by nlinarith)
      intro i'' hi''; rw [hb, hvs, hmo i'' hi'', if_neg hi'']; nlinarith
    have hp_none : I.price m σ none ≤ η * K := by
      rw [hpr]; refine max_le (hsn σ) ?_
      apply I.lib_highestOther_le m σ _ (by positivity)
      intro i'' hi''; rw [hb, hvn, hmo i'' hi'']; linarith
    refine ⟨fun σ' => ⟨hmge σ', hmle σ'⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro σ' j; cases j with
      | none => rw [hXn]; split_ifs <;> norm_num
      | some σ'' => rw [hXs]; split_ifs <;> norm_num
    · intro σ' j hx
      refine ⟨?_, hres_le σ' j⟩
      intro i''
      cases j with
      | none =>
        rw [hXn] at hx; split_ifs at hx with h
        · rw [hb, hb, hvn, hvn, h, hmσ]
          exact mul_le_mul_of_nonneg_right (hmle i'') (by positivity)
        · norm_num at hx
      | some σ'' =>
        rw [hXs] at hx; split_ifs at hx with h
        · rw [← h, hb, hb, hvs, hvs, if_pos rfl]
          by_cases h2 : i'' = σ'
          · rw [h2]; simp
          · rw [if_neg h2]
            have hMM : 1 ≤ M * M := by nlinarith
            by_cases h3 : σ' = σ
            · rw [h3, hmσ, hmo i'' (h3 ▸ h2)]; nlinarith [mul_le_mul_of_nonneg_left hMM hη.le]
            · rw [hmo σ' h3]
              by_cases h4 : i'' = σ
              · rw [h4, hmσ]; linarith
              · rw [hmo i'' h4]; nlinarith
        · norm_num at hx
    · intro j
      have hs : ∑ i, X i j = 1 := by
        cases j with
        | none => simp only [hXn, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        | some σ'' => simp only [hXs, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      refine ⟨hs.le, fun h => absurd h (by rw [hs]; exact lt_irrefl 1)⟩
    · intro σ'
      rw [hxsum, hxsum]
      by_cases h : σ' = σ
      · rw [if_pos h, if_pos h, h, hvn, hvs, if_pos rfl]
        linarith [hp_own, hp_none]
      · rw [if_neg h, if_neg h, hp_other σ' h, hvs, if_pos rfl]
    · intro σ' hne
      have h : σ' ≠ σ := by intro h; apply hne; rw [h, hmσ, hIM]
      rw [hxsum, hxsum, if_neg h, if_neg h, hp_other σ' h, hvs, if_pos rfl]
  · -- every equilibrium
    intro m x heq
    have hmge := lib_m_ge heq
    have hmle := lib_m_le heq
    have hxn := lib_x_nonneg heq
    have hprice_ge : ∀ σ j, I.highestOther m σ j ≤ I.price m σ j := fun σ j =>
      I.lib_price_ge_highestOther m σ j
    by_cases hM1 : M = 1
    · left; intro σ
      have : m σ = 1 := le_antisymm (by rw [← hM1]; exact hmle σ) (hmge σ)
      rw [this, hM1, one_mul, div_self (ne_of_gt (by positivity))]
    by_cases hall : ∀ σ, m σ < M
    · left
      -- every bidder wins its own item entirely
      have hown : ∀ σ, x σ (some σ) = 1 ∧ ∀ σ', σ' ≠ σ → x σ' (some σ) = 0 := by
        intro σ
        have hlt : ∀ σ', σ' ≠ σ → I.bid m σ' (some σ) < I.bid m σ (some σ) := by
          intro σ' hne; rw [hb, hb, hvs, hvs, if_neg hne, if_pos rfl]
          have a : m σ' * η < M * η := mul_lt_mul_of_pos_right (hall σ') hη
          have b := mul_le_mul_of_nonneg_right (hmge σ) (by positivity : 0 ≤ η * M)
          linarith
        have h0 : ∀ σ', σ' ≠ σ → x σ' (some σ) = 0 := fun σ' hne => lib_x_zero_of_lt heq (hlt σ' hne)
        have htop : I.IsTopBid m σ (some σ) := by
          intro σ'; by_cases h : σ' = σ
          · rw [h]
          · exact (hlt σ' h).le
        have hrb : I.effReserve σ (some σ) < I.bid m σ (some σ) := by
          rw [hres, hb, hvs, if_pos rfl]
          have := mul_le_mul_of_nonneg_right (hmge σ) (by positivity : 0 ≤ η * M)
          linarith [hstrict σ]
        have hs := lib_sum_eq_one' heq (some σ) σ htop hrb
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ), Finset.sum_eq_zero] at hs
        · exact ⟨by linarith, h0⟩
        · intro σ' hσ'; exact h0 σ' (Finset.ne_of_mem_erase hσ')
      rcases isEmpty_or_nonempty L with hemp | hne
      · intro σ; exact (hemp.false σ).elim
      obtain ⟨σmax, -, hσmax⟩ := Finset.exists_max_image Finset.univ m Finset.univ_nonempty
      set μ := m σmax
      -- payments: pacing equation for each bidder
      have hpac : ∀ σ, I.val σ (some σ) + x σ none * I.val σ none =
          I.price m σ (some σ) + x σ none * I.price m σ none := by
        intro σ
        have h := lib_pacing heq σ (by rw [hIM]; exact (hall σ).ne)
        rw [Fintype.sum_option, Fintype.sum_option,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ σ),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ σ)] at h
        rw [Finset.sum_eq_zero, Finset.sum_eq_zero] at h
        · rw [(hown σ).1] at h; linarith
        all_goals intro σ' hσ'; rw [((hown σ').2 σ (Ne.symm (Finset.ne_of_mem_erase hσ')))]; ring
      -- the own item always costs strictly less than its value
      have hpown_lt : ∀ σ, I.price m σ (some σ) < η * M := by
        intro σ; rw [hpr]; refine max_lt (hstrict σ) ?_
        have hle : I.highestOther m σ (some σ) ≤ η * μ := by
          apply I.lib_highestOther_le m σ _ (mul_nonneg hη.le (by linarith [hmge σmax]))
          intro σ' hσ'; rw [hb, hvs, if_neg hσ', mul_one, mul_comm]
          exact mul_le_mul_of_nonneg_left (hσmax σ' (Finset.mem_univ _)) hη.le
        have := mul_lt_mul_of_pos_left (hall σmax) hη
        linarith
      -- all multipliers are equal to μ
      have hall_eq : ∀ σ, m σ = μ := by
        intro σ
        by_contra hneq
        have hlt : m σ < μ := lt_of_le_of_ne (hσmax σ (Finset.mem_univ _)) hneq
        have hxn0 : x σ none = 0 := lib_x_zero_of_lt heq (i' := σmax) (by
          rw [hb, hb, hvn, hvn]; exact mul_lt_mul_of_pos_right hlt (by positivity))
        have h := hpac σ
        rw [hxn0, hvs, if_pos rfl] at h; simp only [zero_mul, add_zero] at h
        have := hpown_lt σ
        linarith
      by_cases hcard : Fintype.card L = 1
      · -- a single bidder pays only its signals
        exfalso
        have h := hpac σmax
        have hsub : ∀ σ, σ = σmax := by
          intro σ; exact Fintype.card_le_one_iff.1 hcard.le σ σmax
        have hho0 : ∀ j, I.highestOther m σmax j = 0 := by
          intro j; apply le_antisymm _ (I.lib_highestOther_nonneg _ _ _)
          apply I.lib_highestOther_le m σmax j le_rfl
          intro σ' hσ'; exact absurd (hsub σ') hσ'
        have hp0 : ∀ j, I.price m σmax j = sig σmax j := by
          intro j; rw [hpr, hho0]; exact max_eq_left (hsig_nonneg _ _)
        rw [hp0, hp0, hvs, hvn, if_pos rfl] at h
        have h1 := hstrict σmax
        have h2 := mul_le_mul_of_nonneg_left (hsn σmax) (hxn σmax none)
        linarith
      · have h2 : 2 ≤ Fintype.card L := by
          have : 0 < Fintype.card L := Fintype.card_pos
          omega
        have hother : ∀ σ : L, ∃ σ' : L, σ' ≠ σ := by
          intro σ
          by_contra hcon; push Not at hcon
          have : Fintype.card L ≤ 1 := Fintype.card_le_one_iff.2 (fun a b => (hcon a).trans (hcon b).symm)
          omega
        have hμ1 : 1 ≤ μ := hmge σmax
        have hpown : ∀ σ, η * μ ≤ I.price m σ (some σ) := by
          intro σ; obtain ⟨σ', hσ'⟩ := hother σ
          refine le_trans ?_ (hprice_ge σ (some σ))
          have := I.lib_bid_le_highestOther m hσ' (some σ)
          rw [hb, hvs, if_neg hσ', hall_eq σ'] at this; linarith
        have hpnone : ∀ σ, I.price m σ none = η * K * μ := by
          intro σ; obtain ⟨σ', hσ'⟩ := hother σ
          have hho : I.highestOther m σ none = η * K * μ := by
            rw [I.lib_highestOther_eq m σ σ' hσ' _ (by rw [hb, hvn]; exact mul_nonneg (by linarith [hmge σ']) (by positivity))]
            · rw [hb, hvn, hall_eq σ']; ring
            · intro i'' hi''; rw [hb, hb, hvn, hvn, hall_eq, hall_eq]
          rw [hpr, hho]
          refine max_eq_right ?_
          have : η * K ≤ η * K * μ := le_mul_of_one_le_right (by positivity) hμ1
          linarith [hsn σ]
        -- sum of the pacing equations
        have htot : ∑ σ, (I.val σ (some σ) + x σ none * I.val σ none) =
            ∑ σ, (I.price m σ (some σ) + x σ none * I.price m σ none) :=
          Finset.sum_congr rfl (fun σ _ => hpac σ)
        have hge : ∑ σ, (η * μ + x σ none * (η * K * μ)) ≤
            ∑ σ, (I.price m σ (some σ) + x σ none * I.price m σ none) := by
          apply Finset.sum_le_sum; intro σ _; rw [hpnone]; linarith [hpown σ]
        rw [← htot] at hge
        simp only [hvs, hvn, if_true, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul] at hge
        set s := ∑ σ, x σ none with hsdef
        have hs0 : 0 ≤ s := Finset.sum_nonneg fun σ _ => hxn σ none
        have hs1 : s ≤ 1 := lib_sum_le heq none
        have hLpos : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
        have hgoal : μ ≤ (M * Fintype.card L + K) / (Fintype.card L + K) := by
          rw [le_div_iff₀ (by positivity)]
          rcases hs1.lt_or_eq with hslt | hseq
          · -- the item `none` is not fully sold: its top bidders bid at most their reserve
            obtain ⟨i, hi⟩ := I.lib_exists_top m none
            have hunsold := ((heq.2.2.2.1 none).2 hslt i hi).2
            rw [hres, hb, hvn, hall_eq i] at hunsold
            have hsn' := hsn i
            have hμ' : μ ≤ 1 := by
              have : μ * (η * K) ≤ 1 * (η * K) := by linarith
              exact le_of_mul_le_mul_right this (by positivity)
            have hμeq : μ = 1 := le_antisymm hμ' hμ1
            rw [hμeq]; nlinarith
          · rw [hseq] at hge
            have : η * (μ * (Fintype.card L + K)) ≤ η * (M * Fintype.card L + K) := by nlinarith
            exact le_of_mul_le_mul_left this hη
        intro σ; rw [hall_eq σ]; exact hgoal
    · right
      push Not at hall
      obtain ⟨σ0, hσ0⟩ := hall
      have hm0 : m σ0 = M := le_antisymm (hmle σ0) hσ0
      haveI : Nonempty L := ⟨σ0⟩
      have hM1' : 1 < M := lt_of_le_of_ne hM (Ne.symm hM1)
      -- a winner of the K item
      have hsumx : ∑ σ, x σ none = 1 := by
        obtain ⟨i, hi⟩ := I.lib_exists_top m none
        apply lib_sum_eq_one' heq none i hi
        have h1 := hi σ0
        rw [hb, hb, hvn, hvn, hm0] at h1
        rw [hres, hb, hvn]
        have : η * K < M * (η * K) := by nlinarith [mul_pos hη hK]
        linarith [hsn i]
      obtain ⟨w, -, hw⟩ : ∃ w ∈ Finset.univ, 0 < x w none := by
        by_contra hcon; push Not at hcon
        have : ∑ σ, x σ none ≤ 0 := Finset.sum_nonpos (fun σ _ => hcon σ (Finset.mem_univ _))
        linarith
      have hwtop := lib_top_of_pos heq hw
      have hwM : m w = M := by
        have h1 := hwtop σ0
        rw [hb, hb, hvn, hvn, hm0] at h1
        exact le_antisymm (hmle w) (le_of_mul_le_mul_right h1 (by positivity))
      -- the RoS constraint of w
      have hros := lib_ros heq w
      rw [Fintype.sum_option, Fintype.sum_option] at hros
      have hvalw : ∑ σ, x w (some σ) * I.val w (some σ) ≤ η * M + η * (Fintype.card L - 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
        have h1 : x w (some w) * I.val w (some w) ≤ η * M := by
          rw [hvs]; simp only [if_true]
          have := mul_le_mul_of_nonneg_right (lib_x_le_one heq w (some w)) (by positivity : 0 ≤ η * M)
          linarith
        have h2 : ∑ σ ∈ Finset.univ.erase w, x w (some σ) * I.val w (some σ) ≤
            ∑ σ ∈ Finset.univ.erase w, η := by
          apply Finset.sum_le_sum; intro σ hσ
          rw [hvs]; simp only [Ne.symm (Finset.ne_of_mem_erase hσ), if_false, mul_one]
          have := lib_x_le_one heq w (some σ); nlinarith
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          nsmul_eq_mul] at h2
        rw [Nat.cast_sub Fintype.card_pos] at h2
        push_cast at h2
        linarith
      have hpay_nonneg : 0 ≤ ∑ σ, x w (some σ) * I.price m w (some σ) :=
        Finset.sum_nonneg (fun σ _ => mul_nonneg (hxn _ _)
          ((I.lib_highestOther_nonneg _ _ _).trans (hprice_ge _ _)))
      -- uniqueness of the winner: x w none = 1
      have hxw1 : x w none = 1 := by
        by_contra hne
        have hlt1 : x w none < 1 := lt_of_le_of_ne (lib_x_le_one heq w none) hne
        obtain ⟨w2, hw2mem, hw2⟩ : ∃ w2 ∈ Finset.univ.erase w, 0 < x w2 none := by
          by_contra hcon; push Not at hcon
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at hsumx
          have : ∑ σ ∈ Finset.univ.erase w, x σ none ≤ 0 := Finset.sum_nonpos hcon
          linarith
        have hw2ne := Finset.ne_of_mem_erase hw2mem
        have hw2M : m w2 = M := by
          have h1 := (lib_top_of_pos heq hw2) σ0
          rw [hb, hb, hvn, hvn, hm0] at h1
          exact le_antisymm (hmle w2) (le_of_mul_le_mul_right h1 (by positivity))
        have hcost : ∀ j, x w j * I.price m w j ≥ x w j * I.val w j := by
          intro j
          apply mul_le_mul_of_nonneg_left _ (hxn w j)
          refine le_trans ?_ (hprice_ge w j)
          cases j with
          | none =>
            rw [hvn]
            have := I.lib_bid_le_highestOther m hw2ne none
            rw [hb, hvn, hw2M] at this
            have : η * K ≤ M * (η * K) := le_mul_of_one_le_left (by positivity) hM
            linarith
          | some σ =>
            rw [hvs]
            by_cases hσ : w = σ
            · subst hσ
              have := I.lib_bid_le_highestOther m hw2ne (some w)
              rw [hb, hvs, hw2M] at this; simp only [hw2ne, if_false] at this; simp; linarith
            · simp only [hσ, if_false, mul_one]
              have := I.lib_bid_le_highestOther m (Ne.symm hσ) (some σ)
              rw [hb, hvs, if_pos rfl] at this
              have h1 := mul_le_mul (hmge σ) (le_mul_of_one_le_right hη.le hM : η ≤ η * M) hη.le
                (by linarith [hmge σ])
              linarith
        have hstrict' : x w none * I.price m w none > x w none * I.val w none := by
          apply mul_lt_mul_of_pos_left _ hw
          refine lt_of_lt_of_le ?_ (hprice_ge w none)
          rw [hvn]
          have := I.lib_bid_le_highestOther m hw2ne none
          rw [hb, hvn, hw2M] at this
          have : η * K < M * (η * K) := by nlinarith [mul_pos hη hK]
          linarith
        have hsum2 : ∑ σ, x w (some σ) * I.val w (some σ) ≤ ∑ σ, x w (some σ) * I.price m w (some σ) :=
          Finset.sum_le_sum (fun σ _ => hcost (some σ))
        linarith
      refine ⟨w, hwM, fun σ' hσ' => ?_⟩
      have hpn : m σ' * (η * K) ≤ I.price m w none := by
        refine le_trans ?_ (hprice_ge w none)
        have := I.lib_bid_le_highestOther m hσ' none; rwa [hb, hvn] at this
      rw [hxw1, hvn] at hros
      have hkey : m σ' * (η * K) ≤ η * M + η * (Fintype.card L - 1) + η * K := by linarith
      have hkey' : m σ' * K ≤ M + (Fintype.card L - 1) + K := by
        have : η * (m σ' * K) ≤ η * (M + (Fintype.card L - 1) + K) := by nlinarith
        exact le_of_mul_le_mul_left this hη
      have hrw : 1 + (M + Fintype.card L) / K = (K + M + Fintype.card L) / K := by
        field_simp; ring
      rw [hrw, le_div_iff₀ hK]; linarith
