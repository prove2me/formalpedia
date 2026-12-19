-- Prove2me | solution 1 for AutobidInapprox.lemma_3_18_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:20:14.574482+00:00
-- url     : https://prove2.me/submissions/d6a7f8aa-eac3-4b85-8cdc-15fb362bb9f0

import Mathlib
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
end eq

end AutobidInapprox.Instance

namespace AutobidInapprox.Instance
variable {N S : Type} [Fintype N] [Fintype S] {I : Instance N S}

theorem lib_price_nonneg (m : N → ℝ) (i : N) (j : S) : 0 ≤ I.price m i j :=
  le_trans (I.lib_highestOther_nonneg m i j) (le_max_right _ _)

/-- A bidder that values an item at `0` pays nothing for it in equilibrium (when its multiplier is
nonnegative). -/
theorem lib_pay_zero_of_val_zero {m : N → ℝ} {x : N → S → ℝ} (heq : I.IsEquilibrium m x)
    {i : N} {j : S} (hv : I.val i j = 0) : x i j * I.price m i j = 0 := by
  rcases (lib_x_nonneg heq i j).lt_or_eq with hx | hx
  · have htop := lib_top_of_pos heq hx
    have hres := lib_res_of_pos heq hx
    have hb0 : I.bid m i j = 0 := by simp [Instance.bid, hv]
    have hp : I.price m i j ≤ 0 := by
      apply max_le (by rw [← hb0]; exact hres)
      apply I.lib_highestOther_le m i j le_rfl
      intro i' _; rw [← hb0]; exact htop i'
    have := lib_price_nonneg (I := I) m i j
    rw [le_antisymm hp this, mul_zero]
  · rw [← hx, zero_mul]

end AutobidInapprox.Instance



open AutobidInapprox AutobidInapprox.Instance in
theorem solution (γ ε : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε : 0 < ε) {N S L : Type}
    [Fintype N] [Fintype S] (I : Instance N S) (hI : I.Valid)
    (hsig : I.GammaSignals γ) (edgeB incB : N) (c : L → N) (edgeItem incItem : S)
    (hG : EdgeGadget I ε edgeB incB c edgeItem incItem)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    (2 * (1 + ε) ≤ I.M → I.signal incB incItem < I.val incB incItem →
      (∃ σ, m (c σ) = I.M) → 1 - 2 * ε ≤ x incB incItem) ∧
    (1 < I.M → I.signal edgeB edgeItem = γ * I.val edgeB edgeItem →
      (∀ σ, m (c σ) ≤ 1 + ε) → 1 - γ ≤ x edgeB incItem) := by
  obtain ⟨hval0, hM1, hres0, hsig0⟩ := hI
  have hMpos : 0 < I.M := by linarith
  have : Nonempty N := ⟨edgeB⟩
  have hEB : edgeB ≠ incB := hG.edge_ne_inc
  have hne := hG.items_ne
  have heffE : ∀ i, I.effReserve i edgeItem = I.signal i edgeItem := fun i => by
    simp only [Instance.effReserve, hG.reserve_edge]; exact max_eq_right (hsig0 i edgeItem)
  have heffI : ∀ i, I.effReserve i incItem = I.signal i incItem := fun i => by
    simp only [Instance.effReserve, hG.reserve_inc]; exact max_eq_right (hsig0 i incItem)
  have hbidB : I.bid m incB incItem = m incB := by simp [Instance.bid, hG.val_inc_inc]
  have hbidEi : I.bid m edgeB incItem = m edgeB * ((1 + ε) / I.M) := by
    simp [Instance.bid, hG.val_edge_inc]
  have hbidEe : I.bid m edgeB edgeItem = m edgeB * (1 + ε) := by
    simp [Instance.bid, hG.val_edge_edge]
  have hmB := lib_m_ge heq incB
  have hmE := lib_m_ge heq edgeB
  have hmEM := lib_m_le heq edgeB
  have hbid_other_inc : ∀ i, i ≠ edgeB → i ≠ incB → I.bid m i incItem = 0 := fun i hiE hiB => by
    simp [Instance.bid, hG.val_other_inc i hiE hiB]
  have hothers_inc : ∀ i, i ≠ edgeB → i ≠ incB → x i incItem = 0 := by
    intro i hiE hiB
    apply lib_x_zero_of_lt heq (i' := incB)
    rw [hbidB, hbid_other_inc i hiE hiB]; linarith
  have hVE : ∑ j, x edgeB j * I.val edgeB j =
      x edgeB edgeItem * (1 + ε) + x edgeB incItem * ((1 + ε) / I.M) := by
    rw [Finset.sum_eq_add edgeItem incItem hne (fun j _ hj => by
      rw [hG.val_edge_rest j hj.1 hj.2, mul_zero]) (by simp) (by simp),
      hG.val_edge_edge, hG.val_edge_inc]
  have hPE : ∑ j, x edgeB j * I.price m edgeB j =
      x edgeB edgeItem * I.price m edgeB edgeItem + x edgeB incItem * I.price m edgeB incItem := by
    rw [Finset.sum_eq_add edgeItem incItem hne (fun j _ hj =>
      lib_pay_zero_of_val_zero heq (hG.val_edge_rest j hj.1 hj.2)) (by simp) (by simp)]
  have hsigEi : I.signal edgeB incItem ≤ (1 + ε) / I.M := by
    have := (hsig edgeB incItem).2; rwa [hG.val_edge_inc] at this
  have hsigBi : I.signal incB incItem ≤ 1 := by
    have := (hsig incB incItem).2; rwa [hG.val_inc_inc] at this
  have hxz0 := lib_x_nonneg heq edgeB incItem
  constructor
  · intro hM2 hsigB ⟨σ, hσ⟩
    have hpe : 1 ≤ I.price m edgeB edgeItem := by
      have := I.lib_bid_le_highestOther m (hG.edge_ne_c σ) edgeItem
      simp only [Instance.bid, hG.val_c_edge, hσ] at this
      rw [mul_one_div_cancel hMpos.ne'] at this
      exact le_trans this (I.lib_price_ge_highestOther m edgeB edgeItem)
    have hpi : 1 ≤ I.price m edgeB incItem := by
      have := I.lib_bid_le_highestOther m (Ne.symm hEB) incItem
      rw [hbidB] at this
      exact le_trans hmB (le_trans this (I.lib_price_ge_highestOther m edgeB incItem))
    have hR := lib_ros heq edgeB
    rw [hVE, hPE] at hR
    have hxe0 := lib_x_nonneg heq edgeB edgeItem
    have hxe1 := lib_x_le_one heq edgeB edgeItem
    have h1 : x edgeB edgeItem + x edgeB incItem ≤
        x edgeB edgeItem * I.price m edgeB edgeItem + x edgeB incItem * I.price m edgeB incItem := by
      nlinarith
    have hq : (1 + ε) / I.M ≤ 1 / 2 := by rw [div_le_iff₀ hMpos]; linarith
    have hz : x edgeB incItem ≤ 2 * ε := by nlinarith
    have hfull : ∑ i, x i incItem = 1 := by
      rcases (lib_sum_le heq incItem).lt_or_eq with hlt | h1
      · exfalso
        have hun := (heq.2.2.2.1 incItem).2 hlt
        obtain ⟨t, ht⟩ := I.lib_exists_top m incItem
        by_cases htB : t = incB
        · subst htB
          have := (hun _ ht).2
          rw [hbidB, heffI] at this
          rw [hG.val_inc_inc] at hsigB
          linarith
        · by_cases htE : t = edgeB
          · subst htE
            have h2 := (hun _ ht).2
            have h3 := ht incB
            rw [hbidB] at h3
            rw [heffI] at h2
            linarith
          · have h3 := ht incB
            rw [hbidB, hbid_other_inc t htE htB] at h3
            linarith
      · exact h1
    rw [Finset.sum_eq_add edgeB incB hEB (fun i _ hi => hothers_inc i hi.1 hi.2) (by simp)
      (by simp)] at hfull
    linarith
  · intro hM1' hsigE hlow
    have hsigE' : I.signal edgeB edgeItem = γ * (1 + ε) := by rw [hsigE, hG.val_edge_edge]
    -- the edge autobidder strictly outbids everybody on the edge item
    have hcbid : ∀ i, i ≠ edgeB → I.bid m i edgeItem ≤ (1 + ε) / I.M := by
      intro i hi
      by_cases hc : ∃ σ, i = c σ
      · obtain ⟨σ, rfl⟩ := hc
        simp only [Instance.bid, hG.val_c_edge]
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (hlow σ) hMpos.le
      · push Not at hc
        simp only [Instance.bid, hG.val_other_edge i hi hc, mul_zero]; positivity
    have hqlt : (1 + ε) / I.M < 1 + ε := by
      rw [div_lt_iff₀ hMpos]; nlinarith
    have hbE1 : 1 + ε ≤ I.bid m edgeB edgeItem := by rw [hbidEe]; nlinarith
    have hxe : x edgeB edgeItem = 1 := by
      have hz : ∀ i, i ≠ edgeB → x i edgeItem = 0 := fun i hi =>
        lib_x_zero_of_lt heq (i' := edgeB) (by linarith [hcbid i hi])
      have htopE : I.IsTopBid m edgeB edgeItem := fun i' => by
        by_cases h : i' = edgeB
        · rw [h]
        · linarith [hcbid i' h]
      have hfull : ∑ i, x i edgeItem = 1 := by
        rcases (lib_sum_le heq edgeItem).lt_or_eq with hlt | h1
        · exfalso
          have := ((heq.2.2.2.1 edgeItem).2 hlt edgeB htopE).2
          rw [heffE, hsigE'] at this
          nlinarith
        · exact h1
      rw [Finset.sum_eq_single edgeB (fun i _ hi => hz i hi) (by simp)] at hfull
      exact hfull
    -- price of the edge item
    have hpe : I.price m edgeB edgeItem ≤ max (γ * (1 + ε)) ((1 + ε) / I.M) := by
      unfold Instance.price
      rw [heffE, hsigE']
      apply max_le_max le_rfl
      exact I.lib_highestOther_le m edgeB edgeItem (by positivity) hcbid
    by_cases hcap : m edgeB = I.M
    · -- the edge autobidder bids 1 + ε on the incumbent item and wins all of it
      have hbE : I.bid m edgeB incItem = 1 + ε := by
        rw [hbidEi, hcap]; field_simp
      have hxB : x incB incItem = 0 := by
        rcases (lib_x_nonneg heq incB incItem).lt_or_eq with hpos | h0
        · exfalso
          have htopB := lib_top_of_pos heq hpos
          have hRB := lib_ros heq incB
          have hVB : ∑ j, x incB j * I.val incB j = x incB incItem := by
            rw [Finset.sum_eq_single incItem (fun j _ hj => by rw [hG.val_inc_rest j hj, mul_zero])
              (by simp), hG.val_inc_inc, mul_one]
          have hPB : x incB incItem * I.price m incB incItem ≤ ∑ j, x incB j * I.price m incB j :=
            Finset.single_le_sum (f := fun j => x incB j * I.price m incB j)
              (fun j _ => mul_nonneg (lib_x_nonneg heq incB j) (lib_price_nonneg m incB j))
              (Finset.mem_univ incItem)
          have hpB : 1 + ε ≤ I.price m incB incItem := by
            rw [← hbE]
            exact le_trans (I.lib_bid_le_highestOther m hEB incItem)
              (I.lib_price_ge_highestOther m incB incItem)
          rw [hVB] at hRB
          nlinarith
        · exact h0.symm
      have hfull : ∑ i, x i incItem = 1 := by
        rcases (lib_sum_le heq incItem).lt_or_eq with hlt | h1
        · exfalso
          have hun := (heq.2.2.2.1 incItem).2 hlt
          obtain ⟨t, ht⟩ := I.lib_exists_top m incItem
          by_cases htE : t = edgeB
          · subst htE
            have h2 := (hun _ ht).2
            rw [heffI, hbE] at h2
            linarith
          · by_cases htB : t = incB
            · subst htB
              have h2 := (hun _ ht).2
              have h3 := ht edgeB
              rw [heffI, hbidB] at h2
              rw [hbidB, hbE] at h3
              linarith
            · have h3 := ht edgeB
              rw [hbid_other_inc t htE htB, hbE] at h3
              linarith
        · exact h1
      rw [Finset.sum_eq_add edgeB incB hEB (fun i _ hi => hothers_inc i hi.1 hi.2) (by simp)
        (by simp), hxB] at hfull
      linarith
    · have hP := lib_pacing heq edgeB hcap
      rw [hVE, hPE, hxe] at hP
      set z := x edgeB incItem
      set pe := I.price m edgeB edgeItem
      set pi := I.price m edgeB incItem
      have hA : 0 < 1 + ε - pe := by
        have : max (γ * (1 + ε)) ((1 + ε) / I.M) < 1 + ε :=
          max_lt (by nlinarith) hqlt
        linarith
      have hzpos : 0 < z := by
        rcases hxz0.lt_or_eq with h | h
        · exact h
        · exfalso; rw [← h] at hP; linarith
      have htopE := lib_top_of_pos heq hzpos
      have hmB' : m incB ≤ 1 + ε := by
        have := htopE incB
        rw [hbidB, hbidEi] at this
        have : m edgeB * ((1 + ε) / I.M) ≤ 1 + ε := by
          rw [mul_div_assoc', div_le_iff₀ hMpos]; nlinarith
        linarith
      have hpi : pi ≤ max ((1 + ε) / I.M) (m incB) := by
        show I.price m edgeB incItem ≤ _
        unfold Instance.price
        rw [heffI]
        apply max_le_max hsigEi
        apply I.lib_highestOther_le m edgeB incItem (by linarith)
        intro i' hi'
        by_cases hiB : i' = incB
        · rw [hiB, hbidB]
        · rw [hbid_other_inc i' hi' hiB]; linarith
      have hD : pi - (1 + ε) / I.M ≤ (1 + ε) - (1 + ε) / I.M := by
        rcases le_total ((1 + ε) / I.M) (m incB) with h | h
        · rw [max_eq_right h] at hpi; linarith
        · rw [max_eq_left h] at hpi; linarith
      have hkey : 1 + ε - pe = z * (pi - (1 + ε) / I.M) := by linarith
      have hzD : 1 + ε - pe ≤ z * ((1 + ε) - (1 + ε) / I.M) := by
        rw [hkey]; exact mul_le_mul_of_nonneg_left hD hzpos.le
      have hpos1 : 0 < (1 + ε) - (1 + ε) / I.M := by linarith
      by_contra hcon
      push Not at hcon
      rcases le_total (γ * (1 + ε)) ((1 + ε) / I.M) with h | h
      · rw [max_eq_right h] at hpe
        have : z * ((1 + ε) - (1 + ε) / I.M) < 1 * ((1 + ε) - (1 + ε) / I.M) :=
          mul_lt_mul_of_pos_right (by linarith) hpos1
        linarith
      · rw [max_eq_left h] at hpe
        have h1 : z * ((1 + ε) - (1 + ε) / I.M) ≤ z * (1 + ε) := by
          have h0 : 0 ≤ (1 + ε) / I.M := by positivity
          have := mul_nonneg hzpos.le h0
          linarith [mul_sub z (1 + ε) ((1 + ε) / I.M)]
        have h2 : z * (1 + ε) < (1 - γ) * (1 + ε) := mul_lt_mul_of_pos_right hcon (by linarith)
        have h3 : (1 - γ) * (1 + ε) = 1 + ε - γ * (1 + ε) := by ring
        linarith
