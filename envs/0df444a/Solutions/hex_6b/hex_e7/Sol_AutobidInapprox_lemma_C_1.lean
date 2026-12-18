-- Prove2me | solution 1 for AutobidInapprox.lemma_C_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:43:10.976065+00:00
-- url     : https://prove2.me/submissions/e06d7fcd-144c-4803-a9da-da4970f748cf

import Mathlib
import Definitions.hex_81.hex_4f.Def_AutobidInapprox_Extension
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

namespace AutobidInapprox

theorem lib_sum_range_add {S K : Type} [Fintype S] [Fintype K] (it : K → S)
    (hit : Function.Injective it) (b : S) (hb : ∀ t, it t ≠ b) (f : S → ℝ)
    (hf : ∀ j, j ≠ b → (∀ t, it t ≠ j) → f j = 0) : ∑ j, f j = ∑ t, f (it t) + f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), add_comm]
  congr 1
  have hmap : ∑ j ∈ Finset.univ.map ⟨it, hit⟩, f j = ∑ t, f (it t) := Finset.sum_map _ _ _
  rw [← hmap]
  symm
  apply Finset.sum_subset
  · intro j hj
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hj
    exact Finset.mem_erase.2 ⟨hb t, Finset.mem_univ _⟩
  · intro j hj hnot
    apply hf j (Finset.ne_of_mem_erase hj)
    intro t ht; apply hnot; rw [← ht]; exact Finset.mem_map_of_mem _ (Finset.mem_univ t)

end AutobidInapprox

namespace AutobidInapprox
namespace Instance
variable {N S : Type} [Fintype N] [Fintype S] {I : Instance N S}

/-- Local analysis of a `k`-ary NAND gate, allowing a reserve price (e.g. a signal) for the output
on its input items, as long as it is below the output's value. -/
theorem nand_localG {k : ℕ} (η δ R : ℝ) (hη : 0 < η) (hδ : 0 < δ) (hM : 1 ≤ I.M)
    (o : N) (inp : Fin k → N) (it : Fin k → S) (b : S)
    (hit : Function.Injective it) (hitb : ∀ t, it t ≠ b) (hinp : ∀ t, inp t ≠ o)
    (hvo : ∀ t, I.val o (it t) = η * (1 + δ) / k)
    (hvi : ∀ t, I.val (inp t) (it t) = η / (k * I.M))
    (hvz : ∀ t i, i ≠ o → i ≠ inp t → I.val i (it t) = 0)
    (hvnn : ∀ i j, 0 ≤ I.val i j)
    (hreso : ∀ t, I.effReserve o (it t) < η * (1 + δ) / k)
    (hvob : I.val o b = η) (hvoz : ∀ j, j ≠ b → (∀ t, it t ≠ j) → I.val o j = 0)
    {m : N → ℝ} {x : N → S → ℝ} (heq : I.IsEquilibrium m x)
    (hPb : I.price m o b = η * R) (hWb : 0 < x o b → R ≤ m o) (hFb : R < m o → x o b = 1) :
    (∀ t, x o (it t) = 1 ∧
      I.price m o (it t) = max (I.effReserve o (it t)) (m (inp t) * (η / (k * I.M)))) ∧
    ((∀ t, m (inp t) = I.M) → δ < R - 1 → m o ≤ R) ∧
    (1 ≤ k → 1 ≤ R → ∑ t, I.price m o (it t) + η * (R - 1) < η * (1 + δ) → m o = I.M) ∧
    (1 ≤ k → I.M < R → ∑ t, I.price m o (it t) < η * (1 + δ) → m o = I.M) := by
  have hmge := lib_m_ge heq
  have hmle := lib_m_le heq
  have hxn := lib_x_nonneg heq
  have hb : ∀ i j, I.bid m i j = m i * I.val i j := fun _ _ => rfl
  have hMpos : 0 < I.M := by linarith
  have hC0 : ∀ t, x o (it t) = 1 ∧
      I.price m o (it t) = max (I.effReserve o (it t)) (m (inp t) * (η / (k * I.M))) := by
    intro t
    have hk : (0 : ℝ) < k := by have := t.pos; exact_mod_cast this
    have hbo : I.bid m o (it t) = m o * (η * (1 + δ) / k) := by rw [hb, hvo]
    have hbi : I.bid m (inp t) (it t) = m (inp t) * (η / (k * I.M)) := by rw [hb, hvi]
    have hbi_le : I.bid m (inp t) (it t) ≤ η / k := by
      rw [hbi, show η / (k * I.M) = (η / k) / I.M by field_simp, mul_div_assoc']
      rw [div_le_iff₀ hMpos]
      have : 0 ≤ η / k := by positivity
      nlinarith [hmle (inp t)]
    have hvo_ge : η * (1 + δ) / k ≤ I.bid m o (it t) := by
      rw [hbo]; exact le_mul_of_one_le_left (by positivity) (hmge o)
    have hbo_gt : η / k < I.bid m o (it t) := by
      have h1 : η / k < η * (1 + δ) / k := by
        apply div_lt_div_of_pos_right _ hk; nlinarith
      linarith
    have hlt : ∀ i, i ≠ o → I.bid m i (it t) < I.bid m o (it t) := by
      intro i hi
      by_cases h : i = inp t
      · rw [h]; linarith
      · rw [hb, hvz t i hi h, mul_zero]; linarith [show 0 < η / k by positivity]
    have htop : I.IsTopBid m o (it t) := by
      intro i; by_cases h : i = o
      · rw [h]
      · exact (hlt i h).le
    have hs : ∑ i, x i (it t) = 1 := by
      obtain ⟨h1, h2⟩ := heq.2.2.2.1 (it t)
      rcases h1.lt_or_eq with hlt1 | heq1
      · have := (h2 hlt1 o htop).2; have := hreso t; linarith
      · exact heq1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o), Finset.sum_eq_zero] at hs
    · refine ⟨by linarith, ?_⟩
      unfold Instance.price
      congr 1
      rw [← hbi]
      apply I.lib_highestOther_eq m o (inp t) (hinp t) _ (by rw [hbi]; exact mul_nonneg (by linarith [hmge (inp t)]) (by positivity))
      intro i hi
      by_cases h : i = inp t
      · rw [h]
      · rw [hb, hvz t i hi h, mul_zero, hbi]; exact mul_nonneg (by linarith [hmge (inp t)]) (by positivity)
    · intro i hi; exact lib_x_zero_of_lt heq (hlt i (Finset.ne_of_mem_erase hi))
  have hval : ∑ j, x o j * I.val o j = ∑ _t : Fin k, η * (1 + δ) / k + x o b * η := by
    rw [lib_sum_range_add it hit b hitb (fun j => x o j * I.val o j)
      (fun j h1 h2 => by rw [hvoz j h1 h2, mul_zero])]
    simp only [(fun t => (hC0 t).1), one_mul, hvo, hvob]
  have hpay : ∑ j, x o j * I.price m o j = ∑ t, I.price m o (it t) + x o b * I.price m o b := by
    rw [lib_sum_range_add it hit b hitb (fun j => x o j * I.price m o j)
      (fun j h1 h2 => lib_pay_zero_of_val_zero heq (hvoz j h1 h2))]
    simp only [(fun t => (hC0 t).1), one_mul]
  have hxb1 := lib_x_le_one heq o b
  have hxb0 := hxn o b
  refine ⟨hC0, ?_, ?_, ?_⟩
  · intro hall hR
    by_contra hcon; push Not at hcon
    have hx1 := hFb hcon
    have hros := lib_ros heq o
    rw [hval, hpay, hx1, hPb] at hros
    have hpt : ∀ t, η / k ≤ I.price m o (it t) := by
      intro t
      rw [(hC0 t).2, hall t]
      apply le_trans _ (le_max_right _ _)
      have hk : (0 : ℝ) < k := by have := t.pos; exact_mod_cast this
      rw [show I.M * (η / (k * I.M)) = η / k by field_simp]
    have hsum : ∑ t : Fin k, η / (k : ℝ) ≤ ∑ t, I.price m o (it t) := Finset.sum_le_sum (fun t _ => hpt t)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum hros
    have hkk : (k : ℝ) * (η * (1 + δ) / k) - k * (η / k) ≤ η * δ := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp; positivity
      · have hk' : (0:ℝ) < k := by exact_mod_cast hk
        field_simp; ring_nf; rfl
    nlinarith
  · intro hk1 hR1 hsum
    by_contra hcon
    have hpac := lib_pacing heq o hcon
    rw [hval, hpay, hPb] at hpac
    have hk' : (0:ℝ) < k := by exact_mod_cast hk1
    have e1 : ∑ t : Fin k, η * (1 + δ) / (k : ℝ) = η * (1 + δ) := by
      simp [Finset.sum_const]; field_simp
    rw [e1] at hpac
    have h4 : x o b * (η * (R - 1)) ≤ η * (R - 1) := by
      have : 0 ≤ η * (R - 1) := mul_nonneg hη.le (by linarith)
      nlinarith
    nlinarith
  · intro hk1 hMR hsum
    by_contra hcon
    have hx0 : x o b = 0 := by
      rcases hxb0.lt_or_eq with h | h
      · have := hWb h; have := hmle o; linarith
      · exact h.symm
    have hpac := lib_pacing heq o hcon
    rw [hval, hpay, hx0] at hpac
    have hk' : (0:ℝ) < k := by exact_mod_cast hk1
    have e1 : ∑ t : Fin k, η * (1 + δ) / (k : ℝ) = η * (1 + δ) := by
      simp [Finset.sum_const]; field_simp
    rw [e1] at hpac
    linarith

end Instance
end AutobidInapprox

namespace AutobidInapprox

/-- The NAND gate extension: one new output bidder `none`, input items `inr (some t)` and a burn
item `inr none` with item reserve `R`. -/
def nandExtG {N S : Type} (I : Instance N S) (k : ℕ) (inp : Fin k → N) (δ R γ : ℝ) :
    Instance (Option N) (S ⊕ Option (Fin k)) where
  val := fun i j => match i, j with
    | some i, Sum.inl j => I.val i j
    | none, Sum.inl _ => 0
    | some i, Sum.inr (some t) => if i = inp t then 1 / (k * I.M) else 0
    | none, Sum.inr (some _) => 1 * (1 + δ) / k
    | some _, Sum.inr none => 0
    | none, Sum.inr none => 1
  M := I.M
  reserve := fun j => match j with
    | Sum.inl j => I.reserve j
    | Sum.inr none => R
    | Sum.inr (some _) => 0
  signal := fun i j => match i, j with
    | some i, Sum.inl j => I.signal i j
    | none, Sum.inl _ => 0
    | some i, Sum.inr (some t) => γ * (if i = inp t then 1 / (k * I.M) else 0)
    | none, Sum.inr (some _) => γ * (1 * (1 + δ) / k)
    | some _, Sum.inr none => 0
    | none, Sum.inr none => γ * 1

section
open Instance
variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (k : ℕ) (inp : Fin k → N) (δ R γ : ℝ)

theorem nandExtG_valid (hI : I.Valid) (hδ : 0 < δ) (hR : 0 ≤ R) (hγ0 : 0 ≤ γ) : (nandExtG I k inp δ R γ).Valid := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨?_, h2, ?_, ?_⟩
  · intro i j
    rcases i with _ | i <;> rcases j with j | _ | t <;> simp only [nandExtG]
    all_goals first | positivity | exact h1 _ _ | (split_ifs <;> positivity)
  · intro j; rcases j with j | _ | t <;> simp only [nandExtG]
    all_goals first | exact h3 _ | exact hR | exact le_rfl
  · intro i j
    rcases i with _ | i <;> rcases j with j | _ | t <;> simp only [nandExtG]
    all_goals first | exact le_rfl | exact h4 _ _ | positivity | (split_ifs <;> positivity)

theorem nandExtG_cons (hI : I.Valid) (hδ : 0 < δ) (hR : 0 ≤ R) (hγ0 : 0 ≤ γ)
    (hpos : ∀ j, (∃ i, 0 < I.val i j) ∨ 0 < I.reserve j) :
    IsConservativeExt I (nandExtG I k inp δ R γ) ⟨some, Option.some_injective _⟩ ⟨Sum.inl, Sum.inl_injective⟩ := by
  set I' := nandExtG I k inp δ R γ
  have hM : I'.M = I.M := rfl
  have hM1 : 1 ≤ I.M := hI.2.1
  refine ⟨fun _ _ => rfl, rfl, fun _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
  · -- old never new
    intro m hm i hi j hj hcan
    obtain ⟨i', rfl⟩ := hi
    simp only [Function.Embedding.coeFn_mk] at hcan hj
    rcases j with j | _ | t
    · exact hj ⟨j, rfl⟩
    · -- burn item: the old bidder bids 0, the output bids m none > 0
      have := hcan.1 none
      simp only [Instance.bid, I', nandExtG, mul_zero, mul_one] at this
      linarith [(hm none).1]
    · have := hcan.1 none
      simp only [Instance.bid, I', nandExtG] at this
      have hk : (0 : ℝ) < k := by exact_mod_cast t.pos
      have hb1 : m (some i') * (if i' = inp t then 1 / (k * I.M) else 0) ≤ 1 / k := by
        split_ifs
        · rw [show (1:ℝ) / (k * I.M) = (1 / k) / I.M by field_simp, mul_div_assoc', div_le_iff₀ (by linarith)]
          have : 0 ≤ (1:ℝ) / k := by positivity
          nlinarith [(hm (some i')).2]
        · rw [mul_zero]; positivity
      have hb2 : 1 / (k:ℝ) < m none * (1 * (1 + δ) / k) := by
        have h1 : 1 / (k:ℝ) < 1 * (1 + δ) / k := by apply div_lt_div_of_pos_right _ hk; linarith
        have h2 : 1 * (1 + δ) / (k:ℝ) ≤ m none * (1 * (1 + δ) / k) :=
          le_mul_of_one_le_left (by positivity) (hm none).1
        linarith
      linarith
  · -- new never old
    intro m hm i hi j hj hcan
    rcases i with _ | i
    swap
    · exact hi ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := hj
    simp only [Function.Embedding.coeFn_mk] at hcan
    have hb0 : I'.bid m none (Sum.inl j) = 0 := by simp [Instance.bid, I', nandExtG]
    rcases hpos j with ⟨i, hi⟩ | hr
    · have := hcan.1 (some i)
      rw [hb0] at this
      simp only [Instance.bid, I', nandExtG] at this
      have := mul_pos (lt_of_lt_of_le zero_lt_one (hm (some i)).1) hi
      linarith
    · have := hcan.2
      rw [hb0] at this
      simp only [Instance.effReserve, I', nandExtG] at this
      have := le_max_left (I.reserve j) 0
      linarith
  · -- prices of old bidders on old items
    intro m i j
    simp only [Function.Embedding.coeFn_mk]
    unfold Instance.price
    congr 1
    apply le_antisymm
    · apply I'.lib_highestOther_le m (some i) (Sum.inl j) (I.lib_highestOther_nonneg _ _ _)
      intro i' hi'
      rcases i' with _ | i'
      · simp [Instance.bid, I', nandExtG]; exact I.lib_highestOther_nonneg _ _ _
      · have hne : i' ≠ i := fun h => hi' (by rw [h])
        have := I.lib_bid_le_highestOther (fun i'' => m (some i'')) hne j
        simpa [Instance.bid, I', nandExtG] using this
    · apply I.lib_highestOther_le _ i j (I'.lib_highestOther_nonneg _ _ _)
      intro i' hi'
      have := I'.lib_bid_le_highestOther m (i := some i) (i' := some i') (fun h => hi' (Option.some_injective _ h)) (Sum.inl j)
      simpa [Instance.bid, I', nandExtG] using this

/-- Equilibrium analysis of the NAND extension with signals. -/
theorem nandExtG_eq (hI : I.Valid) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hδ : 0 < δ) (hR : 1 ≤ R)
    {m : Option N → ℝ} {x : Option N → S ⊕ Option (Fin k) → ℝ}
    (heq : (nandExtG I k inp δ R γ).IsEquilibrium m x) :
    (∀ t, (nandExtG I k inp δ R γ).price m none (Sum.inr (some t)) =
      max (γ * (1 * (1 + δ) / k)) (m (some (inp t)) * (1 / (k * I.M)))) ∧
    ((∀ t, m (some (inp t)) = I.M) → δ < R - 1 → m none ≤ R) ∧
    (1 ≤ k → ∑ t, (nandExtG I k inp δ R γ).price m none (Sum.inr (some t)) + 1 * (R - 1) < 1 * (1 + δ) →
      m none = I.M) ∧
    (1 ≤ k → I.M < R → ∑ t, (nandExtG I k inp δ R γ).price m none (Sum.inr (some t)) < 1 * (1 + δ) →
      m none = I.M) := by
  set I' := nandExtG I k inp δ R γ
  have hV := nandExtG_valid I k inp δ R γ hI hδ (by linarith) hγ0
  have hreso : ∀ t, I'.effReserve none (Sum.inr (some t)) = γ * (1 * (1 + δ) / k) := by
    intro t; simp only [Instance.effReserve, I', nandExtG]
    exact max_eq_right (by positivity)
  have hresb : ∀ i, I'.effReserve i (Sum.inr none) = R := by
    intro i; rcases i with _ | i <;> simp only [Instance.effReserve, I', nandExtG]
    · exact max_eq_left (by linarith)
    · exact max_eq_left (by linarith)
  have hbidb : ∀ i, i ≠ none → I'.bid m i (Sum.inr none) = 0 := by
    intro i hi; rcases i with _ | i
    · exact absurd rfl hi
    · simp [Instance.bid, I', nandExtG]
  have hpb : I'.price m none (Sum.inr none) = 1 * R := by
    unfold Instance.price
    rw [hresb, one_mul]
    apply max_eq_left
    apply I'.lib_highestOther_le m none _ (by linarith)
    intro i hi; rw [hbidb i hi]; linarith
  have hWb : 0 < x none (Sum.inr none) → R ≤ m none := by
    intro hx
    have := lib_res_of_pos heq hx
    rw [hresb] at this; simpa [Instance.bid, I', nandExtG] using this
  have hFb : R < m none → x none (Sum.inr none) = 1 := by
    intro hlt
    have hbo : I'.bid m none (Sum.inr none) = m none := by simp [Instance.bid, I', nandExtG]
    have htop : I'.IsTopBid m none (Sum.inr none) := by
      intro i; by_cases h : i = none
      · rw [h]
      · rw [hbidb i h, hbo]; linarith
    obtain ⟨h1, h2⟩ := heq.2.2.2.1 (Sum.inr none)
    have hs : ∑ i, x i (Sum.inr none) = 1 := by
      rcases h1.lt_or_eq with hlt1 | heq1
      · have := (h2 hlt1 none htop).2; rw [hbo, hresb] at this; linarith
      · exact heq1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ none), Finset.sum_eq_zero] at hs
    · linarith
    · intro i hi
      apply lib_x_zero_of_lt heq (i' := none)
      rw [hbidb i (Finset.ne_of_mem_erase hi), hbo]; linarith
  have hL := I'.nand_localG (o := none) (inp := fun t => some (inp t)) (it := fun t => Sum.inr (some t))
    (b := Sum.inr none) 1 δ R one_pos hδ hI.2.1
    (fun t t' h => by simpa using h) (fun t => by simp) (fun t => by simp)
    (fun t => by simp [I', nandExtG]) (fun t => by simp [I', nandExtG])
    (fun t i hi1 hi2 => by
      rcases i with _ | i
      · exact absurd rfl hi1
      · have : i ≠ inp t := fun h => hi2 (by rw [h])
        simp [I', nandExtG, this])
    hV.1
    (fun t => by
      rw [hreso]
      have hk : (0 : ℝ) < k := by have := t.pos; exact_mod_cast this
      have : 0 < 1 * (1 + δ) / (k : ℝ) := by positivity
      nlinarith)
    (by simp [I', nandExtG])
    (fun j h1 h2 => by
      rcases j with j | _ | t
      · simp [I', nandExtG]
      · exact absurd rfl h1
      · exact absurd rfl (h2 t))
    heq hpb hWb hFb
  refine ⟨fun t => by rw [(hL.1 t).2, hreso]; rfl, hL.2.1, fun hk => hL.2.2.1 hk hR, hL.2.2.2⟩

theorem nandExtG_gamma (hI : I.Valid) (hδ : 0 < δ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsig : I.GammaSignals γ) : (nandExtG I k inp δ R γ).GammaSignals γ := by
  intro i j
  have hM : 0 ≤ I.M := by linarith [hI.2.1]
  rcases i with _ | i <;> rcases j with j | _ | t <;> simp only [nandExtG]
  all_goals first
    | exact hsig _ _
    | exact ⟨le_rfl, mul_le_of_le_one_left (by positivity) hγ1.le⟩
    | exact ⟨le_rfl, mul_le_of_le_one_left (by split_ifs <;> positivity) hγ1.le⟩
    | (constructor <;> simp <;> done)

end
end AutobidInapprox


open AutobidInapprox AutobidInapprox.Instance in
theorem solution (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ε : ℝ) (hε : 0 < ε) {N S : Type} [Fintype N] [Fintype S]
    (I : Instance N S) (hI : I.Valid) (hsig : I.GammaSignals γ)
    (hpos : ∀ j, (∃ i, 0 < I.val i j) ∨ 0 < I.reserve j) (a a' : N) (haa : a ≠ a') :
    ∃ (N' S' : Type) (_ : Fintype N') (_ : Fintype S') (eN : N ↪ N') (eS : S ↪ S')
      (I' : Instance N' S') (o : N'),
      I'.Valid ∧ I'.GammaSignals γ ∧ o ∉ Set.range eN ∧ IsConservativeExt I I' eN eS ∧
      ∀ (m : N' → ℝ) (x : N' → S' → ℝ), I'.IsEquilibrium m x →
        LowOrHigh ε I.M (m (eN a)) → LowOrHigh ε I.M (m (eN a')) →
        ((m (eN a) = I.M ∧ m (eN a') = I.M) → 1 ≤ m o ∧ m o ≤ 1 + 3 * ε) ∧
        (¬ (m (eN a) = I.M ∧ m (eN a') = I.M) → m o = I.M) := by
  have hM1 : 1 ≤ I.M := hI.2.1
  have hMpos : 0 < I.M := by linarith
  set inp : Fin 2 → N := ![a, a']
  set δ : ℝ := if 1 + ε < I.M then min (min (ε / 2) ((I.M - 1 - ε) / (4 * I.M))) ((1 - γ) / 8)
    else (1 - γ) / 8 with hδdef
  set R : ℝ := if 1 + ε < I.M then 1 + 2 * δ else I.M + 1 with hRdef
  have hδ : 0 < δ := by
    rw [hδdef]; split_ifs with h
    · apply lt_min (lt_min (by linarith) (div_pos (by linarith) (by linarith))); linarith
    · linarith
  have hδγ : δ ≤ (1 - γ) / 8 := by
    rw [hδdef]; split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have hR1 : 1 ≤ R := by rw [hRdef]; split_ifs <;> linarith
  refine ⟨Option N, S ⊕ Option (Fin 2), inferInstance, inferInstance, ⟨some, Option.some_injective _⟩,
    ⟨Sum.inl, Sum.inl_injective⟩, nandExtG I 2 inp δ R γ, none,
    nandExtG_valid I 2 inp δ R γ hI hδ (by linarith) hγ0, nandExtG_gamma I 2 inp δ R γ hI hδ hγ0 hγ1 hsig,
    ?_, nandExtG_cons I 2 inp δ R γ hI hδ (by linarith) hγ0 hpos, ?_⟩
  · rintro ⟨i, hi⟩; exact Option.some_ne_none i hi
  · intro m x heq ha ha'
    have hE := nandExtG_eq I 2 inp δ R γ hI hγ0 hγ1 hδ hR1 heq
    have hmge := lib_m_ge heq
    have hmle := lib_m_le heq
    have hIM : (nandExtG I 2 inp δ R γ).M = I.M := rfl
    simp only [Function.Embedding.coeFn_mk] at ha ha' ⊢
    have hp : ∀ t, (nandExtG I 2 inp δ R γ).price m none (Sum.inr (some t)) =
        max (γ * (1 + δ) / 2) (m (some (inp t)) / (2 * I.M)) := by
      intro t; rw [hE.1 t]; push_cast; congr 1 <;> ring
    -- every price is at most 1/2
    have hγδ : γ * (1 + δ) ≤ 1 := by nlinarith
    have hp_half : ∀ t, (nandExtG I 2 inp δ R γ).price m none (Sum.inr (some t)) ≤ 1 / 2 := by
      intro t; rw [hp]
      apply max_le (by linarith)
      rw [div_le_iff₀ (by positivity)]; have := hmle (some (inp t)); rw [hIM] at this; linarith
    have hsum2 : ∀ f : Fin 2 → ℝ, ∑ t, f t = f 0 + f 1 := fun f => Fin.sum_univ_two f
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨hmge none, ?_⟩
      by_cases hreg : 1 + ε < I.M
      · have hle := hE.2.1 (fun t => by fin_cases t <;> simp [inp, h1, h2])
          (by rw [hRdef, if_pos hreg]; linarith)
        rw [hRdef, if_pos hreg] at hle
        have : δ ≤ ε / 2 := by
          rw [hδdef, if_pos hreg]; exact le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      · push Not at hreg
        have := hmle none; rw [hIM] at this; linarith
    · intro hnot
      -- the low input
      obtain ⟨t0, ht0⟩ : ∃ t0 : Fin 2, m (some (inp t0)) ≤ 1 + ε := by
        rcases ha with ⟨_, h⟩ | h
        · exact ⟨0, by simpa [inp] using h⟩
        · rcases ha' with ⟨_, h'⟩ | h'
          · exact ⟨1, by simpa [inp] using h'⟩
          · exact absurd ⟨h, h'⟩ hnot
      by_cases hreg : 1 + ε < I.M
      · apply hE.2.2.1 (by norm_num)
        have hδ1 : δ ≤ (I.M - 1 - ε) / (4 * I.M) := by
          rw [hδdef, if_pos hreg]; exact le_trans (min_le_left _ _) (min_le_right _ _)
        have hlow : (nandExtG I 2 inp δ R γ).price m none (Sum.inr (some t0)) < (1 - 2 * δ) / 2 := by
          rw [hp]
          apply max_lt
          · rw [div_lt_div_iff_of_pos_right (by norm_num)]; nlinarith
          · rw [div_lt_iff₀ (by positivity)]
            have : δ * (4 * I.M) ≤ I.M - 1 - ε := by rwa [le_div_iff₀ (by positivity)] at hδ1
            nlinarith
        have hRv : R = 1 + 2 * δ := by rw [hRdef, if_pos hreg]
        have hother := hp_half (1 - t0)
        have hs : ∑ t, (nandExtG I 2 inp δ R γ).price m none (Sum.inr (some t)) =
            (nandExtG I 2 inp δ R γ).price m none (Sum.inr (some t0)) +
            (nandExtG I 2 inp δ R γ).price m none (Sum.inr (some (1 - t0))) := by
          rw [hsum2]; fin_cases t0 <;> simp [add_comm]
        rw [hs]; linarith
      · push Not at hreg
        apply hE.2.2.2 (by norm_num) (by rw [hRdef, if_neg (by linarith)]; linarith)
        rw [hsum2]
        have := hp_half 0; have := hp_half 1
        linarith
