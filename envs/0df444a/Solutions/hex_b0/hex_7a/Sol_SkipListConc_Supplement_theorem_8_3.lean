-- Prove2me | solution 1 for SkipListConc.Supplement.theorem_8_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T06:08:38.138729+00:00
-- url     : https://prove2.me/submissions/f8249b1d-c367-47e3-a6e0-2e7ae0564c10
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_73.hex_d5.Def_SkipListConc_IsPromotionNoise
import Definitions.hex_7b.hex_08.Def_SkipListConc_height
import Theorems.hex_7b.hex_f5.Thm_SkipListConc_Supplement_theorem_A
import Theorems.hex_86.hex_33.Thm_SkipListConc_Supplement_theorem_B
import Theorems.hex_6b.hex_85.Thm_SkipListConc_theorem_C
import Theorems.hex_b2.hex_32.Thm_SkipListConc_Supplement_theorem_E
import Theorems.hex_33.hex_01.Thm_SkipListConc_Supplement_theorem_F
import Definitions.hex_71.hex_b8.Def_SkipListConc_entropy
import Definitions.hex_2b.hex_15.Def_SkipListConc_Supplement_benchSum
import Definitions.hex_33.hex_78.Def_SkipListConc_Supplement_accessList
import Definitions.hex_05.hex_f7.Def_SkipListConc_Supplement_IsStationarySource
import Definitions.hex_12.hex_60.Def_SkipListConc_Supplement_IsPiecewiseStationarySource
import Definitions.hex_89.hex_45.Def_SkipListConc_Supplement_treeAncestors
import Definitions.hex_04.hex_dc.Def_SkipListConc_Supplement_treeChargeCost
import Definitions.hex_41.hex_6f.Def_SkipListConc_horSteps
import Definitions.hex_24.hex_7a.Def_SkipListConc_searchCost
import Definitions.hex_ac.hex_af.Def_SkipListConc_Supplement_chargeBench
import Definitions.hex_9a.hex_3d.Def_SkipListConc_Supplement_treeCharge
import Definitions.hex_ba.hex_a5.Def_SkipListConc_Supplement_treeTotalCost
import Definitions.hex_8c.hex_12.Def_SkipListConc_Supplement_treeReseededCost
import Definitions.hex_f1.hex_77.Def_SkipListConc_Supplement_chargeCost
import Definitions.hex_5c.hex_a5.Def_SkipListConc_Supplement_reseededCost
import Definitions.hex_48.hex_26.Def_SkipListConc_Supplement_costXa
import Definitions.hex_a3.hex_3c.Def_SkipListConc_Supplement_costXb
import Definitions.hex_14.hex_cd.Def_SkipListConc_Supplement_rebuildCost
import Definitions.hex_5d.hex_8a.Def_SkipListConc_totalCost
import Definitions.hex_5c.hex_85.Def_SkipListConc_Supplement_rsHeightChange
import Definitions.hex_56.hex_3f.Def_SkipListConc_Supplement_OPTWB
import Definitions.hex_49.hex_ba.Def_SkipListConc_Supplement_IsWeaklyBounded
import Definitions.hex_72.hex_65.Def_SkipListConc_Supplement_touched

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.QCommon

open SkipListConc

noncomputable def F (p : ℝ) {K : ℕ} (c : ℕ) (w : ℝ × (ℕ → Fin K) × ℕ) : ℕ :=
  if w.1 ≤ p ^ c then c + ((w.2.1 c : ℕ) + 1) + w.2.2 else c

lemma height_succ (p : ℝ) {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (i : ℕ) (ω : Ω) :
    height p ξ x (i + 2) ω = F p (height p ξ x (i + 1) ω) (ξ (x, i + 2) ω) := by
  simp only [height, F]

lemma le_F (p : ℝ) {K : ℕ} (c : ℕ) (w : ℝ × (ℕ → Fin K) × ℕ) : c ≤ F p c w := by
  unfold F; split_ifs <;> omega

lemma height_mono (p : ℝ) {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (ω : Ω) : Monotone (fun j => height p ξ x j ω) := by
  apply monotone_nat_of_le_succ
  intro n
  rcases n with _ | n
  · simp only [height]; omega
  · show height p ξ x (n + 1) ω ≤ height p ξ x (n + 2) ω
    rw [height_succ]; exact le_F p _ _

lemma height_pos (p : ℝ) {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (ω : Ω) (j : ℕ) : 1 ≤ height p ξ x j ω := by
  have := height_mono p ξ x ω (Nat.zero_le j)
  simpa [height] using this



end SkipListConc.Dev.QCommon
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SkipListConc.Dev.S83

open SkipListConc SkipListConc.Supplement

lemma searchCost_eq {α : Type*} [LinearOrder α] (S : Finset α) (h : α → ℕ) (x : α) (hx : x ∈ S) :
    searchCost S h x = (S.sup h - h x + 1) + horSteps S h x := by
  unfold searchCost horSteps
  rw [Finset.sum_add_distrib]
  have : h x ≤ S.sup h := Finset.le_sup (f := h) hx
  simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  congr 1
  omega

lemma anc_card {α : Type*} [LinearOrder α] (S S' : Finset α) (h : α → ℕ) (x : α)
    (hx : x ∈ S) (hsub : S' ⊆ S) (hrest : ∀ w ∈ S, w ∉ S' → w = x)
    (hge : x ∈ S' ∨ ∀ y ∈ S', h x ≤ h y) :
    (treeAncestors S' h x).card ≤ searchCost S h x := by
  rw [searchCost_eq S h x hx]
  set A := treeAncestors S' h x with hA
  have hA1 : ∀ y ∈ A, y ∈ S' ∧ y ≠ x ∧ ∀ w ∈ S', min x y ≤ w → w ≤ max x y → w ≠ y →
      (h w < h y ∨ (h w = h y ∧ y < w)) := by
    intro y hy
    simp only [hA, treeAncestors, Finset.mem_filter, Finset.mem_erase] at hy
    exact ⟨hy.1.2, hy.1.1, hy.2⟩
  have hA2 : ∀ y ∈ A, h x ≤ h y := by
    intro y hy
    obtain ⟨hyS, hyx, hcond⟩ := hA1 y hy
    rcases hge with hxS' | hge'
    · have := hcond x hxS' (min_le_left _ _) (le_max_left _ _) (Ne.symm hyx)
      omega
    · exact hge' y hyS
  have hA3 : ∀ y ∈ A, ∀ w ∈ S, min x y ≤ w → w ≤ max x y → h w ≤ h y := by
    intro y hy w hw hw1 hw2
    obtain ⟨hyS, hyx, hcond⟩ := hA1 y hy
    by_cases hwy : w = y
    · rw [hwy]
    by_cases hwS' : w ∈ S'
    · have := hcond w hwS' hw1 hw2 hwy
      omega
    · rw [hrest w hw hwS']
      exact hA2 y hy
  have hsplit : A ⊆ A.filter (· < x) ∪ A.filter (x < ·) := by
    intro y hy
    have hyx := (hA1 y hy).2.1
    rcases lt_or_gt_of_ne hyx with h1 | h1
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hy, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hy, h1⟩)
  have hL : (A.filter (· < x)).card ≤ horSteps S h x := by
    unfold horSteps levelSteps
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun y => (⟨h y, y⟩ : Σ _ : ℕ, α)) ?_ ?_
    · intro y hy
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hy
      obtain ⟨hyA, hyx⟩ := hy
      have hyS := hsub (hA1 y hyA).1
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_Icc,
        Finset.mem_filter]
      refine ⟨⟨hA2 y hyA, Finset.le_sup (f := h) hyS⟩, hyS, hyx.le, le_rfl, ?_⟩
      intro w hw hyw hwx
      exact hA3 y hyA w hw (by rw [min_eq_right hyx.le]; exact hyw)
        (by rw [max_eq_left hyx.le]; exact hwx)
    · intro y1 _ y2 _ heq
      simp at heq; exact heq.2
  have hR : (A.filter (x < ·)).card ≤ S.sup h - h x + 1 := by
    have : (A.filter (x < ·)).card ≤ (Finset.Icc (h x) (S.sup h)).card := by
      refine Finset.card_le_card_of_injOn h ?_ ?_
      · intro y hy
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hy
        obtain ⟨hyA, hyx⟩ := hy
        have hyS := hsub (hA1 y hyA).1
        simp only [Finset.coe_Icc, Set.mem_Icc]
        exact ⟨hA2 y hyA, Finset.le_sup (f := h) hyS⟩
      · intro y1 hy1 y2 hy2 heq
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hy1 hy2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := (hA1 y2 hy2.1).2.2 y1 (hA1 y1 hy1.1).1
            (by rw [min_eq_left hy2.2.le]; exact hy1.2.le)
            (by rw [max_eq_right hy2.2.le]; exact hlt.le) hlt.ne
          have heq' : h y1 = h y2 := heq
          rcases this with h1 | ⟨_, h1⟩
          · omega
          · exact absurd h1 (not_lt.2 hlt.le)
        · have := (hA1 y1 hy1.1).2.2 y2 (hA1 y2 hy2.1).1
            (by rw [min_eq_left hy1.2.le]; exact hy2.2.le)
            (by rw [max_eq_right hy1.2.le]; exact hlt.le) hlt.ne
          have heq' : h y1 = h y2 := heq
          rcases this with h1 | ⟨_, h1⟩
          · omega
          · exact absurd h1 (not_lt.2 hlt.le)
    have hle := Finset.le_sup (f := h) hx
    rw [Nat.card_Icc] at this
    omega
  calc A.card ≤ (A.filter (· < x) ∪ A.filter (x < ·)).card := Finset.card_le_card hsplit
    _ ≤ (A.filter (· < x)).card + (A.filter (x < ·)).card := Finset.card_union_le _ _
    _ ≤ _ := by omega

lemma tree_le {α : Type*} [LinearOrder α] (S : Finset α) (h : α → ℕ) (h' : ℕ) (x : α)
    (hx : x ∈ S) (ins : Bool) (hins : ins = true → ∀ y ∈ S, h x ≤ h y) :
    treeChargeCost S h h' x ins ≤ 3 * searchCost S h x := by
  have hsc : 1 ≤ searchCost S h x := by
    rw [searchCost_eq S h x hx]; omega
  unfold treeChargeCost
  cases ins
  · simp only [Bool.false_eq_true, if_false]
    have hc := anc_card S S h x hx (Finset.Subset.refl _) (fun w hw hn => absurd hw hn) (Or.inl hx)
    have h2 : ((treeAncestors S h x).filter fun y => h y < h' ∨ (h y = h' ∧ x < y)).card ≤
        (treeAncestors S h x).card := Finset.card_filter_le _ _
    omega
  · simp only [if_true]
    have hc := anc_card S (S.erase x) h x hx (Finset.erase_subset _ _)
      (fun w hw hn => by
        by_contra hne
        exact hn (Finset.mem_erase.2 ⟨hne, hw⟩))
      (Or.inr (fun y hy => hins rfl y (Finset.mem_of_mem_erase hy)))
    have h2 : (((treeAncestors (S.erase x) h x)).filter fun y => h y < h' ∨ (h y = h' ∧ x < y)).card ≤
        (treeAncestors (S.erase x) h x).card := Finset.card_filter_le _ _
    omega

lemma present_mem {α : Type*} [LinearOrder α] (σ : List α) (t : Fin σ.length) :
    σ.get t ∈ presentAt σ t := by
  unfold presentAt
  rw [List.mem_toFinset]
  have : t.1 < (σ.take (t.1 + 1)).length := by simp
  have := List.getElem_mem this
  simpa [List.getElem_take] using this

lemma treeCharge_le {K : ℕ} {α Ω : Type*} [LinearOrder α] (p : ℝ)
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (σ : List α) (t : Fin σ.length) (ω : Ω) :
    treeCharge p ξ σ t ω ≤ 3 * chargeCost p ξ σ t ω := by
  unfold treeCharge chargeCost
  apply tree_le _ _ _ _ (present_mem σ t)
  intro hins y _
  have h0 : opCount σ (σ.get t) t = 0 := by simpa using hins
  unfold heightAt
  rw [h0]
  simp only [height]
  exact QCommon.height_pos p ξ y ω _

lemma epoch_pos {α : Type*} [DecidableEq α] (σ : List α) (t : ℕ) : 1 ≤ (epochState σ t).2.2 := by
  induction t with
  | zero => simp [epochState]
  | succ n ih =>
    simp only [epochState]
    split_ifs <;> simp <;> omega

lemma reseedCount_zero {α : Type*} [DecidableEq α] (σ : List α) (t : ℕ) (y : α)
    (h0 : opCount σ y t = 0) : reseedCount σ t y = 0 := by
  have hc := epoch_pos σ t
  unfold reseedCount
  have h0' : y ∉ σ.take t := by
    unfold opCount at h0
    exact List.count_eq_zero.1 h0
  set s := t + 1 - (epochState σ t).2.2 with hs
  have hst : s ≤ t := by omega
  have h1 : y ∉ σ.take s := fun hy => h0' (by
    have e1 : (σ.take t).take s = σ.take s := by rw [List.take_take, min_eq_left hst]
    exact List.take_subset s (σ.take t) (by rw [e1]; exact hy))
  have h2 : ((σ.drop s).take (t - s)).count y = 0 := by
    rw [List.take_drop]
    have : y ∉ (σ.take (s + (t - s))).drop s := fun hy =>
      h0' (by
        have e : s + (t - s) = t := by omega
        rw [e] at hy
        exact (List.drop_sublist _ _).subset hy)
    exact List.count_eq_zero.2 this
  simp [h1, h2]

lemma treeReseeded_le {K : ℕ} {α Ω : Type*} [LinearOrder α] (p : ℝ)
    (ξ : (α × ℕ) × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (σ : List α) (t : Fin σ.length) (ω : Ω) :
    treeChargeCost (presentAt σ t) (fun y => rsHeight p ξ σ t y ω) (rsAfter p ξ σ t (σ.get t) ω)
        (σ.get t) (decide (opCount σ (σ.get t) t = 0)) ≤
      3 * searchCost (presentAt σ t) (fun y => rsHeight p ξ σ t y ω) (σ.get t) := by
  apply tree_le _ _ _ _ (present_mem σ t)
  intro hins y _
  have h0 : opCount σ (σ.get t) t = 0 := by simpa using hins
  unfold rsHeight
  rw [reseedCount_zero σ t _ h0]
  simp only [height]
  exact QCommon.height_pos p ξ _ ω _

lemma rebuild_le {K : ℕ} {α Ω : Type*} [LinearOrder α] (p : ℝ)
    (ξ : (α × ℕ) × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (σ : List α) (t : ℕ) (ω : Ω) :
    (if (epochState σ t).2.2 = 1 then (σ.take t).toFinset.card else 0) ≤ rebuildCost p ξ σ t ω := by
  unfold rebuildCost
  split_ifs
  · calc (σ.take t).toFinset.card = ∑ y ∈ (σ.take t).toFinset, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun y _ => by omega)
  · exact le_rfl

lemma sc_pos {α : Type*} [LinearOrder α] (S : Finset α) (h : α → ℕ) (x : α) (hx : x ∈ S) :
    1 ≤ searchCost S h x := by
  rw [searchCost_eq S h x hx]; omega

lemma sc_two {α : Type*} [LinearOrder α] (S : Finset α) (h : α → ℕ) (x : α) (hx : x ∈ S) :
    2 ≤ searchCost S h x := by
  rw [searchCost_eq S h x hx]
  have hle : h x ≤ S.sup h := Finset.le_sup (f := h) hx
  have : 1 ≤ horSteps S h x := by
    unfold horSteps
    refine le_trans ?_ (Finset.single_le_sum (f := fun ℓ => levelSteps S h x ℓ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.2 ⟨le_rfl, hle⟩))
    unfold levelSteps
    refine Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, le_rfl, le_rfl, ?_⟩⟩
    intro w _ h1 h2
    have : w = x := le_antisymm h2 h1
    rw [this]
  omega

lemma optwb_ge {α : Type*} [LinearOrder α] (B : ℕ) (hB : 1 ≤ B) (S : Finset α) (xs : List α)
    (hxs : ∀ x ∈ xs, x ∈ S) : xs.length ≤ OPTWB B S xs := by
  classical
  let h0 : ℕ → α → ℕ := fun _ y => (S.filter (· < y)).card + 1
  have hinj : ∀ y1 ∈ S, ∀ y2 ∈ S, y1 < y2 → h0 0 y1 < h0 0 y2 := by
    intro y1 hy1 y2 hy2 hlt
    show (S.filter (· < y1)).card + 1 < (S.filter (· < y2)).card + 1
    have : (S.filter (· < y1)).card < (S.filter (· < y2)).card := by
      apply Finset.card_lt_card
      refine ⟨fun z hz => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, hz.2.trans hlt⟩
      · have : y1 ∈ S.filter (· < y2) := Finset.mem_filter.2 ⟨hy1, hlt⟩
        have := hsub this
        simp at this
    omega
  have hweak : IsWeaklyBounded B S (h0 0) := by
    intro i
    have hsum : i ≤ ∑ j ∈ Finset.range (i + 1), B ^ j := by
      calc i ≤ ∑ j ∈ Finset.range i, 1 := by simp
        _ ≤ ∑ j ∈ Finset.range i, B ^ j :=
            Finset.sum_le_sum (fun j _ => Nat.one_le_pow _ _ hB)
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.le_succ i))
    refine le_trans ?_ hsum
    have hcard : (S.filter fun y => S.sup (h0 0) + 1 ≤ h0 0 y + i).card ≤
        (Finset.Icc (S.sup (h0 0) + 1 - i) (S.sup (h0 0))).card := by
      refine Finset.card_le_card_of_injOn (h0 0) ?_ ?_
      · intro y hy
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hy
        simp only [Finset.coe_Icc, Set.mem_Icc]
        exact ⟨by omega, Finset.le_sup (f := h0 0) hy.1⟩
      · intro y1 hy1 y2 hy2 heq
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hy1 hy2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := hinj y1 hy1.1 y2 hy2.1 hlt
          omega
        · have := hinj y2 hy2.1 y1 hy1.1 hlt
          omega
    refine hcard.trans ?_
    rw [Nat.card_Icc]; omega
  have hne : {c : ℕ | ∃ h : ℕ → α → ℕ,
      (∀ i, i ≤ xs.length → (∀ y ∈ S, 1 ≤ h i y) ∧ IsWeaklyBounded B S (h i)) ∧
      (∀ i : Fin xs.length, ∀ y ∈ S, h (i + 1) y ≠ h i y → y ∈ touched S (h i) (xs.get i)) ∧
      c = ∑ i : Fin xs.length,
        ((searchCost S (h i) (xs.get i) - 1) +
          ∑ y ∈ S, Int.natAbs ((h (i + 1) y : ℤ) - h i y))}.Nonempty := by
    refine ⟨_, h0, fun i _ => ⟨fun y _ => by simp [h0], hweak⟩, ?_, rfl⟩
    intro i y hy hne
    exact absurd rfl hne
  obtain ⟨h, hh1, hh2, hc⟩ := Nat.sInf_mem hne
  unfold OPTWB
  rw [hc]
  calc xs.length = ∑ i : Fin xs.length, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by
        have := sc_two S (h i) (xs.get i) (hxs _ (List.get_mem _ _))
        omega)

lemma treeTotal_le {K : ℕ} {α Ω : Type*} [LinearOrder α] (p : ℝ)
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (σ : List α) (ω : Ω) :
    treeTotalCost p ξ σ ω ≤ 3 * totalCost p ξ σ ω := by
  unfold treeTotalCost totalCost
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun t _ => treeCharge_le p ξ σ t ω)

lemma treeTotal_le_a {K : ℕ} {α Ω : Type*} [LinearOrder α] (p : ℝ)
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (σ : List α) (ω : Ω) :
    treeTotalCost p ξ σ ω ≤ 3 * costXa p ξ σ ω + 3 * σ.length := by
  unfold treeTotalCost costXa
  have h1 : ∀ t : Fin σ.length, treeCharge p ξ σ t ω ≤
      3 * (searchCost (presentAt σ t) (fun y => heightAt p ξ σ t y ω) (σ.get t) - 1) + 3 := by
    intro t
    have := treeCharge_le p ξ σ t ω
    have h2 := sc_pos (presentAt σ t) (fun y => heightAt p ξ σ t y ω) (σ.get t) (present_mem σ t)
    unfold chargeCost at this
    omega
  calc ∑ t : Fin σ.length, treeCharge p ξ σ t ω
      ≤ ∑ t : Fin σ.length, (3 * (searchCost (presentAt σ t) (fun y => heightAt p ξ σ t y ω)
          (σ.get t) - 1) + 3) := Finset.sum_le_sum (fun t _ => h1 t)
    _ = 3 * ∑ t : Fin σ.length, (searchCost (presentAt σ t) (fun y => heightAt p ξ σ t y ω)
          (σ.get t) - 1) + 3 * σ.length := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]; simp [mul_comm]
    _ ≤ _ := by omega

lemma treeRes_le {K : ℕ} {α Ω : Type*} [LinearOrder α] (p : ℝ)
    (ξ : (α × ℕ) × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (σ : List α) (ω : Ω) :
    treeReseededCost p ξ σ ω ≤ 3 * reseededCost p ξ σ ω := by
  unfold treeReseededCost reseededCost
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun t _ => ?_)
  have h1 := treeReseeded_le p ξ σ t ω
  have h2 := rebuild_le p ξ σ t ω
  omega

lemma treeRes_le_b {K : ℕ} {α Ω : Type*} [LinearOrder α] (p : ℝ)
    (ξ : (α × ℕ) × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (σ : List α) (ω : Ω) :
    treeReseededCost p ξ σ ω ≤ 3 * costXb p ξ σ ω + 3 * σ.length := by
  unfold treeReseededCost costXb
  have h1 : ∀ t : Fin σ.length,
      (treeChargeCost (presentAt σ t) (fun y => rsHeight p ξ σ t y ω) (rsAfter p ξ σ t (σ.get t) ω)
        (σ.get t) (decide (opCount σ (σ.get t) t = 0)) +
      if (epochState σ t).2.2 = 1 then (σ.take t).toFinset.card else 0) ≤
      3 * ((searchCost (presentAt σ t) (fun y => rsHeight p ξ σ t y ω) (σ.get t) - 1) +
        rebuildCost p ξ σ t ω + rsHeightChange p ξ σ t ω) + 3 := by
    intro t
    have h2 := treeReseeded_le p ξ σ t ω
    have h3 := rebuild_le p ξ σ t ω
    have h4 := sc_pos (presentAt σ t) (fun y => rsHeight p ξ σ t y ω) (σ.get t) (present_mem σ t)
    omega
  calc _ ≤ ∑ t : Fin σ.length, (3 * ((searchCost (presentAt σ t) (fun y => rsHeight p ξ σ t y ω)
        (σ.get t) - 1) + rebuildCost p ξ σ t ω + rsHeightChange p ξ σ t ω) + 3) :=
        Finset.sum_le_sum (fun t _ => h1 t)
    _ = 3 * ∑ t : Fin σ.length, ((searchCost (presentAt σ t) (fun y => rsHeight p ξ σ t y ω)
        (σ.get t) - 1) + rebuildCost p ξ σ t ω + rsHeightChange p ξ σ t ω) + 3 * σ.length := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]; simp [mul_comm]

lemma exp_help {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T c : Ω → ℕ) (N : ℕ) (hT : ∀ ω, T ω ≤ 3 * c ω + 3 * N) (X : ℝ≥0∞) (hN : (N : ℝ≥0∞) ≤ X)
    (C : ℝ) (hC : 0 ≤ C) (hc : ∫⁻ ω, (c ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal C * X) :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (3 * C + 3) * X := by
  calc ∫⁻ ω, (T ω : ℝ≥0∞) ∂P ≤ ∫⁻ ω, (3 * (c ω : ℝ≥0∞) + 3 * (N : ℝ≥0∞)) ∂P :=
        lintegral_mono (fun ω => by
          have := (Nat.cast_le (α := ℝ≥0∞)).2 (hT ω)
          simpa [Nat.cast_add, Nat.cast_mul] using this)
    _ = 3 * ∫⁻ ω, (c ω : ℝ≥0∞) ∂P + 3 * (N : ℝ≥0∞) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
          lintegral_const, measure_univ, mul_one]
    _ ≤ 3 * (ENNReal.ofReal C * X) + 3 * X := by gcongr
    _ = ENNReal.ofReal (3 * C + 3) * X := by
        rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul (by norm_num)]
        simp only [ENNReal.ofReal_ofNat]
        ring

lemma lint_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → ℕ) (m : ℕ) (hf : ∀ ω, m ≤ f ω) : (m : ℝ≥0∞) ≤ ∫⁻ ω, (f ω : ℝ≥0∞) ∂P := by
  calc (m : ℝ≥0∞) = ∫⁻ _ : Ω, (m : ℝ≥0∞) ∂P := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono (fun ω => (Nat.cast_le (α := ℝ≥0∞)).2 (hf ω))

lemma logb_ge_one (n m : ℕ) (h : 2 ≤ n) : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) + m) := by
  have : (2 : ℝ) ≤ (n : ℝ) + m := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) this
  rwa [Real.logb_self_eq_one (by norm_num)] at h1

lemma access_mem {α : Type*} {m : ℕ} (ins : List α) (v : Fin m → Fin ins.length) :
    ∀ x ∈ accessList ins v, x ∈ ins := by
  intro x hx
  unfold accessList at hx
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact List.get_mem _ _

lemma access_len {α : Type*} {m : ℕ} (ins : List α) (v : Fin m → Fin ins.length) :
    (accessList ins v).length = m := by
  simp [accessList]

end SkipListConc.Dev.S83

namespace SkipListConc.Supplement

open SkipListConc

theorem chk_theorem_8_3 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ K : ℕ, 1 ≤ K →
      ∃ C : ℝ, 0 < C ∧
        ∀ {α : Type} [LinearOrder α] (σ : List α) {Ω : Type} [MeasurableSpace Ω]
          (P : Measure Ω) (μJ : Measure (ℕ → Fin K)) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ),
          IsPromotionNoise p K μJ P ξ → ∀ t : Fin σ.length,
            (∀ u : ℝ, 0 ≤ u →
              P {ω | C * (chargeBench p σ t + u) < (treeCharge p ξ σ t ω : ℝ)} ≤
                ENNReal.ofReal (3 * Real.exp (-u))) ∧
            ∀ δ : ℝ, 0 < δ → δ < 1 →
              P {ω | C * (1 + Real.logb (1 / p)
                    (((t : ℕ) + 1 : ℝ) / ((opCount σ (σ.get t) t : ℝ) + 1)) + Real.log (1 / δ)) <
                  (treeCharge p ξ σ t ω : ℝ)} ≤ ENNReal.ofReal δ) ∧
    (∀ K : ℕ, 1 ≤ K →
      ∃ C : ℝ, 0 < C ∧
        ∀ {α : Type} [LinearOrder α] (σ : List α) {Ω : Type} [MeasurableSpace Ω]
          (P : Measure Ω) (μJ : Measure (ℕ → Fin K)) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ),
          IsPromotionNoise p K μJ P ξ → ∀ δ : ℝ, 0 < δ → δ < 1 →
            P {ω | C * (benchSum p σ * (1 + Real.log (1 / δ))) < (treeTotalCost p ξ σ ω : ℝ)} ≤
                ENNReal.ofReal δ ∧
              P {ω | C * (entropy p σ * (1 + Real.log (1 / δ))) < (treeTotalCost p ξ σ ω : ℝ)} ≤
                ENNReal.ofReal δ) ∧
    (∀ K : ℕ, 1 ≤ K →
      ∃ C : ℝ, 0 < C ∧
        ∀ {α : Type} [LinearOrder α] (σ : List α) {Ω : Type} [MeasurableSpace Ω]
          (P : Measure Ω) (μJ : Measure (ℕ → Fin K)) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ),
          IsPromotionNoise p K μJ P ξ → ∀ δ : ℝ, 0 < δ → δ < 1 →
            P {ω | C * (entropy p σ + (σ.length : ℝ) * Real.log (1 / δ)) <
                (treeTotalCost p ξ σ ω : ℝ)} ≤ ENNReal.ofReal δ) ∧
    (∀ K : ℕ, 1 ≤ K →
      (∃ C : ℝ, 0 < C ∧
        ∀ {α : Type} [LinearOrder α] (σ : List α) {Ω : Type} [MeasurableSpace Ω]
          (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
          (ξ : (α × ℕ) × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ),
          IsPromotionNoise p K μJ P ξ → ∀ δ : ℝ, 0 < δ → δ < 1 →
            P {ω | C * (entropy p σ + (σ.toFinset.card : ℝ) * Real.log (1 / δ)) <
                (treeReseededCost p ξ σ ω : ℝ)} ≤ ENNReal.ofReal δ) ∧
      ∀ κ : ℝ, 0 < κ → ∃ C' : ℝ, 0 < C' ∧
        ∀ {α : Type} [LinearOrder α] (σ : List α) {Ω : Type} [MeasurableSpace Ω]
          (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
          (ξ : (α × ℕ) × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ),
          IsPromotionNoise p K μJ P ξ → 2 ≤ σ.toFinset.card → (∀ x ∈ σ, 2 ≤ σ.count x) →
            P {ω | C' * entropy p σ < (treeReseededCost p ξ σ ω : ℝ)} ≤
              ENNReal.ofReal ((σ.toFinset.card : ℝ) ^ (-κ))) ∧
    (∃ C0 : ℝ, 0 < C0 ∧ ∀ K : ℕ, 1 ≤ K → ∀ B : ℕ, 2 ≤ B → ∃ C : ℝ, 0 < C ∧
      (∀ {α : Type} [LinearOrder α] (ins : List α), ins.Nodup → 2 ≤ ins.length →
        ∀ (m : ℕ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
        (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (X : Fin m → Ω → Fin ins.length),
        IsPromotionNoise p K μJ P ξ → IsStationarySource P X →
        IndepFun (fun ω i => X i ω) (fun ω k => ξ k ω) P →
          ∫⁻ ω, (treeTotalCost p ξ (ins ++ accessList ins (fun i => X i ω)) ω : ℝ≥0∞) ∂P ≤
              ENNReal.ofReal C * (∫⁻ ω, ((OPTWB B ins.toFinset (accessList ins (fun i => X i ω))) : ℝ≥0∞) ∂P +
                ENNReal.ofReal ((ins.length : ℝ) * Real.logb 2 ((ins.length : ℝ) + m))) ∧
          ∀ δ : ℝ, 0 < δ → δ < 1 → C0 * Real.logb 2 ((ins.length : ℝ) + m) ^ 2 * Real.log (1 / δ) ≤ m →
            P {ω | C * (1 + Real.log (1 / δ)) * (((OPTWB B ins.toFinset (accessList ins (fun i => X i ω))) : ℝ) + (ins.length : ℝ) * Real.logb 2 ((ins.length : ℝ) + m)) <
                (treeTotalCost p ξ (ins ++ accessList ins (fun i => X i ω)) ω : ℝ)} ≤ ENNReal.ofReal (4 * δ)) ∧
      (∀ {α : Type} [LinearOrder α] (ins : List α), ins.Nodup → 2 ≤ ins.length →
        ∀ (m : ℕ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
        (ξ : (α × ℕ) × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (Ph : ℕ) (X : Fin m → Ω → Fin ins.length),
        IsPromotionNoise p K μJ P ξ → IsPiecewiseStationarySource P X Ph →
        IndepFun (fun ω i => X i ω) (fun ω k => ξ k ω) P →
          ∫⁻ ω, (treeReseededCost p ξ (ins ++ accessList ins (fun i => X i ω)) ω : ℝ≥0∞) ∂P ≤
              ENNReal.ofReal C * (∫⁻ ω, ((OPTWB B ins.toFinset (accessList ins (fun i => X i ω))) : ℝ≥0∞) ∂P +
                ENNReal.ofReal ((ins.length : ℝ) * Real.logb 2 ((ins.length : ℝ) + m) +
                  m * Real.logb 2 (1 + (ins.length : ℝ) * Ph / m))) ∧
          ∀ δ : ℝ, 0 < δ → δ < 1 → C0 * Real.logb 2 ((ins.length : ℝ) + m) ^ 2 * Real.log (1 / δ) ≤ m →
            P {ω | C * (((OPTWB B ins.toFinset (accessList ins (fun i => X i ω))) : ℝ) + (ins.length : ℝ) * Real.logb 2 ((ins.length : ℝ) + m) +
                    m * Real.logb 2 (1 + (ins.length : ℝ) * Ph / m) + (ins.length : ℝ) * Real.log (1 / δ)) <
                (treeReseededCost p ξ (ins ++ accessList ins (fun i => X i ω)) ω : ℝ)} ≤ ENNReal.ofReal (3 * δ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨C, hC, hA⟩ := theorem_A p hp0 hp1 K hK
    refine ⟨3 * C, by positivity, ?_⟩
    intro α _ σ Ω _ P μJ ξ hξ t
    obtain ⟨h1, h2⟩ := hA σ P μJ ξ hξ t
    have hpt : ∀ ω, (treeCharge p ξ σ t ω : ℝ) ≤ 3 * (chargeCost p ξ σ t ω : ℝ) := fun ω => by
      exact_mod_cast Dev.S83.treeCharge_le p ξ σ t ω
    constructor
    · intro u hu
      refine le_trans (measure_mono ?_) (h1 u hu)
      intro ω hω
      have := hpt ω
      simp only [Set.mem_setOf_eq] at hω ⊢
      linarith
    · intro δ hδ0 hδ1
      refine le_trans (measure_mono ?_) (h2 δ hδ0 hδ1)
      intro ω hω
      have := hpt ω
      simp only [Set.mem_setOf_eq] at hω ⊢
      linarith
  · intro K hK
    obtain ⟨C, hC, hB⟩ := theorem_B p hp0 hp1 K hK
    refine ⟨3 * C, by positivity, ?_⟩
    intro α _ σ Ω _ P μJ ξ hξ δ hδ0 hδ1
    obtain ⟨h1, h2⟩ := hB σ P μJ ξ hξ δ hδ0 hδ1
    have hpt : ∀ ω, (treeTotalCost p ξ σ ω : ℝ) ≤ 3 * (totalCost p ξ σ ω : ℝ) := fun ω => by
      exact_mod_cast Dev.S83.treeTotal_le p ξ σ ω
    refine ⟨le_trans (measure_mono ?_) h1, le_trans (measure_mono ?_) h2⟩ <;>
    · intro ω hω
      have := hpt ω
      simp only [Set.mem_setOf_eq] at hω ⊢
      linarith
  · intro K hK
    obtain ⟨C, hC, hB⟩ := theorem_C p hp0 hp1 K hK
    refine ⟨3 * C, by positivity, ?_⟩
    intro α _ σ Ω _ P μJ ξ hξ δ hδ0 hδ1
    have h1 := hB σ P μJ ξ hξ δ hδ0 hδ1
    have hpt : ∀ ω, (treeTotalCost p ξ σ ω : ℝ) ≤ 3 * (totalCost p ξ σ ω : ℝ) := fun ω => by
      exact_mod_cast Dev.S83.treeTotal_le p ξ σ ω
    refine le_trans (measure_mono ?_) h1
    intro ω hω
    have := hpt ω
    simp only [Set.mem_setOf_eq] at hω ⊢
    linarith
  · intro K hK
    obtain ⟨⟨C, hC, hE1⟩, hE2⟩ := theorem_E p hp0 hp1 K hK
    refine ⟨⟨3 * C, by positivity, ?_⟩, ?_⟩
    · intro α _ σ Ω _ P μJ ξ hξ δ hδ0 hδ1
      have h1 := hE1 σ P μJ ξ hξ δ hδ0 hδ1
      have hpt : ∀ ω, (treeReseededCost p ξ σ ω : ℝ) ≤ 3 * (reseededCost p ξ σ ω : ℝ) := fun ω => by
        exact_mod_cast Dev.S83.treeRes_le p ξ σ ω
      refine le_trans (measure_mono ?_) h1
      intro ω hω
      have := hpt ω
      simp only [Set.mem_setOf_eq] at hω ⊢
      linarith
    · intro κ hκ
      obtain ⟨C', hC', hE2'⟩ := hE2 κ hκ
      refine ⟨3 * C', by positivity, ?_⟩
      intro α _ σ Ω _ P μJ ξ hξ h2 h3
      have h1 := hE2' σ P μJ ξ hξ h2 h3
      have hpt : ∀ ω, (treeReseededCost p ξ σ ω : ℝ) ≤ 3 * (reseededCost p ξ σ ω : ℝ) := fun ω => by
        exact_mod_cast Dev.S83.treeRes_le p ξ σ ω
      refine le_trans (measure_mono ?_) h1
      intro ω hω
      have := hpt ω
      simp only [Set.mem_setOf_eq] at hω ⊢
      linarith
  · obtain ⟨C0, hC0, hF⟩ := theorem_F p hp0 hp1
    refine ⟨C0, hC0, ?_⟩
    intro K hK B hB
    obtain ⟨C, hC, hFa, hFb⟩ := hF K hK B hB
    refine ⟨3 * C + 3, by positivity, ?_, ?_⟩
    · intro α _ ins hnd h2 m Ω _ P μJ ξ X hξ hX hind
      haveI := hξ.isProbabilityMeasure
      obtain ⟨hexp, hprob⟩ := hFa ins hnd h2 m P μJ ξ X hξ hX hind
      have hOPT : ∀ ω, m ≤ OPTWB B ins.toFinset (accessList ins (fun i => X i ω)) := fun ω => by
        have := Dev.S83.optwb_ge B (by omega) ins.toFinset (accessList ins (fun i => X i ω))
          (fun x hx => List.mem_toFinset.2 (Dev.S83.access_mem ins _ x hx))
        rwa [Dev.S83.access_len] at this
      have hL := Dev.S83.logb_ge_one ins.length m h2
      have hpt : ∀ ω, treeTotalCost p ξ (ins ++ accessList ins (fun i => X i ω)) ω ≤
          3 * costXa p ξ (ins ++ accessList ins (fun i => X i ω)) ω + 3 * (ins.length + m) := fun ω => by
        have := Dev.S83.treeTotal_le_a p ξ (ins ++ accessList ins (fun i => X i ω)) ω
        simpa [Dev.S83.access_len] using this
      refine ⟨?_, ?_⟩
      · refine Dev.S83.exp_help P _ _ (ins.length + m) hpt _ ?_ C hC.le hexp
        have h1 : (m : ℝ≥0∞) ≤ ∫⁻ ω, ((OPTWB B ins.toFinset (accessList ins (fun i => X i ω)) : ℕ) : ℝ≥0∞) ∂P :=
          Dev.S83.lint_ge P _ m hOPT
        have h3 : (ins.length : ℝ≥0∞) ≤ ENNReal.ofReal ((ins.length : ℝ) * Real.logb 2 ((ins.length : ℝ) + m)) := by
          rw [← ENNReal.ofReal_natCast]
          apply ENNReal.ofReal_le_ofReal
          nlinarith [(Nat.cast_nonneg ins.length : (0:ℝ) ≤ ins.length)]
        push_cast
        calc (ins.length : ℝ≥0∞) + m ≤ _ + _ := add_le_add h3 h1
          _ = _ := add_comm _ _
      · intro δ hδ0 hδ1 hm
        refine le_trans (measure_mono ?_) (hprob δ hδ0 hδ1 hm)
        intro ω hω
        have h1 := hpt ω
        have h2' := hOPT ω
        simp only [Set.mem_setOf_eq] at hω ⊢
        have hw : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
        set O : ℝ := ((OPTWB B ins.toFinset (accessList ins (fun i => X i ω)) : ℕ) : ℝ) with hO
        set Lg := Real.logb 2 ((ins.length : ℝ) + m) with hLg
        have hmO : (m : ℝ) ≤ O := by rw [hO]; exact_mod_cast h2'
        have hn : (ins.length : ℝ) ≤ (ins.length : ℝ) * Lg := by
          nlinarith [(Nat.cast_nonneg ins.length : (0:ℝ) ≤ ins.length)]
        have h1' : (treeTotalCost p ξ (ins ++ accessList ins (fun i => X i ω)) ω : ℝ) ≤
            3 * (costXa p ξ (ins ++ accessList ins (fun i => X i ω)) ω : ℝ) + 3 * ((ins.length : ℝ) + m) := by
          exact_mod_cast h1
        have hZ : 0 ≤ O + (ins.length : ℝ) * Lg := by
          have : (0:ℝ) ≤ O := by rw [hO]; exact Nat.cast_nonneg _
          nlinarith [(Nat.cast_nonneg ins.length : (0:ℝ) ≤ ins.length)]
        have hwZ : 0 ≤ Real.log (1 / δ) * (O + (ins.length : ℝ) * Lg) := mul_nonneg hw hZ
        nlinarith
    · intro α _ ins hnd h2 m Ω _ P μJ ξ Ph X hξ hX hind
      haveI := hξ.isProbabilityMeasure
      obtain ⟨hexp, hprob⟩ := hFb ins hnd h2 m P μJ ξ Ph X hξ hX hind
      have hOPT : ∀ ω, m ≤ OPTWB B ins.toFinset (accessList ins (fun i => X i ω)) := fun ω => by
        have := Dev.S83.optwb_ge B (by omega) ins.toFinset (accessList ins (fun i => X i ω))
          (fun x hx => List.mem_toFinset.2 (Dev.S83.access_mem ins _ x hx))
        rwa [Dev.S83.access_len] at this
      have hL := Dev.S83.logb_ge_one ins.length m h2
      have hL2 : 0 ≤ (m : ℝ) * Real.logb 2 (1 + (ins.length : ℝ) * Ph / m) := by
        apply mul_nonneg (Nat.cast_nonneg _)
        apply Real.logb_nonneg (by norm_num)
        have : 0 ≤ (ins.length : ℝ) * Ph / m := by positivity
        linarith
      have hpt : ∀ ω, treeReseededCost p ξ (ins ++ accessList ins (fun i => X i ω)) ω ≤
          3 * costXb p ξ (ins ++ accessList ins (fun i => X i ω)) ω + 3 * (ins.length + m) := fun ω => by
        have := Dev.S83.treeRes_le_b p ξ (ins ++ accessList ins (fun i => X i ω)) ω
        simpa [Dev.S83.access_len] using this
      refine ⟨?_, ?_⟩
      · refine Dev.S83.exp_help P _ _ (ins.length + m) hpt _ ?_ C hC.le hexp
        have h1 : (m : ℝ≥0∞) ≤ ∫⁻ ω, ((OPTWB B ins.toFinset (accessList ins (fun i => X i ω)) : ℕ) : ℝ≥0∞) ∂P :=
          Dev.S83.lint_ge P _ m hOPT
        have h3 : (ins.length : ℝ≥0∞) ≤ ENNReal.ofReal ((ins.length : ℝ) * Real.logb 2 ((ins.length : ℝ) + m) +
                  m * Real.logb 2 (1 + (ins.length : ℝ) * Ph / m)) := by
          rw [← ENNReal.ofReal_natCast]
          apply ENNReal.ofReal_le_ofReal
          nlinarith [(Nat.cast_nonneg ins.length : (0:ℝ) ≤ ins.length)]
        push_cast
        calc (ins.length : ℝ≥0∞) + m ≤ _ + _ := add_le_add h3 h1
          _ = _ := add_comm _ _
      · intro δ hδ0 hδ1 hm
        refine le_trans (measure_mono ?_) (hprob δ hδ0 hδ1 hm)
        intro ω hω
        have h1 := hpt ω
        have h2' := hOPT ω
        simp only [Set.mem_setOf_eq] at hω ⊢
        have hw : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
        set O : ℝ := ((OPTWB B ins.toFinset (accessList ins (fun i => X i ω)) : ℕ) : ℝ) with hO
        set Lg := Real.logb 2 ((ins.length : ℝ) + m) with hLg
        have hmO : (m : ℝ) ≤ O := by rw [hO]; exact_mod_cast h2'
        have hn : (ins.length : ℝ) ≤ (ins.length : ℝ) * Lg := by
          nlinarith [(Nat.cast_nonneg ins.length : (0:ℝ) ≤ ins.length)]
        have h1' : (treeReseededCost p ξ (ins ++ accessList ins (fun i => X i ω)) ω : ℝ) ≤
            3 * (costXb p ξ (ins ++ accessList ins (fun i => X i ω)) ω : ℝ) + 3 * ((ins.length : ℝ) + m) := by
          exact_mod_cast h1
        have hO0 : (0:ℝ) ≤ O := by rw [hO]; exact Nat.cast_nonneg _
        have hnw : 0 ≤ (ins.length : ℝ) * Real.log (1 / δ) :=
          mul_nonneg (Nat.cast_nonneg _) hw
        nlinarith

end SkipListConc.Supplement
end

theorem solution : type_of% @SkipListConc.Supplement.chk_theorem_8_3 := @SkipListConc.Supplement.chk_theorem_8_3
