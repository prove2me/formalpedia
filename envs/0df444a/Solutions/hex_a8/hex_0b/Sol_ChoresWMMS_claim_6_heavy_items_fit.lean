-- Prove2me | solution 1 for ChoresWMMS.claim_6_heavy_items_fit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:56:02.108737+00:00
-- url     : https://prove2.me/submissions/de15873a-4bdc-4e5f-8ffc-2cdfd6c3e555

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.Grp

open Finset

/-- The rank of `orderEmbOfFin s i` in `s` is `i`. -/
theorem rank_orderEmb (s : Finset ℝ) (i : Fin s.card) :
    (s.filter (· < s.orderEmbOfFin rfl i)).card = i := by
  set f := s.orderEmbOfFin rfl
  have : s.filter (· < f i) = (univ.filter (fun j : Fin s.card => j < i)).image f := by
    ext u
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hu, hlt⟩
      have : u ∈ Set.range f := by rw [range_orderEmbOfFin]; exact hu
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, f.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨orderEmbOfFin_mem s rfl j, f.lt_iff_lt.mpr hj⟩
  rw [this, Finset.card_image_of_injective _ f.injective]
  have : (univ.filter (fun j : Fin s.card => j < i)) = Finset.Iio i := by ext j; simp
  rw [this, Fin.card_Iio]

theorem card_lt_add_card_gt (s : Finset ℝ) (x : ℝ) (hx : x ∈ s) :
    (s.filter (· < x)).card + (s.filter (x < ·)).card + 1 = s.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := s) (p := (· < x))
  have h2 : s.filter (fun u => ¬ u < x) = insert x (s.filter (x < ·)) := by
    ext u
    simp only [mem_filter, mem_insert, not_lt]
    constructor
    · rintro ⟨hu, hle⟩
      rcases eq_or_lt_of_le hle with h | h
      · left; exact h.symm
      · right; exact ⟨hu, h⟩
    · rintro (rfl | ⟨hu, h⟩)
      · exact ⟨hx, le_rfl⟩
      · exact ⟨hu, h.le⟩
  rw [h2, Finset.card_insert_of_notMem (by simp)] at h1
  omega

variable {n m : ℕ} [NeZero n]

theorem groupOf_le (I : Instance (Fin n) (Fin m)) (a : Fin n) :
    1 ≤ groupOf I a ∧ groupOf I a ≤ numGroups I := by
  unfold groupOf numGroups
  have hx : I.w a ∈ weightValues I := by unfold weightValues; simp
  have := card_lt_add_card_gt (weightValues I) (I.w a) hx
  constructor <;> omega

/-- The weight of an agent's group is her weight. -/
theorem groupWeight_groupOf (I : Instance (Fin n) (Fin m)) (a : Fin n) :
    groupWeight I (groupOf I a) = I.w a := by
  obtain ⟨h1, h2⟩ := groupOf_le I a
  unfold groupWeight
  rw [dif_pos ⟨h1, h2⟩]
  set s := weightValues I
  have hx : I.w a ∈ s := by simp [s, weightValues]
  obtain ⟨i, hi⟩ : ∃ i, s.orderEmbOfFin rfl i = I.w a := by
    have : I.w a ∈ Set.range (s.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hx
    exact this
  have hr := rank_orderEmb s i
  rw [hi] at hr
  have hc := card_lt_add_card_gt s (I.w a) hx
  rw [← hi]
  congr 1
  ext
  simp only [groupOf, numGroups] at *
  show s.card - (1 + (s.filter (fun u => I.w a < u)).card) = i.val
  omega

/-- Agents in a lower-indexed group have a strictly larger weight. -/
theorem w_lt_of_groupOf_lt (I : Instance (Fin n) (Fin m)) (a b : Fin n)
    (h : groupOf I a < groupOf I b) : I.w b < I.w a := by
  by_contra hle
  push Not at hle
  have : groupOf I b ≤ groupOf I a := by
    unfold groupOf
    have : (weightValues I).filter (fun u => I.w b < u) ⊆ (weightValues I).filter (fun u => I.w a < u) := by
      intro u hu; simp only [mem_filter] at hu ⊢; exact ⟨hu.1, lt_of_le_of_lt hle hu.2⟩
    have := Finset.card_le_card this
    omega
  omega


end ChoresWMMS.Grp

namespace ChoresWMMS.C6F

open Finset

variable {n m : ℕ}

theorem gw_anti (I : Instance (Fin n) (Fin m)) (p q : ℕ) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ numGroups I) : groupWeight I q ≤ groupWeight I p := by
  unfold groupWeight
  rw [dif_pos (⟨by omega, hq⟩ : 1 ≤ q ∧ q ≤ numGroups I),
    dif_pos (⟨hp, by omega⟩ : 1 ≤ p ∧ p ≤ numGroups I)]
  apply ((weightValues I).orderEmbOfFin rfl).monotone
  show numGroups I - q ≤ numGroups I - p
  omega

end ChoresWMMS.C6F

open ChoresWMMS ChoresWMMS.C6F Finset in
theorem solution {n m : ℕ} [NeZero n] (I : ChoresWMMS.Instance (Fin n) (Fin m)) (hv : I.Valid)
    (a : Fin n) (hW : WMMS I a = I.w a) (B : Fin m → Fin n) (hB : IsWMMSDefining I a B)
    (p : ℕ) (hp1 : 1 ≤ p) (hpk : p ≤ numGroups I) :
    (∀ e : Fin m, groupWeight I p < I.v a e → B e ∈ agentsInGroups I 1 p) ∧
    ∀ s : ℕ, (∀ e : Fin m, e.val + 1 ≤ s → groupWeight I p < I.v a e) →
      I.cost a (itemInterval 1 s) ≤
        I.cost a (univ.filter fun e => B e ∈ agentsInGroups I 1 p) := by
  have h1 : ∀ e : Fin m, groupWeight I p < I.v a e → B e ∈ agentsInGroups I 1 p := by
    intro e he
    -- the bundle of `B e` fits within its owner's weight
    have hb := hB (B e)
    rw [hW, div_self (hv.1 a).ne', div_le_one (hv.1 (B e))] at hb
    have hev : I.v a e ≤ I.cost a (bundle B (B e)) := by
      unfold Instance.cost
      apply single_le_sum (f := fun x => I.v a x) (fun x _ => hv.2 a x)
      simp [bundle]
    obtain ⟨g1, gk⟩ := Grp.groupOf_le I (B e)
    simp only [agentsInGroups, mem_filter, mem_univ, true_and]
    refine ⟨g1, ?_⟩
    by_contra hc
    push Not at hc
    have := gw_anti I p (groupOf I (B e)) hp1 hc gk
    rw [Grp.groupWeight_groupOf] at this
    linarith
  refine ⟨h1, fun s hs => ?_⟩
  unfold Instance.cost
  apply sum_le_sum_of_subset_of_nonneg
  · intro e he
    unfold itemInterval at he
    rw [mem_filter] at he
    rw [mem_filter]
    exact ⟨mem_univ _, h1 e (hs e he.2.2)⟩
  · intro e _ _
    exact hv.2 a e
