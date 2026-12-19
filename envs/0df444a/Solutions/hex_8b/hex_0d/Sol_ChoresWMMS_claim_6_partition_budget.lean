-- Prove2me | solution 1 for ChoresWMMS.claim_6_partition_budget
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:52:55.883182+00:00
-- url     : https://prove2.me/submissions/bc08f997-f850-4515-81d5-abc7d797d7c3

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

namespace ChoresWMMS.L1S

open Finset

variable {n m : ℕ}

theorem sum_w_groups [NeZero n] (I : Instance (Fin n) (Fin m)) (p : ℕ) :
    ∑ a ∈ agentsInGroups I 1 (p + 1), I.w a = ∑ r ∈ Icc 1 p, groupTotal I r := by
  unfold agentsInGroups
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun a => 1 ≤ groupOf I a ∧ groupOf I a < p + 1))
    (t := Icc 1 p) (g := groupOf I)
    (fun a ha => by simp only [mem_filter, mem_univ, true_and, mem_Icc] at ha ⊢; omega)]
  apply Finset.sum_congr rfl
  intro j hj
  unfold groupTotal groupSize
  rw [Finset.filter_filter]
  have : (univ.filter fun a => (1 ≤ groupOf I a ∧ groupOf I a < p + 1) ∧ groupOf I a = j) =
      univ.filter fun a => groupOf I a = j := by
    ext a; simp only [mem_filter, mem_univ, true_and]
    simp only [mem_Icc] at hj
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨⟨by omega, by omega⟩, h⟩
  rw [this, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [mem_filter] at ha
  rw [Nat.cast_one, one_mul, ← ha.2, Grp.groupWeight_groupOf]

end ChoresWMMS.L1S

open ChoresWMMS ChoresWMMS.L1S Finset in
theorem solution {n m : ℕ} [NeZero n] (I : ChoresWMMS.Instance (Fin n) (Fin m)) (hv : I.Valid)
    (a : Fin n) (hW : WMMS I a = I.w a) (B : Fin m → Fin n) (hB : IsWMMSDefining I a B)
    (p : ℕ) :
    (∀ b, I.cost a (bundle B b) ≤ I.w b) ∧
    I.cost a (univ.filter fun e => B e ∈ agentsInGroups I 1 p) =
      ∑ b ∈ agentsInGroups I 1 p, I.cost a (bundle B b) ∧
    I.cost a (univ.filter fun e => B e ∈ agentsInGroups I 1 p) ≤
      ∑ q ∈ Ico 1 p, groupTotal I q := by
  have h1 : ∀ b, I.cost a (bundle B b) ≤ I.w b := by
    intro b
    have h := hB b
    rw [hW, div_self (hv.1 a).ne'] at h
    rwa [div_le_one (hv.1 b)] at h
  have h2 : I.cost a (univ.filter fun e => B e ∈ agentsInGroups I 1 p) =
      ∑ b ∈ agentsInGroups I 1 p, I.cost a (bundle B b) := by
    unfold Instance.cost bundle
    rw [← Finset.sum_fiberwise_of_maps_to (g := B) (t := agentsInGroups I 1 p)
      (fun e he => (mem_filter.1 he).2)]
    apply sum_congr rfl
    intro b hb
    apply sum_congr _ (fun _ _ => rfl)
    ext e
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hb, h⟩
  refine ⟨h1, h2, ?_⟩
  rw [h2]
  calc ∑ b ∈ agentsInGroups I 1 p, I.cost a (bundle B b)
      ≤ ∑ b ∈ agentsInGroups I 1 p, I.w b := sum_le_sum (fun b _ => h1 b)
    _ = ∑ q ∈ Ico 1 p, groupTotal I q := by
      rcases Nat.eq_zero_or_pos p with hp | hp
      · subst hp
        have : agentsInGroups I 1 0 = ∅ := by
          ext b; simp [agentsInGroups]
        rw [this]; simp
      · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        rw [sum_w_groups I p']
        rfl
