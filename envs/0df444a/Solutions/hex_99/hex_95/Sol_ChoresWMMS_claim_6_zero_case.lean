-- Prove2me | solution 1 for ChoresWMMS.claim_6_zero_case
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:39:06.615137+00:00
-- url     : https://prove2.me/submissions/f7fc7800-d749-4773-86ab-e8a6548fc1a1

import Theorems.hex_9f.hex_88.Thm_ChoresWMMS_claim_6_proxy_total
import Theorems.hex_96.hex_88.Thm_ChoresWMMS_proxy_cost_antitone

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

namespace ChoresWMMS.C6Z

open Finset

variable {n m : ℕ}

theorem gw_pos (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r : ℕ) (h1 : 1 ≤ r)
    (hk : r ≤ numGroups I) : 0 < groupWeight I r := by
  unfold groupWeight
  rw [dif_pos ⟨h1, hk⟩]
  have hm := (weightValues I).orderEmbOfFin_mem rfl
    ⟨numGroups I - r, by simp only [numGroups] at *; omega⟩
  have key : ∀ x ∈ weightValues I, 0 < x := by
    intro x hx
    simp only [weightValues, mem_image] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact hv.1 a
  exact key _ hm

theorem pc_eq (I : Instance (Fin n) (Fin m)) (r h : ℕ) :
    proxyCost I r h =
      let S := (Icc r (numGroups I)).filter fun q =>
        (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ)
      if hS : S.Nonempty then groupWeight I (S.min' hS) else 0 := rfl

end ChoresWMMS.C6Z

open ChoresWMMS ChoresWMMS.C6Z ChoresWMMS.L1S Finset in
theorem solution {n m : ℕ} [NeZero n] (I : ChoresWMMS.Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I) (L : ℕ)
    (hL : threshold I r = L) (a : Fin n) (s : ℕ) (hs0 : proxyCost I r s = 0) :
    (∀ h : ℕ, s ≤ h → proxyCost I r h = 0) ∧
    proxySum I r 1 s = ∑ q ∈ Icc 1 (numGroups I), groupTotal I q ∧
    ∑ q ∈ Icc 1 (numGroups I), groupTotal I q = 1 ∧
    I.cost a (itemInterval 1 s) ≤ proxySum I r 1 s := by
  have hv : I.Valid := hI.1
  have h1 : ∀ h : ℕ, s ≤ h → proxyCost I r h = 0 :=
    fun h hsh => ((proxy_cost_antitone I hv r s h hr1 hsh).2.2) hs0
  -- `v*_r(e_s) = 0` forces `s > L_r + n_r + ⋯ + n_k`
  have hH : L + ∑ q ∈ Icc r (numGroups I), groupSize I q ≤ s := by
    by_contra hc
    push Not at hc
    set S := (Icc r (numGroups I)).filter fun q =>
        (s : ℝ) ≤ threshold I r + ∑ x ∈ Icc r q, (groupSize I x : ℝ) with hSdef
    have hk : numGroups I ∈ S := by
      rw [hSdef, mem_filter, mem_Icc, hL]
      refine ⟨⟨hrk, le_rfl⟩, ?_⟩
      have : ((L + ∑ q ∈ Icc r (numGroups I), groupSize I q : ℕ) : ℝ) ≥ s := by
        exact_mod_cast hc.le
      push_cast at this
      linarith
    have hS : S.Nonempty := ⟨_, hk⟩
    have e := pc_eq I r s
    rw [hs0] at e
    have hm := (show S ⊆ Icc r (numGroups I) from filter_subset _ _) (S.min'_mem hS)
    rw [mem_Icc] at hm
    have hpos := gw_pos I hv (S.min' hS) (by omega) hm.2
    simp only [] at e
    rw [dif_pos hS] at e
    linarith
  have h2 := claim_6_proxy_total I hv r hr1 hrk L hL s hH
  have h3 : ∑ q ∈ Icc 1 (numGroups I), groupTotal I q = 1 := by
    rw [← sum_w_groups I (numGroups I)]
    have : agentsInGroups I 1 (numGroups I + 1) = univ := by
      ext b
      simp only [agentsInGroups, mem_filter, mem_univ, true_and, iff_true]
      have := Grp.groupOf_le I b
      omega
    rw [this]
    exact hI.2.2.1
  refine ⟨h1, h2, h3, ?_⟩
  rw [h2, h3, ← hI.2.2.2.2.1 a]
  unfold Instance.cost
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro e _ _
  exact hv.2 a e
