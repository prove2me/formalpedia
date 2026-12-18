-- Prove2me | solution 1 for BeyondLowerQuota.theorem_5_adams_av_juq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:46:22.445012+00:00
-- url     : https://prove2.me/submissions/7372e503-bc19-464f-8b8d-017cf87c01d4

import Mathlib
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
import Definitions.hex_49.hex_38.Def_BeyondLowerQuota_Apportionment
import Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms
open BeyondLowerQuota
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace BLQ_LEFT
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
theorem mem_iff_eq (E : Election V C) (hE : E.IsApportionment) {c : C} {i l : V}
    (hc : c ∈ E.A i) : c ∈ E.A l ↔ E.A l = E.A i := by
  constructor
  · intro h
    rcases hE.1 l i with h1 | h1
    · exact h1
    · exact (Finset.disjoint_left.1 h1 h hc).elim
  · intro h; rw [h]; exact hc
theorem supporters_eq_party (E : Election V C) (hE : E.IsApportionment) {c : C} {i : V}
    (hc : c ∈ E.A i) : E.supporters c = E.party i := by
  ext l
  simp [Election.supporters, Election.party, mem_iff_eq E hE hc]
theorem sat_congr (E : Election V C) (W : Finset C) {l i : V} (h : E.A l = E.A i) :
    E.sat W l = E.sat W i := by
  simp [Election.sat, h]
theorem mem_party_self (E : Election V C) (i : V) : i ∈ E.party i := by
  simp [Election.party]
theorem party_card_pos (E : Election V C) (i : V) : 0 < (E.party i).card :=
  Finset.card_pos.2 ⟨i, mem_party_self E i⟩
theorem card_pos_V (E : Election V C) (i : V) : 0 < Fintype.card V :=
  Fintype.card_pos_iff.2 ⟨i⟩
theorem sat_swap (E : Election V C) (W : Finset C) {c d : C} (hc : c ∈ W) (hd : d ∉ W)
    (l : V) :
    E.sat ((insert d W).erase c) l + (if c ∈ E.A l then 1 else 0) =
      E.sat W l + (if d ∈ E.A l then 1 else 0) := by
  have hcd : c ≠ d := fun h => hd (h ▸ hc)
  unfold Election.sat
  rw [Finset.erase_insert_of_ne hcd.symm]
  have hd' : d ∉ E.A l ∩ W.erase c := by
    intro h; exact hd (Finset.mem_of_mem_erase (Finset.mem_inter.1 h).2)
  by_cases hdA : d ∈ E.A l
  · rw [Finset.inter_insert_of_mem hdA, Finset.card_insert_of_notMem hd', if_pos hdA,
      Finset.inter_erase]
    by_cases hcA : c ∈ E.A l
    · rw [if_pos hcA, Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨hcA, hc⟩)]
      have : 0 < (E.A l ∩ W).card := Finset.card_pos.2 ⟨c, Finset.mem_inter.2 ⟨hcA, hc⟩⟩
      omega
    · rw [if_neg hcA, Finset.erase_eq_of_notMem (fun h => hcA (Finset.mem_inter.1 h).1)]
  · rw [Finset.inter_insert_of_notMem hdA, if_neg hdA, Finset.inter_erase]
    by_cases hcA : c ∈ E.A l
    · rw [if_pos hcA, Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨hcA, hc⟩)]
      have : 0 < (E.A l ∩ W).card := Finset.card_pos.2 ⟨c, Finset.mem_inter.2 ⟨hcA, hc⟩⟩
      omega
    · rw [if_neg hcA, Finset.erase_eq_of_notMem (fun h => hcA (Finset.mem_inter.1 h).1)]
theorem card_swap (W : Finset C) {c d : C} (hc : c ∈ W) (hd : d ∉ W) :
    ((insert d W).erase c).card = W.card := by
  rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hc), Finset.card_insert_of_notMem hd]
  rfl
theorem weightScore_succ (w : ℕ → ℝ) (t : ℕ) :
    weightScore w (t + 1) = weightScore w t + w (t + 1) := by
  unfold weightScore
  rw [Finset.sum_Icc_succ_top (by omega)]
theorem score_swap (E : Election V C) (hE : E.IsApportionment) (w : ℕ → ℝ) (W : Finset C)
    {c d : C} {i j : V} (hc : c ∈ W) (hd : d ∉ W) (hci : c ∈ E.A i) (hdj : d ∈ E.A j)
    (hij : E.A i ≠ E.A j) (hpos : 1 ≤ E.sat W i) :
    E.thieleScore w ((insert d W).erase c) - E.thieleScore w W =
      ((E.party j).card : ℝ) * w (E.sat W j + 1) - ((E.party i).card : ℝ) * w (E.sat W i) := by
  have key : ∀ l, weightScore w (E.sat ((insert d W).erase c) l) - weightScore w (E.sat W l) =
      (if E.A l = E.A j then w (E.sat W j + 1) else 0) -
        (if E.A l = E.A i then w (E.sat W i) else 0) := by
    intro l
    have h := sat_swap E W hc hd l
    simp only [mem_iff_eq E hE hci, mem_iff_eq E hE hdj] at h
    by_cases h1 : E.A l = E.A i
    · have h2 : ¬ E.A l = E.A j := fun h2 => hij (h1 ▸ h2)
      rw [if_pos h1, if_neg h2] at h ⊢
      have hs : E.sat W l = E.sat W i := sat_congr E W h1
      obtain ⟨t, ht⟩ : ∃ t, E.sat W i = t + 1 := ⟨E.sat W i - 1, by omega⟩
      have : E.sat ((insert d W).erase c) l = t := by omega
      rw [this, hs, ht, weightScore_succ]; ring
    · by_cases h2 : E.A l = E.A j
      · rw [if_neg h1, if_pos h2] at h ⊢
        have hs : E.sat W l = E.sat W j := sat_congr E W h2
        have : E.sat ((insert d W).erase c) l = E.sat W j + 1 := by omega
        rw [this, hs, weightScore_succ]; ring
      · rw [if_neg h1, if_neg h2] at h ⊢
        have : E.sat ((insert d W).erase c) l = E.sat W l := by omega
        rw [this]; ring
  unfold Election.thieleScore
  rw [← Finset.sum_sub_distrib]
  simp only [key]
  rw [Finset.sum_sub_distrib]
  simp [Finset.sum_ite, Election.party]
theorem sum_sat_div (E : Election V C) (hE : E.IsApportionment) (W : Finset C) :
    ∑ i, (E.sat W i : ℝ) / (E.party i).card = W.card := by
  have h1 : ∀ i, (E.sat W i : ℝ) / (E.party i).card =
      ∑ c ∈ W, if c ∈ E.A i then 1 / ((E.supporters c).card : ℝ) else 0 := by
    intro i
    have : (E.sat W i : ℝ) = ∑ c ∈ W, if c ∈ E.A i then (1 : ℝ) else 0 := by
      unfold Election.sat
      rw [Finset.sum_boole, Finset.inter_comm, ← Finset.filter_mem_eq_inter]
    rw [this, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · rw [supporters_eq_party E hE hc]
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ c ∈ W, (∑ i, if c ∈ E.A i then 1 / ((E.supporters c).card : ℝ) else 0) = 1 := by
    intro c _
    rw [← Finset.sum_filter]
    have : (Finset.univ.filter fun i => c ∈ E.A i) = E.supporters c := rfl
    rw [this, Finset.sum_const, nsmul_eq_mul]
    have hpos : 0 < (E.supporters c).card := by
      obtain ⟨i, hi⟩ := E.supported c
      exact Finset.card_pos.2 ⟨i, by simp [Election.supporters, hi]⟩
    field_simp
  rw [Finset.sum_congr rfl h2]
  simp
theorem sum_quota_div (E : Election V C) (i0 : V) :
    ∑ i, E.quota (E.party i) / (E.party i).card = E.k := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast card_pos_V E i0
  have : ∀ i, E.quota (E.party i) / (E.party i).card = (E.k : ℝ) / Fintype.card V := by
    intro i
    have hp : (0 : ℝ) < (E.party i).card := by exact_mod_cast party_card_pos E i
    unfold Election.quota
    field_simp
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
theorem exists_below (E : Election V C) (hE : E.IsApportionment) (W : Finset C)
    (hW : W.card ≤ E.k) (i0 : V) (h0 : E.quota (E.party i0) < E.sat W i0) :
    ∃ j, (E.sat W j : ℝ) < E.quota (E.party j) := by
  by_contra hcon
  push Not at hcon
  have hs := sum_sat_div E hE W
  have hq := sum_quota_div E i0
  have hsum : ∑ i, ((E.sat W i : ℝ) - E.quota (E.party i)) / (E.party i).card =
      (W.card : ℝ) - E.k := by
    simp only [sub_div, Finset.sum_sub_distrib, hs, hq]
  have hnn : ∀ i ∈ Finset.univ,
      0 ≤ ((E.sat W i : ℝ) - E.quota (E.party i)) / (E.party i).card := by
    intro i _
    exact div_nonneg (by linarith [hcon i]) (by positivity)
  have hle := Finset.single_le_sum hnn (Finset.mem_univ i0)
  have hp : (0 : ℝ) < (E.party i0).card := by exact_mod_cast party_card_pos E i0
  have hpos : 0 < ((E.sat W i0 : ℝ) - E.quota (E.party i0)) / (E.party i0).card :=
    div_pos (by linarith) hp
  have : (W.card : ℝ) ≤ E.k := by exact_mod_cast hW
  linarith
theorem quota_le_k (E : Election V C) (i : V) : E.quota (E.party i) ≤ E.k := by
  unfold Election.quota
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast card_pos_V E i
  rw [div_le_iff₀ hn]
  have : ((E.party i).card : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Finset.card_le_univ _
  have hk : (0 : ℝ) ≤ E.k := by positivity
  nlinarith
theorem quota_pos (E : Election V C) (i : V) : 0 < E.quota (E.party i) := by
  unfold Election.quota
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast card_pos_V E i
  have hp : (0 : ℝ) < (E.party i).card := by exact_mod_cast party_card_pos E i
  have hk : (1 : ℝ) ≤ E.k := by exact_mod_cast E.one_le_k
  positivity
theorem exists_not_mem (E : Election V C) (hE : E.IsApportionment) (W : Finset C) (j : V)
    (h : E.sat W j < E.k) : ∃ d ∈ E.A j, d ∉ W := by
  by_contra hcon
  push Not at hcon
  have : E.A j ∩ W = E.A j := Finset.inter_eq_left.2 hcon
  unfold Election.sat at h
  rw [this, hE.2 j] at h
  exact lt_irrefl _ h
theorem exists_mem (E : Election V C) (W : Finset C) (i : V) (h : 1 ≤ E.sat W i) :
    ∃ c ∈ E.A i, c ∈ W := by
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 < (E.A i ∩ W).card from h)
  exact ⟨c, (Finset.mem_inter.1 hc).1, (Finset.mem_inter.1 hc).2⟩
theorem adamsAV_upper (E : Election V C) (hE : E.IsApportionment) (W : Finset C)
    (hW : W ∈ E.adamsAV) : E.AppUpperQuota W := by
  have hW1 : W ∈ E.thieleStage adamsAVSeq 1 := hW 0 (by decide)
  have hW2 : W ∈ E.thieleStage adamsAVSeq 2 := hW 1 (by decide)
  simp only [Election.thieleStage, argmaxOn, Set.mem_ofPred_eq, Election.sizeKCommittees] at hW1 hW2
  have hcc : adamsAVSeq 0 = ccWeight := by simp [adamsAVSeq]
  have had : adamsAVSeq 1 = adamsSecondWeight := by simp [adamsAVSeq]
  rw [hcc] at hW1 hW2
  rw [had] at hW2
  intro i0
  by_contra hcon
  push Not at hcon
  set q0 := E.quota (E.party i0) with hq0
  have hq0pos : 0 < q0 := quota_pos E i0
  have hceil1 : (1 : ℤ) ≤ ⌈q0⌉ := Int.one_le_ceil_iff.2 hq0pos
  have ha0 : 2 ≤ E.sat W i0 := by omega
  have hceilq : q0 ≤ (⌈q0⌉ : ℝ) := Int.le_ceil q0
  have hcr : ((⌈q0⌉ : ℤ) : ℝ) + 1 ≤ (E.sat W i0 : ℝ) := by exact_mod_cast hcon
  have hgt : q0 < E.sat W i0 := by linarith
  obtain ⟨j, hj⟩ := exists_below E hE W (le_of_eq hW1.1) i0 hgt
  have hij : E.A i0 ≠ E.A j := by
    intro h
    have := sat_congr E W h.symm
    rw [this] at hj
    have : E.party j = E.party i0 := by simp [Election.party, h]
    rw [this] at hj
    linarith
  obtain ⟨c, hcA, hcW⟩ := exists_mem E W i0 (by omega)
  have hjk : E.sat W j < E.k := by
    have := quota_le_k E j
    have : (E.sat W j : ℝ) < E.k := by linarith
    exact_mod_cast this
  obtain ⟨d, hdA, hdW⟩ := exists_not_mem E hE W j hjk
  set W' := (insert d W).erase c with hW'
  have hW'card : W'.card = E.k := by rw [hW', card_swap W hcW hdW]; exact hW1.1
  have hs1 := score_swap E hE ccWeight W hcW hdW hcA hdA hij (by omega)
  have hs2 := score_swap E hE adamsSecondWeight W hcW hdW hcA hdA hij (by omega)
  rw [← hW'] at hs1 hs2
  have hcc0 : ccWeight (E.sat W i0) = 0 := by
    simp [ccWeight]; omega
  rw [hcc0] at hs1
  have hPj : (0 : ℝ) < (E.party j).card := by exact_mod_cast party_card_pos E j
  by_cases haj : E.sat W j = 0
  · have : ccWeight (E.sat W j + 1) = 1 := by simp [ccWeight, haj]
    rw [this] at hs1
    have := hW1.2 W' hW'card
    linarith
  · have hccj : ccWeight (E.sat W j + 1) = 0 := by simp [ccWeight]; omega
    rw [hccj] at hs1
    have hW'1 : W' ∈ argmaxOn {W | W.card = E.k} (E.thieleScore ccWeight) := by
      refine ⟨hW'card, fun W'' hW'' => ?_⟩
      have := hW1.2 W'' hW''
      linarith
    have := hW2.2 W' hW'1
    have hsj : adamsSecondWeight (E.sat W j + 1) = 1 / (E.sat W j : ℝ) := by
      simp only [adamsSecondWeight]
      rw [if_neg (by omega)]
      push_cast; ring_nf
    have hsi : adamsSecondWeight (E.sat W i0) = 1 / ((E.sat W i0 : ℝ) - 1) := by
      simp only [adamsSecondWeight]
      rw [if_neg (by omega)]
    rw [hsj, hsi] at hs2
    have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast card_pos_V E i0
    have hk : (1 : ℝ) ≤ E.k := by exact_mod_cast E.one_le_k
    have haj1 : (1 : ℝ) ≤ E.sat W j := by
      have : 1 ≤ E.sat W j := Nat.one_le_iff_ne_zero.2 haj
      exact_mod_cast this
    have ha02 : (2 : ℝ) ≤ E.sat W i0 := by exact_mod_cast ha0
    have hI : (E.sat W j : ℝ) * Fintype.card V < E.k * (E.party j).card := by
      have := hj; unfold Election.quota at this
      rwa [lt_div_iff₀ hn] at this
    have hII : (E.k : ℝ) * (E.party i0).card ≤ Fintype.card V * ((E.sat W i0 : ℝ) - 1) := by
      have h1 : q0 ≤ (E.sat W i0 : ℝ) - 1 := by linarith
      rw [hq0] at h1; unfold Election.quota at h1
      rw [div_le_iff₀ hn] at h1
      linarith
    have hPi : (0 : ℝ) < (E.party i0).card := by exact_mod_cast party_card_pos E i0
    have key : ((E.party i0).card : ℝ) * E.sat W j < (E.party j).card * ((E.sat W i0 : ℝ) - 1) := by
      have e1 : (E.k : ℝ) * ((E.party i0).card * E.sat W j) ≤
          Fintype.card V * ((E.sat W i0 : ℝ) - 1) * E.sat W j := by
        nlinarith
      have e2 : (Fintype.card V : ℝ) * ((E.sat W i0 : ℝ) - 1) * E.sat W j <
          E.k * ((E.party j).card * ((E.sat W i0 : ℝ) - 1)) := by
        have hpos : (0 : ℝ) < (E.sat W i0 : ℝ) - 1 := by linarith
        nlinarith
      have : (E.k : ℝ) * ((E.party i0).card * E.sat W j) <
          E.k * ((E.party j).card * ((E.sat W i0 : ℝ) - 1)) := lt_of_le_of_lt e1 e2
      exact lt_of_mul_lt_mul_left this (by linarith)
    have hpos : 0 < ((E.party j).card : ℝ) * (1 / (E.sat W j : ℝ)) -
        ((E.party i0).card : ℝ) * (1 / ((E.sat W i0 : ℝ) - 1)) := by
      rw [sub_pos, mul_one_div, mul_one_div, div_lt_div_iff₀ (by linarith) (by linarith)]
      linarith
    linarith
theorem abs_minus_iff (q a : ℝ) : |q - (a - 1)| < |q - a| ↔ (1 / 2 : ℝ) < a - q := by
  rw [← sq_lt_sq]
  constructor <;> intro h <;> nlinarith
theorem abs_plus_iff (q a : ℝ) : |q - (a + 1)| < |q - a| ↔ (1 / 2 : ℝ) < q - a := by
  rw [← sq_lt_sq]
  constructor <;> intro h <;> nlinarith
theorem slav_near (E : Election V C) (hE : E.IsApportionment) (W : Finset C)
    (hW : W ∈ E.slav) : E.AppNearQuota W := by
  have hW1 : W ∈ E.thieleStage (fun _ => slavWeight) 1 := hW 0 (by decide)
  simp only [Election.thieleStage, argmaxOn, Set.mem_ofPred_eq, Election.sizeKCommittees] at hW1
  rintro ⟨i, j, hi, hj⟩
  rw [abs_minus_iff] at hi
  rw [abs_plus_iff] at hj
  have hij : E.A i ≠ E.A j := by
    intro h
    have h1 := sat_congr E W h.symm
    have h2 : E.party j = E.party i := by simp [Election.party, h]
    rw [h1, h2] at hj
    linarith
  have hqi := quota_pos E i
  have hai : 1 ≤ E.sat W i := by
    have : (0 : ℝ) < E.sat W i := by linarith
    exact_mod_cast this
  obtain ⟨c, hcA, hcW⟩ := exists_mem E W i hai
  have hjk : E.sat W j < E.k := by
    have := quota_le_k E j
    have : (E.sat W j : ℝ) < E.k := by linarith
    exact_mod_cast this
  obtain ⟨d, hdA, hdW⟩ := exists_not_mem E hE W j hjk
  have hW'card : ((insert d W).erase c).card = E.k := by rw [card_swap W hcW hdW]; exact hW1.1
  have hs := score_swap E hE slavWeight W hcW hdW hcA hdA hij hai
  have hle := hW1.2 _ hW'card
  have hsj : slavWeight (E.sat W j + 1) = 1 / (2 * (E.sat W j : ℝ) + 1) := by
    simp only [slavWeight]; push_cast; ring_nf
  have hsi : slavWeight (E.sat W i) = 1 / (2 * (E.sat W i : ℝ) - 1) := rfl
  rw [hsj, hsi] at hs
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast card_pos_V E i
  have hk : (1 : ℝ) ≤ E.k := by exact_mod_cast E.one_le_k
  have hai1 : (1 : ℝ) ≤ E.sat W i := by exact_mod_cast hai
  have haj0 : (0 : ℝ) ≤ E.sat W j := by positivity
  have hPi : (0 : ℝ) < (E.party i).card := by exact_mod_cast party_card_pos E i
  have hPj : (0 : ℝ) < (E.party j).card := by exact_mod_cast party_card_pos E j
  have hI : Fintype.card V * (2 * (E.sat W j : ℝ) + 1) < 2 * E.k * (E.party j).card := by
    have : (E.sat W j : ℝ) + 1 / 2 < E.quota (E.party j) := by linarith
    unfold Election.quota at this
    rw [lt_div_iff₀ hn] at this
    linarith
  have hII : 2 * E.k * (E.party i).card < Fintype.card V * (2 * (E.sat W i : ℝ) - 1) := by
    have : E.quota (E.party i) < (E.sat W i : ℝ) - 1 / 2 := by linarith
    unfold Election.quota at this
    rw [div_lt_iff₀ hn] at this
    linarith
  have key : ((E.party i).card : ℝ) * (2 * (E.sat W j : ℝ) + 1) <
      (E.party j).card * (2 * (E.sat W i : ℝ) - 1) := by
    have hA : (0 : ℝ) < 2 * (E.sat W j : ℝ) + 1 := by linarith
    have hB : (0 : ℝ) < 2 * (E.sat W i : ℝ) - 1 := by linarith
    have e1 : 2 * (E.k : ℝ) * ((E.party i).card * (2 * (E.sat W j : ℝ) + 1)) <
        Fintype.card V * (2 * (E.sat W i : ℝ) - 1) * (2 * (E.sat W j : ℝ) + 1) := by nlinarith
    have e2 : (Fintype.card V : ℝ) * (2 * (E.sat W i : ℝ) - 1) * (2 * (E.sat W j : ℝ) + 1) <
        2 * E.k * ((E.party j).card * (2 * (E.sat W i : ℝ) - 1)) := by nlinarith
    exact lt_of_mul_lt_mul_left (lt_trans e1 e2) (by linarith)
  have hpos : 0 < ((E.party j).card : ℝ) * (1 / (2 * (E.sat W j : ℝ) + 1)) -
      ((E.party i).card : ℝ) * (1 / (2 * (E.sat W i : ℝ) - 1)) := by
    rw [sub_pos, mul_one_div, mul_one_div, div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  linarith
end BLQ_LEFT
namespace BLQ_LEFT
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
theorem quota_mono (E : Election V C) {N M : Finset V} (h : N ⊆ M) : E.quota N ≤ E.quota M := by
  unfold Election.quota
  have : (N.card : ℝ) ≤ M.card := by exact_mod_cast Finset.card_le_card h
  have hk : (0 : ℝ) ≤ E.k := by positivity
  have hn : (0 : ℝ) ≤ Fintype.card V := by positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hk) hn
theorem exists_voter (E : Election V C) (c : C) : ∃ i, c ∈ E.A i := E.supported c
theorem obs11 (E : Election V C) (W : Finset C) :
    E.AppNearQuota W ↔
      ¬ ∃ i j : V, (1 / 2 : ℝ) < (E.sat W i : ℝ) - E.quota (E.party i) ∧
        (1 / 2 : ℝ) < E.quota (E.party j) - (E.sat W j : ℝ) := by
  unfold Election.AppNearQuota
  simp only [abs_minus_iff, abs_plus_iff]
theorem prop12 (E : Election V C) (hE : E.IsApportionment) (W : Finset C) :
    E.JNQ W ↔ E.AppNearQuota W := by
  rw [obs11]
  constructor
  · rintro hJ ⟨i, j, hi, hj⟩
    have hij : E.A i ≠ E.A j := by
      intro h
      have h1 := sat_congr E W h.symm
      have h2 : E.party j = E.party i := by simp [Election.party, h]
      rw [h1, h2] at hj
      linarith
    have hqi := quota_pos E i
    have hai : 1 ≤ E.sat W i := by
      have : (0 : ℝ) < E.sat W i := by linarith
      exact_mod_cast this
    obtain ⟨c, hcA, hcW⟩ := exists_mem E W i hai
    have hjk : E.sat W j < E.k := by
      have := quota_le_k E j
      have : (E.sat W j : ℝ) < E.k := by linarith
      exact_mod_cast this
    obtain ⟨d, hdA, hdW⟩ := exists_not_mem E hE W j hjk
    apply hJ c d (E.party j)
    refine ⟨hcW, hdW, ?_, ⟨j, mem_party_self E j⟩, ?_, ?_⟩
    · rw [supporters_eq_party E hE hdA]
    · intro l hl
      rw [supporters_eq_party E hE hcA] at hl
      have hl' : E.A l = E.A i := by simpa [Election.party] using hl
      have hdl : d ∉ E.A l := by
        rw [mem_iff_eq E hE hdA, hl']; exact hij
      rw [if_pos hdl, sat_congr E W hl', Election.candQuota, supporters_eq_party E hE hcA]
      linarith
    · intro l hl
      have hl' : E.A l = E.A j := by simpa [Election.party] using hl
      have hcl : c ∉ E.A l := by
        rw [mem_iff_eq E hE hcA, hl']; exact fun h => hij h.symm
      rw [if_pos hcl, sat_congr E W hl']
      linarith
  · intro hN c d N' hw
    obtain ⟨hcW, hdW, hN'd, ⟨l0, hl0⟩, h1, h2⟩ := hw
    obtain ⟨i, hci⟩ := exists_voter E c
    have hdl0 : d ∈ E.A l0 := by
      have := hN'd hl0; simpa [Election.supporters] using this
    have hsc := supporters_eq_party E hE hci
    have hsd := supporters_eq_party E hE hdl0
    by_cases hij : E.A i = E.A l0
    · 
      have hl0c : l0 ∈ E.supporters c := by
        rw [hsc]; simp [Election.party, hij]
      have e1 := h1 l0 hl0c
      have e2 := h2 l0 hl0
      have hdin : ¬ d ∉ E.A l0 := fun h => h hdl0
      have hcin : ¬ c ∉ E.A l0 := by
        intro h; exact h (by rw [mem_iff_eq E hE hci]; exact hij.symm)
      rw [if_neg hdin] at e1
      rw [if_neg hcin] at e2
      have hq : E.quota N' ≤ E.candQuota c := by
        unfold Election.candQuota
        rw [hsc]
        have : E.party i = E.party l0 := by simp [Election.party, hij]
        rw [this, ← hsd]
        exact quota_mono E hN'd
      linarith
    · apply hN
      refine ⟨i, l0, ?_, ?_⟩
      · have hii : i ∈ E.supporters c := by simp [Election.supporters, hci]
        have e1 := h1 i hii
        have hdi : d ∉ E.A i := by
          rw [mem_iff_eq E hE hdl0]; exact hij
        rw [if_pos hdi, Election.candQuota, hsc] at e1
        linarith
      · have e2 := h2 l0 hl0
        have hcl : c ∉ E.A l0 := by
          rw [mem_iff_eq E hE hci]; exact fun h => hij h.symm
        rw [if_pos hcl] at e2
        have hq : E.quota N' ≤ E.quota (E.party l0) := by
          rw [← hsd]; exact quota_mono E hN'd
        linarith
theorem prop3 (E : Election V C) (hE : E.IsApportionment)
    (W : Finset C) (hW : W.card ≤ E.k) : E.JUQ W ↔ E.AppUpperQuota W := by
  constructor
  · intro hJ i0
    by_contra hcon
    push Not at hcon
    set q0 := E.quota (E.party i0) with hq0
    have hq0pos : 0 < q0 := quota_pos E i0
    have hceil1 : (1 : ℤ) ≤ ⌈q0⌉ := Int.one_le_ceil_iff.2 hq0pos
    have hceilq : q0 ≤ (⌈q0⌉ : ℝ) := Int.le_ceil q0
    have hcr : ((⌈q0⌉ : ℤ) : ℝ) + 1 ≤ (E.sat W i0 : ℝ) := by exact_mod_cast hcon
    have hgt : q0 < E.sat W i0 := by linarith
    obtain ⟨j, hj⟩ := exists_below E hE W hW i0 hgt
    have hij : E.A i0 ≠ E.A j := by
      intro h
      have := sat_congr E W h.symm
      rw [this] at hj
      have : E.party j = E.party i0 := by simp [Election.party, h]
      rw [this] at hj
      linarith
    obtain ⟨c, hcA, hcW⟩ := exists_mem E W i0 (by omega)
    have hjk : E.sat W j < E.k := by
      have := quota_le_k E j
      have : (E.sat W j : ℝ) < E.k := by linarith
      exact_mod_cast this
    obtain ⟨d, hdA, hdW⟩ := exists_not_mem E hE W j hjk
    apply hJ c d (E.party j)
    refine ⟨⟨hcW, ?_⟩, hdW, ?_, ⟨j, mem_party_self E j⟩, ?_⟩
    · intro l hl
      rw [supporters_eq_party E hE hcA] at hl
      have hl' : E.A l = E.A i0 := by simpa [Election.party] using hl
      rw [sat_congr E W hl', Election.candQuota, supporters_eq_party E hE hcA]
      exact hcon
    · rw [supporters_eq_party E hE hdA]
    · intro l hl
      have hl' : E.A l = E.A j := by simpa [Election.party] using hl
      have hs := sat_swap E W hcW hdW l
      have hcl : c ∉ E.A l := by
        rw [mem_iff_eq E hE hcA, hl']; exact fun h => hij h.symm
      have hdl : d ∈ E.A l := by rw [hl']; exact hdA
      rw [if_neg hcl, if_pos hdl, sat_congr E W hl'] at hs
      have hlt : (E.sat W j : ℤ) < ⌈E.quota (E.party j)⌉ := Int.lt_ceil.2 (by exact_mod_cast hj)
      have : E.sat ((insert d W).erase c) l = E.sat W j + 1 := by omega
      rw [this]; push_cast; omega
  · intro hU c d N' hw
    obtain ⟨⟨hcW, hviol⟩, -⟩ := hw
    obtain ⟨i, hci⟩ := exists_voter E c
    have hii : i ∈ E.supporters c := by simp [Election.supporters, hci]
    have := hviol i hii
    rw [Election.candQuota, supporters_eq_party E hE hci] at this
    have := hU i
    omega
theorem obs1 (E : Election V C) (hE : E.IsApportionment)
    (W : Finset C) : E.EJRPlus W ↔ E.AppLowerQuota W := by
  constructor
  · intro hJ i
    by_contra hcon
    push Not at hcon
    have hfl : (⌊E.quota (E.party i)⌋ : ℝ) ≤ E.quota (E.party i) := Int.floor_le _
    have hlt : (E.sat W i : ℝ) < E.quota (E.party i) := by
      have : ((E.sat W i : ℤ) : ℝ) < (⌊E.quota (E.party i)⌋ : ℝ) := by exact_mod_cast hcon
      push_cast at this; linarith
    have hik : E.sat W i < E.k := by
      have := quota_le_k E i
      have : (E.sat W i : ℝ) < E.k := by linarith
      exact_mod_cast this
    obtain ⟨c, hcA, hcW⟩ := exists_not_mem E hE W i hik
    apply hJ c (E.party i)
    refine ⟨hcW, ?_, ⟨i, mem_party_self E i⟩, ?_⟩
    · rw [supporters_eq_party E hE hcA]
    · intro l hl
      have hl' : E.A l = E.A i := by simpa [Election.party] using hl
      rw [sat_congr E W hl']; exact hcon
  · intro hL c N' hv
    obtain ⟨hcW, hN', ⟨l0, hl0⟩, h⟩ := hv
    have hcl0 : c ∈ E.A l0 := by
      have := hN' hl0; simpa [Election.supporters] using this
    have hq : E.quota N' ≤ E.quota (E.party l0) := by
      rw [← supporters_eq_party E hE hcl0]; exact quota_mono E hN'
    have h1 := h l0 hl0
    have h2 := hL l0
    have h3 : ⌊E.quota N'⌋ ≤ ⌊E.quota (E.party l0)⌋ := Int.floor_mono hq
    omega
end BLQ_LEFT
namespace BLQ_LEFT
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
theorem ws_diff (E : Election V C) (w : ℕ → ℝ) (W : Finset C) {c d : C} (hc : c ∈ W)
    (hd : d ∉ W) (l : V) :
    weightScore w (E.sat ((insert d W).erase c) l) - weightScore w (E.sat W l) =
      (if d ∈ E.A l ∧ c ∉ E.A l then w (E.sat W l + 1) else 0) -
        (if c ∈ E.A l ∧ d ∉ E.A l then w (E.sat W l) else 0) := by
  have h := sat_swap E W hc hd l
  by_cases hcl : c ∈ E.A l <;> by_cases hdl : d ∈ E.A l
  · simp only [hcl, hdl, if_true] at h; simp [hcl, hdl]; rw [show E.sat ((insert d W).erase c) l = E.sat W l by omega]; ring
  · simp only [hcl, hdl, if_true, if_false] at h
    simp only [hcl, hdl, not_true, not_false_eq_true, and_true, and_false, if_true, if_false]
    have hpos : 0 < E.sat W l := Finset.card_pos.2 ⟨c, Finset.mem_inter.2 ⟨hcl, hc⟩⟩
    obtain ⟨t, ht⟩ : ∃ t, E.sat W l = t + 1 := ⟨E.sat W l - 1, by omega⟩
    rw [show E.sat ((insert d W).erase c) l = t by omega, ht, weightScore_succ]; ring
  · simp only [hcl, hdl, if_true, if_false] at h
    simp only [hcl, hdl, not_true, not_false_eq_true, and_true, and_false, if_true, if_false]
    rw [show E.sat ((insert d W).erase c) l = E.sat W l + 1 by omega, weightScore_succ]; ring
  · simp only [hcl, hdl, if_false] at h; simp [hcl, hdl]
    rw [show E.sat ((insert d W).erase c) l = E.sat W l by omega]; ring
theorem score_diff (E : Election V C) (w : ℕ → ℝ) (W : Finset C) {c d : C} (hc : c ∈ W)
    (hd : d ∉ W) :
    E.thieleScore w ((insert d W).erase c) - E.thieleScore w W =
      ∑ l, ((if d ∈ E.A l ∧ c ∉ E.A l then w (E.sat W l + 1) else 0) -
        (if c ∈ E.A l ∧ d ∉ E.A l then w (E.sat W l) else 0)) := by
  unfold Election.thieleScore
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => ws_diff E w W hc hd l
theorem sum_g_nonneg (E : Election V C) (c : C) (N' : Finset V) (x : ℝ) (hx : 0 ≤ x)
    (hN' : N'.Nonempty)
    (hcase : N' ∩ E.supporters c = ∅ ∨ E.candQuota c < E.quota N') :
    0 ≤ ∑ l, ((if l ∈ N' ∧ c ∉ E.A l then x / E.quota N' else 0) -
        (if c ∈ E.A l ∧ l ∉ N' then x / E.candQuota c else 0)) := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have e1 : (Finset.univ.filter fun l => l ∈ N' ∧ c ∉ E.A l) = N' \ E.supporters c := by
    ext l; simp [Election.supporters]
  have e2 : (Finset.univ.filter fun l => c ∈ E.A l ∧ l ∉ N') = E.supporters c \ N' := by
    ext l; simp [Election.supporters]
  rw [e1, e2]
  obtain ⟨i0, hi0⟩ := E.supported c
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast card_pos_V E i0
  have hk : (0 : ℝ) < E.k := by exact_mod_cast E.one_le_k
  set p := N'.card with hp
  set r := (E.supporters c).card with hr
  set a := (N' ∩ E.supporters c).card with ha
  have h1 := Finset.card_sdiff_add_card_inter N' (E.supporters c)
  have h2 := Finset.card_sdiff_add_card_inter (E.supporters c) N'
  rw [Finset.inter_comm] at h2
  have hp0 : 0 < p := Finset.card_pos.2 hN'
  have hr0 : 0 < r := Finset.card_pos.2 ⟨i0, by simp [Election.supporters, hi0]⟩
  have hqN : E.quota N' = E.k * p / Fintype.card V := rfl
  have hqc : E.candQuota c = E.k * r / Fintype.card V := rfl
  have hc1 : ((N' \ E.supporters c).card : ℝ) = p - a := by
    have : (N' \ E.supporters c).card = p - a := by omega
    rw [this]; push_cast [show a ≤ p by omega]; ring
  have hc2 : ((E.supporters c \ N').card : ℝ) = r - a := by
    have : (E.supporters c \ N').card = r - a := by omega
    rw [this]; push_cast [show a ≤ r by omega]; ring
  rw [hc1, hc2, hqN, hqc]
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr0
  have key : (0 : ℝ) ≤ a * (p - r) := by
    rcases hcase with h | h
    · have : a = 0 := by rw [ha, h]; rfl
      rw [this]; simp
    · rw [hqN, hqc] at h
      have : (r : ℝ) < p := by
        have := (div_lt_div_iff_of_pos_right hn).1 h
        nlinarith
      have : (0 : ℝ) ≤ a := by positivity
      nlinarith
  have hid : ((p : ℝ) - a) * (x / (E.k * p / Fintype.card V)) -
      ((r : ℝ) - a) * (x / (E.k * r / Fintype.card V)) =
      (x * Fintype.card V / E.k) * (a * (p - r) / (p * r)) := by
    field_simp; ring
  rw [hid]
  exact mul_nonneg (by positivity) (div_nonneg key (by positivity))
theorem sum_pos_of_ge (f g : V → ℝ) (hfg : ∀ l, g l ≤ f l) (l0 : V) (h0 : g l0 < f l0)
    (hg : 0 ≤ ∑ l, g l) : 0 < ∑ l, f l := by
  have := Finset.sum_lt_sum (s := Finset.univ) (fun l _ => hfg l) ⟨l0, Finset.mem_univ _, h0⟩
  linarith
theorem quota_lt_of_ceil_lt (E : Election V C) {x y : ℝ} (h : ⌈x⌉ < ⌈y⌉) : x < y := by
  by_contra hc; push Not at hc
  exact absurd (Int.ceil_mono hc) (not_le.2 h)
theorem adamsAV_juq (E : Election V C) (W : Finset C) (hW : W ∈ E.adamsAV) : E.JUQ W := by
  have hW1 : W ∈ E.thieleStage adamsAVSeq 1 := hW 0 (by decide)
  have hW2 : W ∈ E.thieleStage adamsAVSeq 2 := hW 1 (by decide)
  simp only [Election.thieleStage, argmaxOn, Set.mem_ofPred_eq, Election.sizeKCommittees] at hW1 hW2
  have hcc : adamsAVSeq 0 = ccWeight := by simp [adamsAVSeq]
  have had : adamsAVSeq 1 = adamsSecondWeight := by simp [adamsAVSeq]
  rw [hcc] at hW1 hW2
  rw [had] at hW2
  intro c d N' hw
  obtain ⟨⟨hcW, hviol⟩, hdW, hN'd, hN'ne, hbound⟩ := hw
  obtain ⟨i0, hi0⟩ := E.supported c
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast card_pos_V E i0
  have hk : (1 : ℝ) ≤ E.k := by exact_mod_cast E.one_le_k
  have hqc : 0 < E.candQuota c := by
    have : (0 : ℝ) < (E.supporters c).card := by
      exact_mod_cast Finset.card_pos.2 ⟨i0, by simp [Election.supporters, hi0]⟩
    unfold Election.candQuota Election.quota; positivity
  have hceil1 : (1 : ℤ) ≤ ⌈E.candQuota c⌉ := Int.one_le_ceil_iff.2 hqc
  set W' := (insert d W).erase c with hW'
  have hW'card : W'.card = E.k := by rw [hW', card_swap W hcW hdW]; exact hW1.1
  have hsupp : ∀ l, c ∈ E.A l → 2 ≤ E.sat W l := by
    intro l hl
    have := hviol l (by simp [Election.supporters, hl]); omega
  have hd1 := score_diff E ccWeight W hcW hdW
  rw [← hW'] at hd1
  have hterm1 : ∀ l, 0 ≤ ((if d ∈ E.A l ∧ c ∉ E.A l then ccWeight (E.sat W l + 1) else 0) -
      (if c ∈ E.A l ∧ d ∉ E.A l then ccWeight (E.sat W l) else 0)) := by
    intro l
    by_cases h2 : c ∈ E.A l ∧ d ∉ E.A l
    · have : ccWeight (E.sat W l) = 0 := by
        have := hsupp l h2.1; simp [ccWeight]; omega
      rw [if_pos h2, this]
      split_ifs <;> simp [ccWeight] <;> split_ifs <;> norm_num
    · rw [if_neg h2]; split_ifs <;> simp [ccWeight] <;> split_ifs <;> norm_num
  have hle1 := hW1.2 W' hW'card
  have hsum0 : ∑ l, ((if d ∈ E.A l ∧ c ∉ E.A l then ccWeight (E.sat W l + 1) else 0) -
      (if c ∈ E.A l ∧ d ∉ E.A l then ccWeight (E.sat W l) else 0)) = 0 := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun l _ => hterm1 l)
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hterm1 l)).1 hsum0
  have hcov : ∀ l, d ∈ E.A l → c ∉ E.A l → 1 ≤ E.sat W l := by
    intro l hdl hcl
    have := hzero l (Finset.mem_univ _)
    rw [if_pos ⟨hdl, hcl⟩, if_neg (fun h => hcl h.1)] at this
    by_contra hlt
    have h0 : E.sat W l = 0 := by omega
    rw [h0] at this; simp [ccWeight] at this
  have hW'1 : W' ∈ argmaxOn {W | W.card = E.k} (E.thieleScore ccWeight) := by
    refine ⟨hW'card, fun W'' hW'' => ?_⟩
    have := hW1.2 W'' hW''
    linarith
  have hle2 := hW2.2 W' hW'1
  have hd2 := score_diff E adamsSecondWeight W hcW hdW
  rw [← hW'] at hd2
  have hpair : ∀ l ∈ N', c ∈ E.A l → E.candQuota c < E.quota N' := by
    intro l hl hcl
    have hdl : d ∈ E.A l := by have := hN'd hl; simpa [Election.supporters] using this
    have h1 := hviol l (by simp [Election.supporters, hcl])
    have h2 := hbound l hl
    have hs := sat_swap E W hcW hdW l
    rw [if_pos hcl, if_pos hdl] at hs
    have : E.sat W' l = E.sat W l := by rw [hW']; omega
    rw [this] at h2
    exact quota_lt_of_ceil_lt E (lt_of_lt_of_le h1 h2)
  obtain ⟨l0, hl0N, hl0c⟩ : ∃ l0 ∈ N', c ∉ E.A l0 := by
    by_contra hcon; push Not at hcon
    obtain ⟨l, hl⟩ := hN'ne
    have hlt := hpair l hl (hcon l hl)
    have : E.quota N' ≤ E.candQuota c := by
      unfold Election.candQuota
      exact quota_mono E (fun x hx => by simp [Election.supporters, hcon x hx])
    linarith
  have hcase : N' ∩ E.supporters c = ∅ ∨ E.candQuota c < E.quota N' := by
    by_cases h : N' ∩ E.supporters c = ∅
    · exact Or.inl h
    · right
      obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 h
      rw [Finset.mem_inter] at hl
      exact hpair l hl.1 (by simpa [Election.supporters] using hl.2)
  have hg := sum_g_nonneg E c N' 1 zero_le_one hN'ne hcase
  have hpos := sum_pos_of_ge
    (fun l => (if d ∈ E.A l ∧ c ∉ E.A l then adamsSecondWeight (E.sat W l + 1) else 0) -
      (if c ∈ E.A l ∧ d ∉ E.A l then adamsSecondWeight (E.sat W l) else 0))
    (fun l => (if l ∈ N' ∧ c ∉ E.A l then 1 / E.quota N' else 0) -
      (if c ∈ E.A l ∧ l ∉ N' then 1 / E.candQuota c else 0)) ?_ l0 ?_ hg
  · rw [← hd2] at hpos; linarith
  · intro l
    try dsimp only
    by_cases hcl : c ∈ E.A l <;> by_cases hdl : d ∈ E.A l
    · have hlN : l ∈ N' ∨ l ∉ N' := em _
      simp only [false_and, true_and, not_true_eq_false, hcl, hdl, not_true, and_false, and_true, if_false, sub_zero, zero_sub]
      have hq1 := div_nonneg zero_le_one hqc.le
      split_ifs <;> linarith
    · have hlN : l ∉ N' := fun h => hdl (by have := hN'd h; simpa [Election.supporters] using this)
      simp only [false_and, true_and, not_true_eq_false, hcl, hdl, hlN, not_true, not_false_eq_true, and_false, and_true, if_true,
        if_false, zero_sub]
      have h2 := hsupp l hcl
      have h1 := hviol l (by simp [Election.supporters, hcl])
      rw [adamsSecondWeight, if_neg (by omega)]
      apply neg_le_neg
      have hcr : (⌈E.candQuota c⌉ : ℝ) + 1 ≤ (E.sat W l : ℝ) := by exact_mod_cast h1
      have := Int.le_ceil (E.candQuota c)
      rw [div_le_div_iff₀ (by push_cast; linarith) hqc]
      push_cast; linarith
    · simp only [false_and, true_and, not_true_eq_false, hcl, hdl, not_true, not_false_eq_true, and_false, and_true, if_true,
        if_false, sub_zero]
      have h1 := hcov l hdl hcl
      have hval : adamsSecondWeight (E.sat W l + 1) = 1 / (E.sat W l : ℝ) := by
        rw [adamsSecondWeight, if_neg (by omega)]; push_cast; ring_nf
      rw [hval]
      have hs1 : (1 : ℝ) ≤ E.sat W l := by exact_mod_cast h1
      split_ifs with hlN
      · have h2 := hbound l hlN
        have hs := sat_swap E W hcW hdW l
        rw [if_neg hcl, if_pos hdl] at hs
        have : E.sat W' l = E.sat W l + 1 := by rw [hW']; omega
        rw [this] at h2
        have hlt : (E.sat W l : ℝ) < E.quota N' := by
          have : ((E.sat W l : ℤ)) < ⌈E.quota N'⌉ := by push_cast at h2 ⊢; omega
          exact_mod_cast Int.lt_ceil.1 this
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      · positivity
    · have hlN : l ∉ N' := fun h => hdl (by have := hN'd h; simpa [Election.supporters] using this)
      simp [hcl, hdl, hlN]
  · have hdl0 : d ∈ E.A l0 := by have := hN'd hl0N; simpa [Election.supporters] using this
    try dsimp only
    simp only [false_and, true_and, not_true_eq_false, hl0c, hdl0, hl0N, not_true, not_false_eq_true, and_false, and_true, true_and,
      if_true, if_false, sub_zero]
    have h1 := hcov l0 hdl0 hl0c
    have hval : adamsSecondWeight (E.sat W l0 + 1) = 1 / (E.sat W l0 : ℝ) := by
      rw [adamsSecondWeight, if_neg (by omega)]; push_cast; ring_nf
    rw [hval]
    have hs1 : (1 : ℝ) ≤ E.sat W l0 := by exact_mod_cast h1
    have h2 := hbound l0 hl0N
    have hs := sat_swap E W hcW hdW l0
    rw [if_neg hl0c, if_pos hdl0] at hs
    have : E.sat W' l0 = E.sat W l0 + 1 := by rw [hW']; omega
    rw [this] at h2
    have hlt : (E.sat W l0 : ℝ) < E.quota N' := by
      have : ((E.sat W l0 : ℤ)) < ⌈E.quota N'⌉ := by push_cast at h2 ⊢; omega
      exact_mod_cast Int.lt_ceil.1 this
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
end BLQ_LEFT
namespace BLQ_LEFT
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
theorem slav_succ (t : ℕ) : slavWeight (t + 1) = 1 / (2 * (t : ℝ) + 1) := by
  simp only [slavWeight]; push_cast; ring_nf
theorem slav_jnq (E : Election V C) (W : Finset C) (hW : W ∈ E.slav) : E.JNQ W := by
  have hW1 : W ∈ E.thieleStage (fun _ => slavWeight) 1 := hW 0 (by decide)
  simp only [Election.thieleStage, argmaxOn, Set.mem_ofPred_eq, Election.sizeKCommittees] at hW1
  intro c d N' hw
  obtain ⟨hcW, hdW, hN'd, hN'ne, h1, h2⟩ := hw
  obtain ⟨i0, hi0⟩ := E.supported c
  have hqc : 0 < E.candQuota c := by
    have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast card_pos_V E i0
    have hk : (1 : ℝ) ≤ E.k := by exact_mod_cast E.one_le_k
    have : (0 : ℝ) < (E.supporters c).card := by
      exact_mod_cast Finset.card_pos.2 ⟨i0, by simp [Election.supporters, hi0]⟩
    unfold Election.candQuota Election.quota; positivity
  have hdN : ∀ l ∈ N', d ∈ E.A l := fun l hl => by
    have := hN'd hl; simpa [Election.supporters] using this
  have hpair : ∀ l ∈ N', c ∈ E.A l → E.candQuota c < E.quota N' := by
    intro l hl hcl
    have e1 := h1 l (by simp [Election.supporters, hcl])
    have e2 := h2 l hl
    rw [if_neg (fun h => h (hdN l hl))] at e1
    rw [if_neg (fun h => h hcl)] at e2
    linarith
  obtain ⟨l0, hl0N, hl0c⟩ : ∃ l0 ∈ N', c ∉ E.A l0 := by
    by_contra hcon; push Not at hcon
    obtain ⟨l, hl⟩ := hN'ne
    have hlt := hpair l hl (hcon l hl)
    have : E.quota N' ≤ E.candQuota c := by
      unfold Election.candQuota
      exact quota_mono E (fun x hx => by simp [Election.supporters, hcon x hx])
    linarith
  have hqN : 0 < E.quota N' := by
    have := h2 l0 hl0N
    rw [if_pos hl0c] at this
    have : (0 : ℝ) ≤ E.sat W l0 := by positivity
    linarith
  have hcase : N' ∩ E.supporters c = ∅ ∨ E.candQuota c < E.quota N' := by
    by_cases h : N' ∩ E.supporters c = ∅
    · exact Or.inl h
    · right
      obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 h
      rw [Finset.mem_inter] at hl
      exact hpair l hl.1 (by simpa [Election.supporters] using hl.2)
  have hg := sum_g_nonneg E c N' (1 / 2) (by norm_num) hN'ne hcase
  have hW'card : ((insert d W).erase c).card = E.k := by rw [card_swap W hcW hdW]; exact hW1.1
  have hle := hW1.2 _ hW'card
  have hd := score_diff E slavWeight W hcW hdW
  have hpos := sum_pos_of_ge
    (fun l => (if d ∈ E.A l ∧ c ∉ E.A l then slavWeight (E.sat W l + 1) else 0) -
      (if c ∈ E.A l ∧ d ∉ E.A l then slavWeight (E.sat W l) else 0))
    (fun l => (if l ∈ N' ∧ c ∉ E.A l then 1 / 2 / E.quota N' else 0) -
      (if c ∈ E.A l ∧ l ∉ N' then 1 / 2 / E.candQuota c else 0)) ?_ l0 ?_ hg
  · rw [← hd] at hpos; linarith
  · intro l
    try dsimp only
    by_cases hcl : c ∈ E.A l <;> by_cases hdl : d ∈ E.A l
    · simp only [false_and, true_and, not_true_eq_false, hcl, hdl, and_false, and_true,
        if_false, sub_zero, zero_sub]
      have hq1 : 0 ≤ 1 / 2 / E.candQuota c := by positivity
      split_ifs <;> linarith
    · have hlN : l ∉ N' := fun h => hdl (hdN l h)
      simp only [false_and, true_and, not_true_eq_false, hcl, hdl, hlN, not_false_eq_true,
        and_false, and_true, if_true, if_false, zero_sub]
      have e1 := h1 l (by simp [Election.supporters, hcl])
      rw [if_pos hdl] at e1
      apply neg_le_neg
      show 1 / (2 * (E.sat W l : ℝ) - 1) ≤ 1 / 2 / E.candQuota c
      rw [div_div, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    · simp only [false_and, true_and, not_true_eq_false, hcl, hdl, not_false_eq_true,
        and_false, and_true, if_true, if_false, sub_zero]
      rw [slav_succ]
      have hs0 : (0 : ℝ) ≤ E.sat W l := by positivity
      split_ifs with hlN
      · have e2 := h2 l hlN
        rw [if_pos hcl] at e2
        rw [div_div, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      · positivity
    · have hlN : l ∉ N' := fun h => hdl (hdN l h)
      simp [hcl, hdl, hlN]
  · try dsimp only
    simp only [false_and, true_and, not_true_eq_false, hl0c, hdN l0 hl0N, hl0N,
      not_false_eq_true, and_false, and_true, if_true, if_false, sub_zero]
    rw [slav_succ]
    have hs0 : (0 : ℝ) ≤ E.sat W l0 := by positivity
    have e2 := h2 l0 hl0N
    rw [if_pos hl0c] at e2
    rw [div_div, div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
end BLQ_LEFT
open BeyondLowerQuota
theorem solution (F : RuleMap) (hF : IsVotingRule F)
    (hRef : Refines F adamsAVRule) :
    ∀ (V C : Type) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] (E : Election V C),
      ∀ W ∈ F.apply V C E, E.JUQ W :=
  fun V C _ _ _ _ E W hW => BLQ_LEFT.adamsAV_juq E W (hRef V C E hW)
