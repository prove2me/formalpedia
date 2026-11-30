-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.structured_column_circuit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:49:16.580016+00:00
-- url     : https://prove2.me/submissions/3d9c4db6-c01f-4360-9321-d19a15e581ee

import Mathlib
import Definitions.hex_49.hex_12.Def_SubsetSumPartialMatch_SubsetSum_Circuit
import Definitions.hex_e7.hex_d5.Def_SubsetSumPartialMatch_SubsetSum_Entropy

namespace SubsetSumPartialMatch.SubsetSum

open Finset

theorem s37_xlog2_mul {c : ℝ} (hc : 0 < c) (x : ℝ) :
    xlog2 (c * x) = c * xlog2 x + c * x * Real.logb 2 c := by
  unfold xlog2
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.logb_mul hc.ne' hx]; ring

theorem s37_hgen_mul {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    hgen (c * u) (c * v) = c * hgen u v := by
  unfold hgen
  rw [show c * u - c * v = c * (u - v) by ring, s37_xlog2_mul hc, s37_xlog2_mul hc,
    s37_xlog2_mul hc]
  ring

theorem s37_two_rpow_xlog2_nat (n : ℕ) : (2 : ℝ) ^ (xlog2 n) = (n : ℝ) ^ n := by
  unfold xlog2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn',
      Real.rpow_natCast]

/-- `C(N,m) ≤ 2^{h(N,m)}`. -/
theorem s37_choose_le_hgen {N m : ℕ} (h : m ≤ N) :
    (N.choose m : ℝ) ≤ (2 : ℝ) ^ hgen N m := by
  have key : (N.choose m) * (m ^ m * (N - m) ^ (N - m)) ≤ N ^ N := by
    have := add_pow (m : ℕ) (N - m) N
    rw [Nat.add_sub_cancel' h] at this
    rw [this]
    have hm : m ∈ range (N + 1) := mem_range.2 (by omega)
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j => m ^ j * (N - m) ^ (N - j) *
      N.choose j) (fun _ _ => Nat.zero_le _) hm)
    ring
  have hpp : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) ^ n := by
    intro n; rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · positivity
  have hpos : (0 : ℝ) < (m : ℝ) ^ m * ((N - m : ℕ) : ℝ) ^ (N - m) := mul_pos (hpp m) (hpp _)
  unfold hgen
  rw [Real.rpow_sub (by norm_num), Real.rpow_sub (by norm_num)]
  have e1 := s37_two_rpow_xlog2_nat N
  have e2 := s37_two_rpow_xlog2_nat m
  have e3 := s37_two_rpow_xlog2_nat (N - m)
  rw [Nat.cast_sub h] at e3
  rw [e1, e2, e3, div_div, le_div_iff₀ (by rw [← Nat.cast_sub h]; exact hpos)]
  rw [← Nat.cast_sub h]
  exact_mod_cast key

/-- Scaled form: with `k > 0`, `C(N,m) ≤ 2^{h(N/k, m/k) k}`. -/
theorem s37_choose_le_hgen_scaled {N m k : ℕ} (h : m ≤ N) (hk : 0 < k) :
    (N.choose m : ℝ) ≤ (2 : ℝ) ^ (hgen ((N : ℝ) / k) ((m : ℝ) / k) * k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : hgen ((N : ℝ) / k) ((m : ℝ) / k) * k = hgen N m := by
    rw [mul_comm, ← s37_hgen_mul hk']; congr 1 <;> field_simp
  rw [this]; exact s37_choose_le_hgen h

/-- Covering lemma: the `2m`-subsets of `T` (`|T| = N ≥ 2m`) contain a family of at most
`(N+1) C(N,m)/C(2m,m) + 1` sets covering every `m`-subset of `T`. -/
theorem s37_covering {α : Type} [DecidableEq α] (T : Finset α) (m : ℕ) (hm : 2 * m ≤ T.card) :
    ∃ F : Finset (Finset α), F ⊆ T.powersetCard (2 * m) ∧
      (∀ U ⊆ T, U.card = m → ∃ Q ∈ F, U ⊆ Q) ∧
      (F.card : ℝ) ≤ ((T.card : ℝ) + 1) * (T.card.choose m : ℝ) / ((2 * m).choose m : ℝ) + 1 := by
  set N := T.card with hN
  set S := T.powersetCard (2 * m) with hS
  set t : ℕ := ⌈((N : ℝ) + 1) * (N.choose m : ℝ) / ((2 * m).choose m : ℝ)⌉₊ with ht
  set A := S.card with hA
  have hAeq : A = N.choose (2 * m) := by rw [hA, hS, card_powersetCard]
  set D0 := (N - m).choose m with hD0
  -- each `m`-subset lies in at least `D0` members of `S`
  have hD : ∀ U ∈ T.powersetCard m, D0 ≤ (S.filter fun Q => U ⊆ Q).card := by
    intro U hU
    rw [mem_powersetCard] at hU
    have : ((T \ U).powersetCard m).card = D0 := by
      rw [card_powersetCard, card_sdiff_of_subset hU.1, hU.2]
    rw [← this]
    refine card_le_card_of_injOn (fun W => W ∪ U) ?_ ?_
    · intro W hW
      rw [mem_coe, mem_powersetCard] at hW
      rw [mem_coe, mem_filter, hS, mem_powersetCard]
      refine ⟨⟨union_subset (hW.1.trans sdiff_subset) hU.1, ?_⟩, subset_union_right⟩
      rw [card_union_of_disjoint (disjoint_of_subset_left hW.1 sdiff_disjoint), hW.2, hU.2]; ring
    · intro W1 h1 W2 h2 he
      rw [mem_coe, mem_powersetCard] at h1 h2
      have d1 : Disjoint W1 U := disjoint_of_subset_left h1.1 sdiff_disjoint
      have d2 : Disjoint W2 U := disjoint_of_subset_left h2.1 sdiff_disjoint
      simp only at he
      rw [← union_sdiff_cancel_right d1, ← union_sdiff_cancel_right d2, he]
  -- tuples
  let allT := Fintype.piFinset fun _ : Fin t => S
  let bad := fun U : Finset α => Fintype.piFinset fun _ : Fin t => S.filter fun Q => ¬ U ⊆ Q
  have hall : allT.card = A ^ t := by simp [allT, hA]
  have hbad : ∀ U ∈ T.powersetCard m, (bad U).card ≤ (A - D0) ^ t := by
    intro U hU
    simp only [bad, Fintype.card_piFinset_const]
    apply Nat.pow_le_pow_left
    have h1 := card_filter_add_card_filter_not (s := S) (fun Q => U ⊆ Q)
    have h2 := hD U hU
    omega
  have hD0A : D0 ≤ A := by
    by_cases h : (T.powersetCard m).Nonempty
    · obtain ⟨U, hU⟩ := h
      exact (hD U hU).trans (card_le_card (filter_subset _ _))
    · rw [not_nonempty_iff_eq_empty, powersetCard_eq_empty] at h; omega
  -- key inequality
  have hM : (T.powersetCard m).card = N.choose m := card_powersetCard _ _
  have hlt : (T.powersetCard m).card * (A - D0) ^ t < A ^ t := by
    have hApos : 0 < A := by rw [hAeq]; exact Nat.choose_pos hm
    have hcm : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
    have hNm : 0 < N.choose m := Nat.choose_pos (by omega)
    -- `A * C(2m,m) = C(N,m) * D0`
    have hid : A * (2 * m).choose m = N.choose m * D0 := by
      rw [hAeq, hD0, Nat.choose_mul (by omega)]; congr 2; omega
    have hAr : (0 : ℝ) < A := by exact_mod_cast hApos
    set p : ℝ := (D0 : ℝ) / A with hp
    have hp1 : p ≤ 1 := by rw [hp, div_le_one hAr]; exact_mod_cast hD0A
    have hpeq : p = ((2 * m).choose m : ℝ) / (N.choose m : ℝ) := by
      rw [hp, div_eq_div_iff hAr.ne' (by positivity)]
      have := congrArg (fun x : ℕ => (x : ℝ)) hid; push_cast at this; linarith
    have hpt : (N : ℝ) + 1 ≤ p * t := by
      have hc := Nat.le_ceil (((N : ℝ) + 1) * (N.choose m : ℝ) / ((2 * m).choose m : ℝ))
      rw [← ht] at hc
      rw [hpeq]
      have hcmr : (0 : ℝ) < (2 * m).choose m := by exact_mod_cast hcm
      have hNmr : (0 : ℝ) < N.choose m := by exact_mod_cast hNm
      calc (N : ℝ) + 1 = ((2 * m).choose m : ℝ) / (N.choose m : ℝ) *
            (((N : ℝ) + 1) * (N.choose m : ℝ) / ((2 * m).choose m : ℝ)) := by
              field_simp
        _ ≤ _ := by gcongr
    have hcast : ((A - D0 : ℕ) : ℝ) = A * (1 - p) := by
      rw [Nat.cast_sub hD0A, hp]; field_simp
    have h1 : (1 - p) ^ t ≤ Real.exp (-(p * t)) := by
      rw [show -(p * t) = (t : ℝ) * (-p) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) t
    have h2 : (N.choose m : ℝ) < Real.exp ((N : ℝ) + 1) := by
      have : (N.choose m : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.choose_le_two_pow N m
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (N.choose m : ℝ) ≤ 2 ^ N := this
        _ ≤ Real.exp 1 ^ N := pow_le_pow_left₀ (by norm_num) h2e N
        _ = Real.exp N := by rw [← Real.exp_nat_mul]; ring_nf
        _ < Real.exp (N + 1) := Real.exp_lt_exp.2 (by linarith)
    have : ((T.powersetCard m).card : ℝ) * ((A - D0 : ℕ) : ℝ) ^ t < (A : ℝ) ^ t := by
      rw [hM, hcast, mul_pow, ← mul_assoc, mul_comm _ ((A : ℝ) ^ t), mul_assoc]
      have hAt : (0 : ℝ) < (A : ℝ) ^ t := by positivity
      refine mul_lt_of_lt_one_right hAt ?_
      calc (N.choose m : ℝ) * (1 - p) ^ t ≤ (N.choose m : ℝ) * Real.exp (-(p * t)) := by
            gcongr
        _ ≤ (N.choose m : ℝ) * Real.exp (-((N : ℝ) + 1)) := by
            gcongr
        _ < Real.exp ((N : ℝ) + 1) * Real.exp (-((N : ℝ) + 1)) := by
            gcongr
        _ = 1 := by rw [← Real.exp_add]; simp
    exact_mod_cast this
  have hub : ((T.powersetCard m).biUnion bad).card < allT.card := by
    rw [hall]
    refine lt_of_le_of_lt card_biUnion_le (lt_of_le_of_lt ?_ hlt)
    calc ∑ U ∈ T.powersetCard m, (bad U).card ≤ ∑ _U ∈ T.powersetCard m, (A - D0) ^ t :=
          sum_le_sum hbad
      _ = _ := by rw [sum_const, smul_eq_mul]
  obtain ⟨f, hf, hfb⟩ := exists_mem_notMem_of_card_lt_card hub
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨i, -, rfl⟩ := mem_image.1 hQ
    exact Fintype.mem_piFinset.1 hf i
  · intro U hU hUc
    have hUm : U ∈ T.powersetCard m := mem_powersetCard.2 ⟨hU, hUc⟩
    have : f ∉ bad U := fun h => hfb (mem_biUnion.2 ⟨U, hUm, h⟩)
    simp only [bad, Fintype.mem_piFinset, mem_filter, not_forall] at this
    obtain ⟨i, hi⟩ := this
    refine ⟨f i, mem_image_of_mem _ (mem_univ _), ?_⟩
    by_contra hc
    exact hi ⟨Fintype.mem_piFinset.1 hf i, hc⟩
  · have h1 : (univ.image f).card ≤ t := card_image_le.trans (by simp)
    have h2 : (t : ℝ) < ((N : ℝ) + 1) * (N.choose m : ℝ) / ((2 * m).choose m : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have : ((univ.image f).card : ℝ) ≤ t := by exact_mod_cast h1
    linarith

end SubsetSumPartialMatch.SubsetSum


namespace SubsetSumPartialMatch.SubsetSum

open Finset

section S37
variable {k : ℕ}

/-- ones of a binary string -/
def s37X (x : BinStr k) : Finset (Fin k) := univ.filter fun i => x i = true
def s37A1 (B : Finset (Fin k)) (y : QueryStr k) : Finset (Fin k) :=
  univ.filter fun i => i ∉ B ∧ y i = some true
def s37A0 (B : Finset (Fin k)) (y : QueryStr k) : Finset (Fin k) :=
  univ.filter fun i => i ∉ B ∧ y i = some false
def s37fB (B S : Finset (Fin k)) (y : QueryStr k) : ℤ := ∏ i ∈ B, P1 (decide (i ∈ S)) (y i)

def s37Pred (u : ℕ) (B : Finset (Fin k)) (F : ℕ → Finset (Finset (Fin k)))
    (g : Fin (k + 1) × Finset (Fin k) × Finset (Fin k)) : Prop :=
  u ≤ g.1.val ∧ g.1.val ≤ 2 * u ∧ g.2.1 ∈ F g.1.val ∧ g.2.2 ⊆ B ∪ g.2.1 ∧
    g.1.val ≤ (g.2.2 ∩ g.2.1).card

abbrev s37Mid (u : ℕ) (B : Finset (Fin k)) (F : ℕ → Finset (Finset (Fin k))) :=
  {g : Fin (k + 1) × Finset (Fin k) × Finset (Fin k) // s37Pred u B F g}

noncomputable instance (u : ℕ) (B : Finset (Fin k)) (F : ℕ → Finset (Finset (Fin k))) :
    Fintype (s37Mid u B F) := by classical exact Subtype.fintype _

open Classical in
noncomputable def s37L (u : ℕ) (B : Finset (Fin k)) (F : ℕ → Finset (Finset (Fin k)))
    (x : BinStr k) (g : s37Mid u B F) : ℤ :=
  if s37X x ∩ (B ∪ g.1.2.1) = g.1.2.2 then 1 else 0

open Classical in
noncomputable def s37c (u : ℕ) (B : Finset (Fin k)) (F : ℕ → Finset (Finset (Fin k)))
    (Qof : Finset (Fin k) → Finset (Fin k)) (g : s37Mid u B F) (y : QueryStr k)
    (W : Finset (Fin k)) : ℤ :=
  if Qof (s37A1 B y ∪ W) = g.1.2.1 ∧ (s37A1 B y ∪ W).card = g.1.1.val ∧
      s37A1 B y ∪ W ⊆ g.1.2.2 then (-1) ^ W.card else 0

noncomputable def s37R (u : ℕ) (B : Finset (Fin k)) (F : ℕ → Finset (Finset (Fin k)))
    (Qof : Finset (Fin k) → Finset (Fin k)) (g : s37Mid u B F) (y : QueryStr k) : ℤ :=
  s37fB B g.1.2.2 y * ∑ W ∈ (s37A0 B y).powerset, s37c u B F Qof g y W

theorem s37_fB_congr (B S S' : Finset (Fin k)) (y : QueryStr k) (h : ∀ i ∈ B, i ∈ S ↔ i ∈ S') :
    s37fB B S y = s37fB B S' y := by
  unfold s37fB; refine prod_congr rfl fun i hi => ?_; simp [h i hi]

theorem s37_A1_disj (B : Finset (Fin k)) (y : QueryStr k) : Disjoint (s37A1 B y) (s37A0 B y) := by
  rw [disjoint_left]; intro i h1 h0
  simp only [s37A1, s37A0, mem_filter] at h1 h0; rw [h1.2.2] at h0; simp at h0

theorem s37_inner (u : ℕ) (B : Finset (Fin k)) (F : ℕ → Finset (Finset (Fin k)))
    (Qof : Finset (Fin k) → Finset (Fin k))
    (hQ : ∀ U : Finset (Fin k), U ⊆ Bᶜ → u ≤ U.card → U.card ≤ 2 * u →
      Qof U ∈ F U.card ∧ U ⊆ Qof U)
    (y : QueryStr k) (h1 : (s37A1 B y).card = u) (h0 : (s37A0 B y).card = u)
    (x : BinStr k) (W : Finset (Fin k)) (hW : W ∈ (s37A0 B y).powerset) :
    ∑ g : s37Mid u B F, s37L u B F x g * (s37fB B g.1.2.2 y * s37c u B F Qof g y W) =
      if s37A1 B y ∪ W ⊆ s37X x then s37fB B (s37X x) y * (-1) ^ W.card else 0 := by
  classical
  rw [mem_powerset] at hW
  set U := s37A1 B y ∪ W with hUdef
  have hUc : U.card = u + W.card := by
    rw [hUdef, card_union_of_disjoint (disjoint_of_subset_right hW (s37_A1_disj B y)), h1]
  have hWc : W.card ≤ u := h0 ▸ card_le_card hW
  have hUB : U ⊆ Bᶜ := by
    intro i hi
    rw [mem_compl]
    rcases mem_union.1 hi with h | h
    · exact (mem_filter.1 h).2.1
    · exact (mem_filter.1 (hW h)).2.1
  obtain ⟨hQF, hUQ⟩ := hQ U hUB (by omega) (by omega)
  split_ifs with hUX
  · have hp : s37Pred u B F (⟨U.card, Nat.lt_succ_of_le ((card_le_univ U).trans (by simp))⟩, Qof U,
        s37X x ∩ (B ∪ Qof U)) := by
      refine ⟨by simp; omega, by simp; omega, hQF, inter_subset_right, ?_⟩
      simp only
      apply card_le_card
      intro i hi
      exact mem_inter.2 ⟨mem_inter.2 ⟨hUX hi, mem_union_right _ (hUQ hi)⟩, hUQ hi⟩
    let g0 : s37Mid u B F := ⟨_, hp⟩
    rw [sum_eq_single g0]
    · have hL : s37L u B F x g0 = 1 := by unfold s37L; exact if_pos rfl
      have hc : s37c u B F Qof g0 y W = (-1) ^ W.card := by
        simp only [s37c, g0]
        rw [if_pos ⟨rfl, rfl, fun i hi => mem_inter.2 ⟨hUX hi, mem_union_right _ (hUQ hi)⟩⟩]
      rw [hL, hc, one_mul]
      congr 1
      exact s37_fB_congr _ _ _ _ fun i hi => by
        simp only [g0, mem_inter, mem_union]; tauto
    · intro g _ hne
      by_contra hnz
      have hL : s37L u B F x g ≠ 0 := left_ne_zero_of_mul hnz
      have hc : s37c u B F Qof g y W ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hnz)
      have hS : s37X x ∩ (B ∪ g.1.2.1) = g.1.2.2 := by
        by_contra h; exact hL (by unfold s37L; rw [if_neg h])
      have hcc : Qof U = g.1.2.1 ∧ U.card = g.1.1.val ∧ U ⊆ g.1.2.2 := by
        by_contra h; exact hc (by unfold s37c; rw [if_neg h])
      apply hne
      obtain ⟨⟨m, Q, S⟩, hg⟩ := g
      simp only at hS hcc
      obtain ⟨e1, e2, -⟩ := hcc
      apply Subtype.ext
      simp only [g0]
      subst e1 hS
      ext1
      · exact Fin.ext e2.symm
      · rfl
    · intro h; exact absurd (mem_univ _) h
  · apply sum_eq_zero
    intro g _
    by_contra hnz
    have hL : s37L u B F x g ≠ 0 := left_ne_zero_of_mul hnz
    have hc : s37c u B F Qof g y W ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hnz)
    have hS : s37X x ∩ (B ∪ g.1.2.1) = g.1.2.2 := by
      by_contra h; exact hL (by unfold s37L; rw [if_neg h])
    have hcc : Qof U = g.1.2.1 ∧ U.card = g.1.1.val ∧ U ⊆ g.1.2.2 := by
      by_contra h; exact hc (by unfold s37c; rw [if_neg h])
    apply hUX
    refine hcc.2.2.trans ?_
    rw [← hS]; exact inter_subset_left

theorem s37_altsum (A1 A0 X : Finset (Fin k)) :
    ∑ W ∈ A0.powerset, (if A1 ∪ W ⊆ X then (-1 : ℤ) ^ W.card else 0) =
      if A1 ⊆ X ∧ A0 ∩ X = ∅ then 1 else 0 := by
  classical
  by_cases h : A1 ⊆ X
  · simp_rw [union_subset_iff, h, true_and]
    rw [← sum_filter]
    have : A0.powerset.filter (· ⊆ X) = (A0 ∩ X).powerset := by
      ext W; rw [mem_filter, mem_powerset, mem_powerset, subset_inter_iff]
    rw [this, sum_powerset_neg_one_pow_card]
  · rw [if_neg (fun h' => h h'.1)]
    exact sum_eq_zero fun W _ => if_neg fun h' => h ((union_subset_iff.1 h').1)

theorem s37_pmEntry (B : Finset (Fin k)) (x : BinStr k) (y : QueryStr k) :
    pmEntry x y = s37fB B (s37X x) y *
      (if s37A1 B y ⊆ s37X x ∧ s37A0 B y ∩ s37X x = ∅ then 1 else 0) := by
  classical
  unfold pmEntry
  rw [← prod_mul_prod_compl B]
  congr 1
  · unfold s37fB; refine prod_congr rfl fun i _ => ?_; simp [s37X]
  · split_ifs with h
    · refine prod_eq_one fun i hi => ?_
      rw [mem_compl] at hi
      rcases hy : y i with _ | bb
      · rfl
      · cases bb
        · have : i ∈ s37A0 B y := by simp [s37A0, hi, hy]
          have hx : x i = false := by
            by_contra hx
            have : i ∈ s37A0 B y ∩ s37X x := mem_inter.2 ⟨this, by simpa [s37X] using hx⟩
            rw [h.2] at this; simp at this
          simp [P1, hx]
        · have : i ∈ s37A1 B y := by simp [s37A1, hi, hy]
          have hx : x i = true := by simpa [s37X] using h.1 this
          simp [P1, hx]
    · rw [not_and_or] at h
      rcases h with h | h
      · obtain ⟨i, hi1, hi2⟩ := not_subset.1 h
        simp only [s37A1, mem_filter, mem_univ, true_and] at hi1
        refine prod_eq_zero (i := i) (mem_compl.2 hi1.1) ?_
        have : x i = false := by simpa [s37X] using hi2
        simp [P1, hi1.2, this]
      · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 h
        rw [mem_inter] at hi
        simp only [s37A0, mem_filter, mem_univ, true_and] at hi
        refine prod_eq_zero (i := i) (mem_compl.2 hi.1.1) ?_
        have : x i = true := by simpa [s37X] using hi.2
        simp [P1, hi.1.2, this]

theorem s37_prod (u : ℕ) (B : Finset (Fin k)) (F : ℕ → Finset (Finset (Fin k)))
    (Qof : Finset (Fin k) → Finset (Fin k))
    (hQ : ∀ U : Finset (Fin k), U ⊆ Bᶜ → u ≤ U.card → U.card ≤ 2 * u →
      Qof U ∈ F U.card ∧ U ⊆ Qof U)
    (y : QueryStr k) (h1 : (s37A1 B y).card = u) (h0 : (s37A0 B y).card = u) (x : BinStr k) :
    ∑ g : s37Mid u B F, s37L u B F x g * s37R u B F Qof g y = pmEntry x y := by
  unfold s37R
  simp_rw [Finset.mul_sum]
  rw [sum_comm, sum_congr rfl fun W hW => s37_inner u B F Qof hQ y h1 h0 x W hW]
  rw [s37_pmEntry B x y, ← s37_altsum, Finset.mul_sum]
  refine sum_congr rfl fun W _ => ?_
  split_ifs <;> simp

end S37
end SubsetSumPartialMatch.SubsetSum


namespace SubsetSumPartialMatch.SubsetSum

open Finset

theorem s37_degLAt_le {I J Z β : Type} (C : ColoredCircuit I J Z) (ζ : Z) (x : I)
    (T : Finset β) (f : C.Mid → β)
    (hmaps : ∀ e, C.color e = ζ → C.L x e ≠ 0 → f e ∈ T)
    (hinj : ∀ e e', C.color e = ζ → C.color e' = ζ → C.L x e ≠ 0 → C.L x e' ≠ 0 →
      f e = f e' → e = e') :
    (C.part ζ).degLAt x ≤ T.card := by
  unfold LinCircuit.degLAt
  refine card_le_card_of_injOn (fun e => f e.1) ?_ ?_
  · intro e he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he
    exact hmaps e.1 e.2 he
  · intro e he e' he' hee
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he he'
    exact Subtype.ext (hinj e.1 e'.1 e.2 e'.2 he he' hee)

theorem s37_degRAt_le {I J Z β : Type} (C : ColoredCircuit I J Z) (ζ : Z) (y : J)
    (T : Finset β) (f : C.Mid → β)
    (hmaps : ∀ e, C.color e = ζ → C.R e y ≠ 0 → f e ∈ T)
    (hinj : ∀ e e', C.color e = ζ → C.color e' = ζ → C.R e y ≠ 0 → C.R e' y ≠ 0 →
      f e = f e' → e = e') :
    (C.part ζ).degRAt y ≤ T.card := by
  unfold LinCircuit.degRAt
  refine card_le_card_of_injOn (fun e => f e.1) ?_ ?_
  · intro e he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he
    exact hmaps e.1 e.2 he
  · intro e he e' he' hee
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he he'
    exact Subtype.ext (hinj e.1 e'.1 e.2 e'.2 he he' hee)

section S37D
variable {k : ℕ}

/-- The circuit. -/
noncomputable def s37circ (a : ℝ) (u : ℕ) (B : Finset (Fin k)) (F : ℕ → Finset (Finset (Fin k)))
    (Qof : Finset (Fin k) → Finset (Fin k)) :
    ColoredCircuit (BinStr k) (structuredCols k a B) (ℝ × ℝ) where
  Mid := s37Mid u B F
  midFintype := inferInstance
  L := fun x g => s37L u B F x g
  R := fun g y => s37R u B F Qof g y.1
  color := fun g => ((g.1.1.val : ℝ) / k, ((g.1.2.2 ∩ g.1.2.1).card : ℝ) / k)

theorem s37_L_ne (u : ℕ) (B : Finset (Fin k)) (F : ℕ → Finset (Finset (Fin k))) (x : BinStr k)
    (g : s37Mid u B F) (h : s37L u B F x g ≠ 0) : s37X x ∩ (B ∪ g.1.2.1) = g.1.2.2 := by
  by_contra h'; exact h (by unfold s37L; rw [if_neg h'])

theorem s37_color_eq (a : ℝ) (u : ℕ) (B : Finset (Fin k)) (F : ℕ → Finset (Finset (Fin k)))
    (Qof : Finset (Fin k) → Finset (Fin k)) (hk : 0 < k) (e e' : s37Mid u B F)
    (h : (s37circ a u B F Qof).color e = (s37circ a u B F Qof).color e') :
    e.1.1 = e'.1.1 ∧ (e.1.2.2 ∩ e.1.2.1).card = (e'.1.2.2 ∩ e'.1.2.1).card := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [s37circ, Prod.mk.injEq] at h
  rw [div_left_inj' hk', div_left_inj' hk'] at h
  exact ⟨Fin.ext (by exact_mod_cast h.1), by exact_mod_cast h.2⟩

/-- Left degree of a color class at `x` is at most the size of the covering family. -/
theorem s37_degL_count (a : ℝ) (u : ℕ) (B : Finset (Fin k)) (F : ℕ → Finset (Finset (Fin k)))
    (Qof : Finset (Fin k) → Finset (Fin k)) (hk : 0 < k) (g0 : s37Mid u B F) (x : BinStr k) :
    ((s37circ a u B F Qof).part ((s37circ a u B F Qof).color g0)).degLAt x ≤
      (F g0.1.1.val).card := by
  refine s37_degLAt_le _ _ _ _ (fun e : s37Mid u B F => e.1.2.1) ?_ ?_
  · intro e he _
    have := (s37_color_eq a u B F Qof hk e g0 he).1
    have h3 := e.2.2.2.1
    rw [this] at h3; exact h3
  · intro e e' he he' hL hL' hQ
    have h1 := (s37_color_eq a u B F Qof hk e g0 he).1
    have h1' := (s37_color_eq a u B F Qof hk e' g0 he').1
    have hS := s37_L_ne u B F x e hL
    have hS' := s37_L_ne u B F x e' hL'
    obtain ⟨⟨m, Q, S⟩, _⟩ := e
    obtain ⟨⟨m', Q', S'⟩, _⟩ := e'
    simp only at h1 h1' hS hS' hQ
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    subst hQ
    exact ⟨h1.trans h1'.symm, rfl, hS.symm.trans hS'⟩

/-- Same, refined by the number of ones on `Q`. -/
theorem s37_degL_count2 (a : ℝ) (u : ℕ) (B : Finset (Fin k)) (F : ℕ → Finset (Finset (Fin k)))
    (Qof : Finset (Fin k) → Finset (Fin k)) (hk : 0 < k) (g0 : s37Mid u B F) (x : BinStr k) :
    ((s37circ a u B F Qof).part ((s37circ a u B F Qof).color g0)).degLAt x ≤
      ((F g0.1.1.val).filter fun Q => (s37X x ∩ Q).card = (g0.1.2.2 ∩ g0.1.2.1).card).card := by
  refine s37_degLAt_le _ _ _ _ (fun e : s37Mid u B F => e.1.2.1) ?_ ?_
  · intro e he hL
    have := s37_color_eq a u B F Qof hk e g0 he
    have h3 := e.2.2.2.1
    rw [this.1] at h3
    rw [mem_filter]
    refine ⟨h3, ?_⟩
    rw [← this.2]
    have hS := s37_L_ne u B F x e hL
    show (s37X x ∩ e.1.2.1).card = (e.1.2.2 ∩ e.1.2.1).card
    rw [← hS, inter_assoc, union_inter_cancel_right]
  · intro e e' he he' hL hL' hQ
    have h1 := (s37_color_eq a u B F Qof hk e g0 he).1
    have h1' := (s37_color_eq a u B F Qof hk e' g0 he').1
    have hS := s37_L_ne u B F x e hL
    have hS' := s37_L_ne u B F x e' hL'
    obtain ⟨⟨m, Q, S⟩, _⟩ := e
    obtain ⟨⟨m', Q', S'⟩, _⟩ := e'
    simp only at h1 h1' hS hS' hQ
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    subst hQ
    exact ⟨h1.trans h1'.symm, rfl, hS.symm.trans hS'⟩

/-- strings vanishing on `B` -/
def s37Z (B : Finset (Fin k)) : Finset (BinStr k) := univ.filter fun z => ∀ i ∈ B, z i = false

theorem s37_Z_card (B : Finset (Fin k)) : (s37Z B).card = 2 ^ (Bᶜ).card := by
  classical
  rw [← card_powerset]
  refine card_nbij' (fun z => s37X z) (fun W i => decide (i ∈ W)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [s37Z, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
    simp only [coe_powerset, Set.mem_preimage, mem_coe, Set.mem_powerset_iff]
    intro i hi
    rw [coe_compl, Set.mem_compl_iff, mem_coe]
    intro hB; have := hz i hB; simp [s37X, this] at hi
  · intro W hW
    simp only [coe_powerset, Set.mem_preimage, mem_coe, Set.mem_powerset_iff] at hW
    simp only [s37Z, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    intro i hi
    have : i ∉ W := fun h => by have := hW h; simp [hi] at this
    simp [this]
  · intro z _; funext i; simp [s37X]
  · intro W _; ext i; simp [s37X]

theorem s37_Z_count (B Q : Finset (Fin k)) (hQ : Q ⊆ Bᶜ) (x : BinStr k) (t : ℕ) :
    ((s37Z B).filter fun z => (s37X (xorStr x z) ∩ Q).card = t).card ≤
      Q.card.choose t * 2 ^ (Bᶜ \ Q).card := by
  classical
  rw [← card_powersetCard, ← card_powerset, ← card_product]
  refine card_le_card_of_injOn (fun z => (s37X (xorStr x z) ∩ Q, s37X z ∩ (Bᶜ \ Q))) ?_ ?_
  · intro z hz
    simp only [s37Z, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard, mem_powerset]
    exact ⟨⟨inter_subset_right, hz.2⟩, inter_subset_right⟩
  · intro z1 h1 z2 h2 he
    simp only [s37Z, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
    simp only [Prod.mk.injEq] at he
    funext i
    by_cases hB : i ∈ B
    · rw [h1.1 i hB, h2.1 i hB]
    by_cases hi : i ∈ Q
    · have := congrArg (fun S => i ∈ S) he.1
      simp only [s37X, xorStr, mem_inter, mem_filter, mem_univ, true_and, hi, and_true] at this
      cases hx : x i <;> cases h1i : z1 i <;> cases h2i : z2 i <;> simp_all
    · have := congrArg (fun S => i ∈ S) he.2
      simp only [s37X, mem_inter, mem_filter, mem_univ, true_and, mem_sdiff, mem_compl, hB, hi,
        not_false_eq_true, and_self, and_true] at this
      cases h1i : z1 i <;> cases h2i : z2 i <;> simp_all

theorem s37_sum_degL (a : ℝ) (u : ℕ) (B : Finset (Fin k)) (F : ℕ → Finset (Finset (Fin k)))
    (Qof : Finset (Fin k) → Finset (Fin k)) (hk : 0 < k)
    (hF : ∀ m, F m ⊆ (Bᶜ).powersetCard (2 * m)) (g0 : s37Mid u B F) (x : BinStr k) :
    ∑ z ∈ s37Z B,
        ((s37circ a u B F Qof).part ((s37circ a u B F Qof).color g0)).degLAt (xorStr x z) ≤
      (F g0.1.1.val).card * ((2 * g0.1.1.val).choose (g0.1.2.2 ∩ g0.1.2.1).card *
        2 ^ ((Bᶜ).card - 2 * g0.1.1.val)) := by
  classical
  set m0 := g0.1.1.val
  set t0 := (g0.1.2.2 ∩ g0.1.2.1).card
  calc ∑ z ∈ s37Z B, ((s37circ a u B F Qof).part ((s37circ a u B F Qof).color g0)).degLAt
          (xorStr x z)
        ≤ ∑ z ∈ s37Z B, ((F m0).filter fun Q => (s37X (xorStr x z) ∩ Q).card = t0).card :=
          sum_le_sum fun z _ => s37_degL_count2 a u B F Qof hk g0 _
    _ = ∑ Q ∈ F m0, ((s37Z B).filter fun z => (s37X (xorStr x z) ∩ Q).card = t0).card := by
          simp only [card_filter]; exact sum_comm
    _ ≤ ∑ _Q ∈ F m0, (2 * m0).choose t0 * 2 ^ ((Bᶜ).card - 2 * m0) := by
          refine sum_le_sum fun Q hQ => ?_
          have hQ' := mem_powersetCard.1 (hF m0 hQ)
          have := s37_Z_count B Q hQ'.1 x t0
          rwa [card_sdiff_of_subset hQ'.1, hQ'.2] at this
    _ = _ := by rw [sum_const, smul_eq_mul]

def s37T1 (B : Finset (Fin k)) (y : QueryStr k) : Finset (Finset (Fin k)) :=
  B.powerset.filter fun s => ∀ i ∈ B, y i ≠ none → y i = some (decide (i ∈ s))

theorem s37_T1_card (B : Finset (Fin k)) (y : QueryStr k) :
    (s37T1 B y).card ≤ 2 ^ (B \ specified y).card := by
  classical
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun s => s \ specified y) ?_ ?_
  · intro s hs
    simp only [s37T1, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hs
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
    exact sdiff_subset_sdiff hs.1 le_rfl
  · intro s1 h1 s2 h2 he
    simp only [s37T1, coe_filter, mem_powerset, Set.mem_ofPred_eq] at h1 h2
    simp only at he
    ext i
    by_cases hB : i ∈ B
    · by_cases hy : y i = none
      · have := congrArg (fun S => i ∈ S) he
        simp [specified, hy] at this; exact this
      · have e1 := h1.2 i hB hy; have e2 := h2.2 i hB hy
        rw [e1] at e2
        simp only [Option.some.injEq, decide_eq_decide] at e2
        exact e2
    · exact ⟨fun h => absurd (h1.1 h) hB, fun h => absurd (h2.1 h) hB⟩

def s37T3 (Qof : Finset (Fin k) → Finset (Fin k)) (A1 W : Finset (Fin k)) (t0 : ℕ) :
    Finset (Finset (Fin k)) :=
  (Qof (A1 ∪ W)).powerset.filter fun s => A1 ∪ W ⊆ s ∧ s.card = t0

theorem s37_T3_card (Qof : Finset (Fin k) → Finset (Fin k)) (A1 W : Finset (Fin k)) (t0 m0 : ℕ)
    (hsub : A1 ∪ W ⊆ Qof (A1 ∪ W)) (hc : (Qof (A1 ∪ W)).card = 2 * m0)
    (hU : (A1 ∪ W).card = m0) :
    (s37T3 Qof A1 W t0).card ≤ m0.choose (t0 - m0) := by
  classical
  have : ((Qof (A1 ∪ W)) \ (A1 ∪ W)).card = m0 := by
    rw [card_sdiff_of_subset hsub, hc, hU]; omega
  rw [show m0.choose (t0 - m0) = (((Qof (A1 ∪ W)) \ (A1 ∪ W)).powersetCard (t0 - m0)).card by
    rw [card_powersetCard, this]]
  refine card_le_card_of_injOn (fun s => s \ (A1 ∪ W)) ?_ ?_
  · intro s hs
    simp only [s37T3, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hs
    rw [mem_coe, mem_powersetCard]
    refine ⟨sdiff_subset_sdiff hs.1 le_rfl, ?_⟩
    rw [card_sdiff_of_subset hs.2.1, hs.2.2, hU]
  · intro s1 h1 s2 h2 he
    simp only [s37T3, coe_filter, mem_powerset, Set.mem_ofPred_eq] at h1 h2
    simp only at he
    rw [← sdiff_union_of_subset h1.2.1, ← sdiff_union_of_subset h2.2.1, he]

theorem s37_degR_count (a : ℝ) (u : ℕ) (B : Finset (Fin k)) (F : ℕ → Finset (Finset (Fin k)))
    (Qof : Finset (Fin k) → Finset (Fin k)) (hk : 0 < k)
    (hF : ∀ m, F m ⊆ (Bᶜ).powersetCard (2 * m))
    (hQ : ∀ U : Finset (Fin k), U ⊆ Bᶜ → u ≤ U.card → U.card ≤ 2 * u →
      Qof U ∈ F U.card ∧ U ⊆ Qof U)
    (g0 : s37Mid u B F) (y : structuredCols k a B) (h1 : (s37A1 B y.1).card = u)
    (h0 : (s37A0 B y.1).card = u) :
    ((s37circ a u B F Qof).part ((s37circ a u B F Qof).color g0)).degRAt y ≤
      2 ^ (B \ specified y.1).card * (u.choose (g0.1.1.val - u) *
        g0.1.1.val.choose ((g0.1.2.2 ∩ g0.1.2.1).card - g0.1.1.val)) := by
  classical
  set m0 := g0.1.1.val with hm0
  set t0 := (g0.1.2.2 ∩ g0.1.2.1).card with ht0
  set A1 := s37A1 B y.1
  set A0 := s37A0 B y.1
  have hm0r : u ≤ m0 ∧ m0 ≤ 2 * u := ⟨g0.2.1, g0.2.2.1⟩
  let T2 := A0.powersetCard (m0 - u)
  let T := s37T1 B y.1 ×ˢ (T2.biUnion fun W => ({Qof (A1 ∪ W)} : Finset (Finset (Fin k))) ×ˢ
    s37T3 Qof A1 W t0)
  have hW_facts : ∀ W ∈ T2, A1 ∪ W ⊆ Qof (A1 ∪ W) ∧ (Qof (A1 ∪ W)).card = 2 * m0 ∧
      (A1 ∪ W).card = m0 := by
    intro W hW
    rw [mem_powersetCard] at hW
    have hUc : (A1 ∪ W).card = m0 := by
      rw [card_union_of_disjoint (disjoint_of_subset_right hW.1 (s37_A1_disj B y.1)), h1, hW.2]
      omega
    have hUB : A1 ∪ W ⊆ Bᶜ := by
      intro i hi; rw [mem_compl]
      rcases mem_union.1 hi with h | h
      · exact (mem_filter.1 h).2.1
      · exact (mem_filter.1 (hW.1 h)).2.1
    obtain ⟨hq1, hq2⟩ := hQ _ hUB (by omega) (by omega)
    rw [hUc] at hq1
    exact ⟨hq2, (mem_powersetCard.1 (hF m0 hq1)).2, hUc⟩
  calc ((s37circ a u B F Qof).part ((s37circ a u B F Qof).color g0)).degRAt y ≤ T.card := by
        refine s37_degRAt_le _ _ _ _ (fun e : s37Mid u B F =>
          (e.1.2.2 ∩ B, e.1.2.1, e.1.2.2 ∩ e.1.2.1)) ?_ ?_
        · intro e he hR
          have hc := s37_color_eq a u B F Qof hk e g0 he
          change s37fB B e.1.2.2 y.1 * ∑ W ∈ A0.powerset, s37c u B F Qof e y.1 W ≠ 0 at hR
          have hfB := left_ne_zero_of_mul hR
          obtain ⟨W, hW, hcW⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hR)
          have hcc : Qof (A1 ∪ W) = e.1.2.1 ∧ (A1 ∪ W).card = e.1.1.val ∧ A1 ∪ W ⊆ e.1.2.2 := by
            by_contra h; exact hcW (by unfold s37c; rw [if_neg h])
          have hWT2 : W ∈ T2 := by
            rw [mem_powersetCard]
            refine ⟨mem_powerset.1 hW, ?_⟩
            have := hcc.2.1
            rw [card_union_of_disjoint (disjoint_of_subset_right (mem_powerset.1 hW)
              (s37_A1_disj B y.1)), h1, hc.1] at this
            omega
          obtain ⟨hsub, -, -⟩ := hW_facts W hWT2
          simp only [T, mem_product, mem_biUnion, mem_singleton]
          refine ⟨?_, W, hWT2, hcc.1.symm, ?_⟩
          · simp only [s37T1, mem_filter, mem_powerset]
            refine ⟨inter_subset_right, fun i hi hy => ?_⟩
            have hfac : P1 (decide (i ∈ e.1.2.2)) (y.1 i) ≠ 0 :=
              (prod_ne_zero_iff.1 hfB) i hi
            obtain ⟨c, hcy⟩ := Option.ne_none_iff_exists'.1 hy
            rw [hcy] at hfac ⊢
            simp only [P1] at hfac
            split_ifs at hfac with hh
            · simp [hh, hi]
            · exact absurd rfl hfac
          · simp only [s37T3, mem_filter, mem_powerset]
            refine ⟨by rw [hcc.1]; exact inter_subset_right, ?_, hc.2⟩
            rw [hcc.1] at hsub
            exact subset_inter hcc.2.2 hsub
        · intro e e' he he' _ _ hf
          have h1e := (s37_color_eq a u B F Qof hk e g0 he).1
          have h1e' := (s37_color_eq a u B F Qof hk e' g0 he').1
          obtain ⟨⟨m, Q, S⟩, hp⟩ := e
          obtain ⟨⟨m', Q', S'⟩, hp'⟩ := e'
          simp only [Prod.mk.injEq] at hf h1e h1e'
          obtain ⟨hB, hQQ, hSQ⟩ := hf
          apply Subtype.ext
          simp only [Prod.mk.injEq]
          subst hQQ
          refine ⟨h1e.trans h1e'.symm, rfl, ?_⟩
          have hs1 : S = (S ∩ B) ∪ (S ∩ Q) := by
            rw [← inter_union_distrib_left]; exact (inter_eq_left.2 hp.2.2.2.1).symm
          have hs2 : S' = (S' ∩ B) ∪ (S' ∩ Q) := by
            rw [← inter_union_distrib_left]; exact (inter_eq_left.2 hp'.2.2.2.1).symm
          rw [hs1, hs2, hB, hSQ]
    _ ≤ (s37T1 B y.1).card * (T2.card * m0.choose (t0 - m0)) := by
        rw [card_product]
        refine Nat.mul_le_mul_left _ (card_biUnion_le.trans ?_)
        calc ∑ W ∈ T2, (({Qof (A1 ∪ W)} : Finset (Finset (Fin k))) ×ˢ s37T3 Qof A1 W t0).card
            ≤ ∑ _W ∈ T2, m0.choose (t0 - m0) := by
              refine sum_le_sum fun W hW => ?_
              rw [card_product, card_singleton, one_mul]
              obtain ⟨h1', h2', h3'⟩ := hW_facts W hW
              exact s37_T3_card Qof A1 W t0 m0 h1' h2' h3'
          _ = _ := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := by
        have hT2 : T2.card = u.choose (m0 - u) := by
          simp only [T2, card_powersetCard]
          rw [h0]
        exact Nat.mul_le_mul (s37_T1_card B y.1) (by rw [hT2])

end S37D
end SubsetSumPartialMatch.SubsetSum


namespace SubsetSumPartialMatch.SubsetSum

open Finset

theorem s37_Fbound {k N m : ℕ} (hk : 0 < k) (hN : N ≤ k) (hm : 2 * m ≤ N) {Fc : ℝ}
    (hF : Fc ≤ ((N : ℝ) + 1) * (N.choose m : ℝ) / ((2 * m).choose m : ℝ) + 1) :
    Fc ≤ ((k : ℝ) + 1) ^ 3 *
      (2 : ℝ) ^ ((hgen ((N : ℝ) / k) ((m : ℝ) / k) - 2 * ((m : ℝ) / k)) * k) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hc2 : (0 : ℝ) < ((2 * m).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc12 : ((2 * m).choose m : ℝ) ≤ (N.choose m : ℝ) := by
    exact_mod_cast Nat.choose_le_choose m hm
  have hc2' : (4 : ℝ) ^ m ≤ (2 * m + 1) * ((2 * m).choose m : ℝ) := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_central_binom m
  set c1 : ℝ := (N.choose m : ℝ)
  set c2 : ℝ := ((2 * m).choose m : ℝ)
  have hc1 := s37_choose_le_hgen_scaled (le_trans (by omega) hm : m ≤ N) hk
  set H := hgen ((N : ℝ) / k) ((m : ℝ) / k)
  have hexp : (2 : ℝ) ^ ((H - 2 * ((m : ℝ) / k)) * k) = (2 : ℝ) ^ (H * k) / 4 ^ m := by
    rw [show (H - 2 * ((m : ℝ) / k)) * k = H * k - 2 * m by field_simp, Real.rpow_sub (by norm_num),
      show (4 : ℝ) ^ m = (2 : ℝ) ^ ((2 * m : ℕ) : ℝ) by
        rw [Real.rpow_natCast, pow_mul]; norm_num]
    push_cast; ring_nf
  rw [hexp]
  have h4 : (0 : ℝ) < 4 ^ m := by positivity
  have step1 : Fc ≤ ((N : ℝ) + 2) * c1 / c2 := by
    have : 1 ≤ c1 / c2 := by rw [le_div_iff₀ hc2]; linarith
    calc Fc ≤ ((N : ℝ) + 1) * c1 / c2 + 1 := hF
      _ ≤ ((N : ℝ) + 1) * c1 / c2 + c1 / c2 := by linarith
      _ = _ := by ring
  have step2 : ((N : ℝ) + 2) * c1 / c2 ≤ ((N : ℝ) + 2) * (2 * m + 1) * c1 / 4 ^ m := by
    rw [div_le_div_iff₀ hc2 h4]
    have : 0 ≤ ((N : ℝ) + 2) * c1 := by positivity
    nlinarith
  have hNk : ((N : ℝ) + 2) * (2 * m + 1) ≤ ((k : ℝ) + 1) ^ 3 := by
    have h1 : (N : ℝ) ≤ k := by exact_mod_cast hN
    have h2 : (2 * (m : ℝ)) ≤ k := by exact_mod_cast (le_trans hm hN)
    have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h5 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h6 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc ((N : ℝ) + 2) * (2 * m + 1) ≤ ((k : ℝ) + 2) * (k + 1) := by
          apply mul_le_mul <;> linarith
      _ ≤ _ := by
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k + 1) (by nlinarith : (0 : ℝ) ≤ k * k + k - 1)]
  calc Fc ≤ ((N : ℝ) + 2) * (2 * m + 1) * c1 / 4 ^ m := step1.trans step2
    _ ≤ ((k : ℝ) + 1) ^ 3 * ((2 : ℝ) ^ (H * k) / 4 ^ m) := by
      rw [mul_div_assoc]
      apply mul_le_mul hNk (div_le_div_of_nonneg_right hc1 h4.le) (by positivity) (by positivity)

theorem s37_sup_le_real {ι : Type} (s : Finset ι) (f : ι → ℕ) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ i ∈ s, (f i : ℝ) ≤ R) : ((s.sup f : ℕ) : ℝ) ≤ R := by
  have : s.sup f ≤ ⌊R⌋₊ := Finset.sup_le fun i hi => Nat.le_floor (h i hi)
  exact (Nat.cast_le.2 this).trans (Nat.floor_le hR)

theorem s37_offAverage_le {k : ℕ} (B : Finset (Fin k)) (f : BinStr k → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (h : ∑ z ∈ s37Z B, f z ≤ M * (s37Z B).card) : offAverage B f ≤ M := by
  show (∑ z ∈ s37Z B, f z) / ((s37Z B).card : ℝ) ≤ M
  rcases Nat.eq_zero_or_pos (s37Z B).card with h0 | h0
  · rw [h0]; simp [hM]
  · rw [div_le_iff₀ (by exact_mod_cast h0)]; exact h

theorem s37_mem_colors {I J Z : Type} (C : ColoredCircuit I J Z) (ζ : Z) (h : ζ ∈ C.colors) :
    ∃ g, C.color g = ζ := by
  obtain ⟨g, -, hg⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).1 h
  exact ⟨g, hg⟩

theorem s37_k0 (a b : ℝ) (ha : 0 < a) (B : Finset (Fin 0)) :
    ∃ C : ColoredCircuit (BinStr 0) (structuredCols 0 a B) (ℝ × ℝ),
      C.toLinCircuit.Computes (pmRestrict (structuredCols 0 a B)) ∧
      ∀ ζ ∈ C.colors, ζ ∈ colorDomain a ∧ (∃ u : ℕ, ζ.1 * (0 : ℕ) = u) ∧
        (∃ v : ℕ, ζ.2 * (0 : ℕ) = v) ∧
        ((C.part ζ).degL : ℝ) ≤
          (((0 : ℕ) : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((hgen (1 - b) ζ.1 - 2 * ζ.1) * (0 : ℕ)) ∧
        (∀ x : BinStr 0, offAverage B (fun z => ((C.part ζ).degLAt (xorStr x z) : ℝ)) ≤
          (((0 : ℕ) : ℝ) + 1) ^ 3 *
            (2 : ℝ) ^ ((hgen (1 - b) ζ.1 + hgen (2 * ζ.1) ζ.2 - 4 * ζ.1) * (0 : ℕ))) ∧
        ((C.part ζ).degR : ℝ) ≤
          (2 : ℝ) ^ ((b - 1 / 2 + 2 * a + hgen a (ζ.1 - a) + hgen ζ.1 (ζ.2 - ζ.1)) * (0 : ℕ)) := by
  let C : ColoredCircuit (BinStr 0) (structuredCols 0 a B) (ℝ × ℝ) :=
    { Mid := Unit, midFintype := inferInstance, L := fun _ _ => 1, R := fun _ _ => 1,
      color := fun _ => (a, a) }
  refine ⟨C, ?_, ?_⟩
  · simp only [LinCircuit.Computes]
    ext x y
    rw [Matrix.mul_apply]
    simp [C, pmRestrict, pmEntry]
  · intro ζ hζ
    obtain ⟨g, rfl⟩ := s37_mem_colors C ζ hζ
    have hL : ∀ x, (C.part (C.color g)).degLAt x ≤ 1 := fun x => by
      have := s37_degLAt_le C (C.color g) x ({()} : Finset Unit) (fun _ => ()) (by simp)
        (fun e e' _ _ _ _ _ => Subsingleton.elim e e')
      simpa using this
    have hR : ∀ y, (C.part (C.color g)).degRAt y ≤ 1 := fun y => by
      have := s37_degRAt_le C (C.color g) y ({()} : Finset Unit) (fun _ => ()) (by simp)
        (fun e e' _ _ _ _ _ => Subsingleton.elim e e')
      simpa using this
    simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, zero_add, one_pow, one_mul]
    refine ⟨⟨le_rfl, by simp [C]; linarith, le_rfl, by simp [C]; linarith⟩, ⟨0, by simp⟩,
      ⟨0, by simp⟩, ?_, ?_, ?_⟩
    · exact s37_sup_le_real _ _ _ zero_le_one fun x _ => by exact_mod_cast hL x
    · intro x
      refine s37_offAverage_le B _ 1 zero_le_one ?_
      rw [one_mul, ← nsmul_one, ← sum_const]
      exact sum_le_sum fun z _ => by exact_mod_cast hL _
    · exact s37_sup_le_real _ _ _ zero_le_one fun y _ => by exact_mod_cast hR y

theorem s37_spec_card {k : ℕ} (B : Finset (Fin k)) (y : QueryStr k) :
    (B \ specified y).card + (specified y).card = B.card + (s37A1 B y).card + (s37A0 B y).card := by
  classical
  have e1 := card_sdiff_add_card_inter B (specified y)
  have e2 := card_sdiff_add_card_inter (specified y) B
  have e3 : specified y \ B = s37A1 B y ∪ s37A0 B y := by
    ext i
    simp only [specified, s37A1, s37A0, mem_sdiff, mem_filter, mem_univ, true_and, mem_union]
    rcases y i with _ | bb
    · simp
    · cases bb <;> simp
  rw [e3, card_union_of_disjoint (s37_A1_disj B y), inter_comm] at e2
  omega

theorem s37_main : ∃ c : ℕ, ∀ (k : ℕ) (a b : ℝ), Even k → 0 < a → 0 < b →
      (∃ u : ℕ, a * k = u) → (∃ v : ℕ, b * k = v) → 4 * a * k ≤ k - b * k →
      ∀ B : Finset (Fin k), (B.card : ℝ) = b * k →
        ∃ C : ColoredCircuit (BinStr k) (structuredCols k a B) (ℝ × ℝ),
          C.toLinCircuit.Computes (pmRestrict (structuredCols k a B)) ∧
          ∀ ζ ∈ C.colors, ζ ∈ colorDomain a ∧ (∃ u : ℕ, ζ.1 * k = u) ∧ (∃ v : ℕ, ζ.2 * k = v) ∧
            ((C.part ζ).degL : ℝ) ≤
              ((k : ℝ) + 1) ^ c * (2 : ℝ) ^ ((hgen (1 - b) ζ.1 - 2 * ζ.1) * k) ∧
            (∀ x : BinStr k, offAverage B (fun z => ((C.part ζ).degLAt (xorStr x z) : ℝ)) ≤
              ((k : ℝ) + 1) ^ c *
                (2 : ℝ) ^ ((hgen (1 - b) ζ.1 + hgen (2 * ζ.1) ζ.2 - 4 * ζ.1) * k)) ∧
            ((C.part ζ).degR : ℝ) ≤
              (2 : ℝ) ^ ((b - 1 / 2 + 2 * a + hgen a (ζ.1 - a) + hgen ζ.1 (ζ.2 - ζ.1)) * k) := by
  refine ⟨3, ?_⟩
  intro k a b _hke ha _hb ⟨u, hu⟩ ⟨v, hv⟩ h4 B hB
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact s37_k0 a b ha B
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hBv : B.card = v := by exact_mod_cast hB.trans hv
  have hvk : v ≤ k := hBv ▸ (card_le_univ B).trans (by simp)
  set N := k - v with hNdef
  have hNr : (N : ℝ) = k - v := by rw [hNdef, Nat.cast_sub hvk]
  have hBc : (Bᶜ).card = N := by rw [card_compl, Fintype.card_fin, hBv]
  have h4u : 4 * u ≤ N := by
    have : ((4 * u : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [hNr]; push_cast; rw [← hu, ← hv]; linarith
    exact_mod_cast this
  have hNk : N ≤ k := Nat.sub_le k v
  have hfam : ∀ m : ℕ, ∃ F : Finset (Finset (Fin k)), F ⊆ (Bᶜ).powersetCard (2 * m) ∧
      (2 * m ≤ N → (∀ U ⊆ Bᶜ, U.card = m → ∃ Q ∈ F, U ⊆ Q) ∧
        (F.card : ℝ) ≤ ((N : ℝ) + 1) * (N.choose m : ℝ) / ((2 * m).choose m : ℝ) + 1) := by
    intro m
    by_cases h : 2 * m ≤ N
    · obtain ⟨F, h1, h2, h3⟩ := s37_covering Bᶜ m (by rw [hBc]; exact h)
      exact ⟨F, h1, fun _ => ⟨h2, by rw [← hBc]; exact h3⟩⟩
    · exact ⟨∅, empty_subset _, fun h' => absurd h' h⟩
  choose F hF using hfam
  have hQex : ∀ U : Finset (Fin k), ∃ Q, U ⊆ Bᶜ → u ≤ U.card → U.card ≤ 2 * u →
      Q ∈ F U.card ∧ U ⊆ Q := by
    intro U
    by_cases h : U ⊆ Bᶜ ∧ u ≤ U.card ∧ U.card ≤ 2 * u
    · obtain ⟨Q, hQ, hUQ⟩ := ((hF U.card).2 (by omega)).1 U h.1 rfl
      exact ⟨Q, fun _ _ _ => ⟨hQ, hUQ⟩⟩
    · exact ⟨∅, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose Qof hQof using hQex
  have hFsub : ∀ m, F m ⊆ (Bᶜ).powersetCard (2 * m) := fun m => (hF m).1
  have hy1 : ∀ y : structuredCols k a B, (s37A1 B y.1).card = u := fun y => by
    have := y.2.2.1; exact_mod_cast this.trans hu
  have hy0 : ∀ y : structuredCols k a B, (s37A0 B y.1).card = u := fun y => by
    have := y.2.2.2; exact_mod_cast this.trans hu
  refine ⟨s37circ a u B F Qof, ?_, ?_⟩
  · simp only [LinCircuit.Computes]
    ext x y
    rw [Matrix.mul_apply]
    exact s37_prod u B F Qof hQof y.1 (hy1 y) (hy0 y) x
  intro ζ hζ
  obtain ⟨g0, rfl⟩ := s37_mem_colors _ ζ hζ
  set m0 := g0.1.1.val with hm0def
  set t0 := (g0.1.2.2 ∩ g0.1.2.1).card with ht0def
  have hm0 : u ≤ m0 ∧ m0 ≤ 2 * u := ⟨g0.2.1, g0.2.2.1⟩
  have hQ0 : g0.1.2.1 ∈ F m0 := g0.2.2.2.1
  have hQ0c : g0.1.2.1.card = 2 * m0 := (mem_powersetCard.1 (hFsub m0 hQ0)).2
  have ht0 : m0 ≤ t0 := g0.2.2.2.2.2
  have ht0' : t0 ≤ 2 * m0 := hQ0c ▸ card_le_card inter_subset_right
  have e1 : ((s37circ a u B F Qof).color g0).1 = (m0 : ℝ) / k := rfl
  have e2 : ((s37circ a u B F Qof).color g0).2 = (t0 : ℝ) / k := rfl
  have har : a = (u : ℝ) / k := by rw [← hu]; field_simp
  have h1b : 1 - b = (N : ℝ) / k := by
    rw [hNr, show b = (v : ℝ) / k by rw [← hv]; field_simp]; field_simp
  have h2m : 2 * m0 ≤ N := by omega
  have hFc := s37_Fbound hk hNk h2m ((hF m0).2 h2m).2
  rw [e1, e2]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨m0, by field_simp⟩, ⟨t0, by field_simp⟩, ?_, ?_, ?_⟩
  · show a ≤ (m0 : ℝ) / k
    rw [har]; gcongr; exact_mod_cast hm0.1
  · show (m0 : ℝ) / k ≤ 2 * a
    rw [har, ← mul_div_assoc]; gcongr; exact_mod_cast hm0.2
  · show (m0 : ℝ) / k ≤ (t0 : ℝ) / k
    gcongr
  · show (t0 : ℝ) / k ≤ 2 * ((m0 : ℝ) / k)
    rw [← mul_div_assoc]; gcongr; exact_mod_cast ht0'
  · -- left degree
    rw [h1b]
    refine s37_sup_le_real _ _ _ (by positivity) fun x _ => ?_
    exact (Nat.cast_le.2 (s37_degL_count a u B F Qof hk g0 x)).trans hFc
  · -- averaged left degree
    intro x
    rw [h1b]
    refine s37_offAverage_le B _ _ (by positivity) ?_
    have hsum := s37_sum_degL a u B F Qof hk hFsub g0 x
    rw [hBc] at hsum
    have hZ : ((s37Z B).card : ℝ) = 2 ^ N := by rw [s37_Z_card, hBc]; norm_num
    have hC2 := s37_choose_le_hgen_scaled ht0' hk
    push_cast at hC2
    rw [hZ]
    calc ∑ z ∈ s37Z B, ((((s37circ a u B F Qof).part ((s37circ a u B F Qof).color g0)).degLAt
            (xorStr x z) : ℕ) : ℝ)
        = ((∑ z ∈ s37Z B, ((s37circ a u B F Qof).part ((s37circ a u B F Qof).color g0)).degLAt
            (xorStr x z) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((F m0).card : ℝ) * (((2 * m0).choose t0 : ℕ) : ℝ) * 2 ^ (N - 2 * m0) := by
          rw [mul_assoc]; exact_mod_cast hsum
      _ ≤ (((k : ℝ) + 1) ^ 3 *
            (2 : ℝ) ^ ((hgen ((N : ℝ) / k) ((m0 : ℝ) / k) - 2 * ((m0 : ℝ) / k)) * k)) *
            (2 : ℝ) ^ (hgen (2 * (m0 : ℝ) / k) ((t0 : ℝ) / k) * k) * 2 ^ (N - 2 * m0) := by
          gcongr
      _ = ((k : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((hgen ((N : ℝ) / k) ((m0 : ℝ) / k) +
            hgen (2 * ((m0 : ℝ) / k)) ((t0 : ℝ) / k) - 4 * ((m0 : ℝ) / k)) * k) * 2 ^ N := by
          have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 2 * m0) * (2 : ℝ) ^ ((2 * m0 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast, ← pow_add]; congr 1; omega
          rw [hpow, mul_div_assoc]
          set H1 := hgen ((N : ℝ) / k) ((m0 : ℝ) / k)
          set H2 := hgen (2 * ((m0 : ℝ) / k)) ((t0 : ℝ) / k)
          have : (H1 + H2 - 4 * ((m0 : ℝ) / k)) * k =
              (H1 - 2 * ((m0 : ℝ) / k)) * k + H2 * k - ((2 * m0 : ℕ) : ℝ) := by
            push_cast; field_simp; ring
          rw [this, Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num)]
          field_simp
  · -- right degree
    refine s37_sup_le_real _ _ _ (by positivity) fun y _ => ?_
    have hc := s37_degR_count a u B F Qof hk hFsub hQof g0 y (hy1 y) (hy0 y)
    have hsp := s37_spec_card B y.1
    rw [hy1 y, hy0 y, hBv] at hsp
    have hspec : 2 * (specified y.1).card = k := y.2.1
    have hn1 : (((B \ specified y.1).card : ℕ) : ℝ) = (b - 1 / 2 + 2 * a) * k := by
      have : (((B \ specified y.1).card : ℕ) : ℝ) + (specified y.1).card = v + u + u := by
        exact_mod_cast hsp
      have h2 : (2 : ℝ) * (specified y.1).card = k := by exact_mod_cast hspec
      rw [← hv, ← hu] at this
      linarith
    have hA := s37_choose_le_hgen_scaled (show m0 - u ≤ u by omega) hk
    have hB2 := s37_choose_le_hgen_scaled (show t0 - m0 ≤ m0 by omega) hk
    rw [Nat.cast_sub hm0.1, sub_div, ← har] at hA
    rw [Nat.cast_sub ht0, sub_div] at hB2
    refine (Nat.cast_le.2 hc).trans ?_
    push_cast
    rw [← Real.rpow_natCast, hn1]
    calc (2 : ℝ) ^ ((b - 1 / 2 + 2 * a) * k) * ((u.choose (m0 - u) : ℝ) *
          (m0.choose (t0 - m0) : ℝ))
        ≤ (2 : ℝ) ^ ((b - 1 / 2 + 2 * a) * k) * ((2 : ℝ) ^ (hgen a ((m0 : ℝ) / k - a) * k) *
          (2 : ℝ) ^ (hgen ((m0 : ℝ) / k) ((t0 : ℝ) / k - (m0 : ℝ) / k) * k)) := by
          gcongr
      _ = _ := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring

end SubsetSumPartialMatch.SubsetSum

open SubsetSumPartialMatch.SubsetSum

theorem solution :
    ∃ c : ℕ, ∀ (k : ℕ) (a b : ℝ), Even k → 0 < a → 0 < b →
      (∃ u : ℕ, a * k = u) → (∃ v : ℕ, b * k = v) → 4 * a * k ≤ k - b * k →
      ∀ B : Finset (Fin k), (B.card : ℝ) = b * k →
        ∃ C : ColoredCircuit (BinStr k) (structuredCols k a B) (ℝ × ℝ),
          C.toLinCircuit.Computes (pmRestrict (structuredCols k a B)) ∧
          ∀ ζ ∈ C.colors, ζ ∈ colorDomain a ∧ (∃ u : ℕ, ζ.1 * k = u) ∧ (∃ v : ℕ, ζ.2 * k = v) ∧
            ((C.part ζ).degL : ℝ) ≤
              ((k : ℝ) + 1) ^ c * (2 : ℝ) ^ ((hgen (1 - b) ζ.1 - 2 * ζ.1) * k) ∧
            (∀ x : BinStr k, offAverage B (fun z => ((C.part ζ).degLAt (xorStr x z) : ℝ)) ≤
              ((k : ℝ) + 1) ^ c *
                (2 : ℝ) ^ ((hgen (1 - b) ζ.1 + hgen (2 * ζ.1) ζ.2 - 4 * ζ.1) * k)) ∧
            ((C.part ζ).degR : ℝ) ≤
              (2 : ℝ) ^ ((b - 1 / 2 + 2 * a + hgen a (ζ.1 - a) + hgen ζ.1 (ζ.2 - ζ.1)) * k) :=
  s37_main
