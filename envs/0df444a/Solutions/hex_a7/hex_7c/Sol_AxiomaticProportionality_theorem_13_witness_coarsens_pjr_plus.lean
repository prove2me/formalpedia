-- Prove2me | solution 1 for AxiomaticProportionality.theorem_13_witness_coarsens_pjr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:00:39.966288+00:00
-- url     : https://prove2.me/submissions/e2b718df-978e-4f6b-8798-3afd879336b0

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a2.hex_d5.Def_AxiomaticProportionality_NaturalWitnesses

open AxiomaticProportionality


namespace AP_W

/-- The two-party instance `I3`: voters of `N'` approve `B`, the others approve `W \ B`
(or `B` if `W \ B = ∅`); candidates `W ∪ B`. -/
def I3 (I2 : Instance) (W B : Finset ℕ) (N' : Finset (Fin I2.n)) (hk : I2.k ≤ W.card) :
    Instance where
  n := I2.n
  n_pos := I2.n_pos
  C := W ∪ B
  A := fun j => if j ∈ N' then B else if W \ B = ∅ then B else W \ B
  A_subset := by
    intro j
    split_ifs
    · exact Finset.subset_union_right
    · exact Finset.subset_union_right
    · exact Finset.sdiff_subset.trans Finset.subset_union_left
  k := I2.k
  k_pos := I2.k_pos
  k_le_card := le_trans hk (Finset.card_le_card Finset.subset_union_left)

theorem I3_partyList (I2 : Instance) (W B : Finset ℕ) (N' : Finset (Fin I2.n))
    (hk : I2.k ≤ W.card) (hB : B.Nonempty) : (I3 I2 W B N' hk).IsPartyList := by
  by_cases hD : W \ B = ∅
  · refine ⟨{B}, ?_, ?_, ?_, ?_⟩
    · intro p hp; rw [Finset.mem_singleton] at hp; subst hp; exact hB
    · simp
    · have : W ⊆ B := Finset.sdiff_eq_empty_iff_subset.1 hD
      simp [I3, Finset.union_eq_right.2 this]
    · intro j; simp [I3, hD]
  · refine ⟨{B, W \ B}, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hB
      · exact Finset.nonempty_iff_ne_empty.2 hD
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact Finset.disjoint_sdiff
      · exact Finset.sdiff_disjoint
      · exact absurd rfl hxy
    · simp only [I3, Finset.biUnion_insert, Finset.singleton_biUnion, id]
      rw [Finset.union_sdiff_self_eq_union, Finset.union_comm]
    · intro j
      simp only [I3, hD, if_false]
      split_ifs <;> simp

/-- Core of Theorems 10 and 13. -/
theorem core (f : ProportionalityNotion) (w : WitnessFn) (hf : LowerQuotaExtension f)
    (hw : IsWitnessFunction f w) (I2 : Instance) (W : Finset ℕ) (hcomm : I2.IsCommittee W)
    (N' : Finset (Fin I2.n)) (hN' : N' ∈ w I2 W) (B : Finset ℕ) (hBN : ∀ j ∈ N', I2.A j = B)
    (c : ℕ) (hcB : c ∈ B)
    (hle : I2.k * N'.card / I2.n ≤ (W ∩ B).card) : False := by
  have hk : I2.k ≤ W.card := le_of_eq hcomm.2.symm
  set J := I3 I2 W B N' hk with hJ
  have hcommJ : J.IsCommittee W := ⟨Finset.subset_union_left, hcomm.2⟩
  -- W ∈ LQ(J)
  have hLQ : W ∈ J.LQ := by
    refine ⟨hcommJ, ?_⟩
    intro j
    by_cases hD : W \ B = ∅
    · have hWB : W ⊆ B := Finset.sdiff_eq_empty_iff_subset.1 hD
      have hAj : J.A j = B := by
        by_cases hj : j ∈ N'
        · exact if_pos hj
        · exact (if_neg hj).trans (if_pos hD)
      rw [hAj, Finset.inter_eq_left.2 hWB, hcomm.2]
      refine le_trans (min_le_left _ _) ?_
      have h1 : (J.partyVoters j).card ≤ J.n := by
        simpa using Finset.card_le_univ (J.partyVoters j)
      calc J.k * (J.partyVoters j).card / J.n ≤ J.k * J.n / J.n :=
            Nat.div_le_div_right (Nat.mul_le_mul_left _ h1)
        _ = J.k := Nat.mul_div_cancel _ J.n_pos
        _ = I2.k := rfl
    · by_cases hj : j ∈ N'
      · have hAj : J.A j = B := if_pos hj
        rw [hAj]
        refine le_trans (min_le_left _ _) ?_
        have hsub : J.partyVoters j ⊆ N' := by
          intro j' hj'
          simp only [Instance.partyVoters, Finset.mem_filter, Finset.mem_univ, true_and,
            hAj] at hj'
          by_contra hj'N
          have : J.A j' = W \ B := (if_neg hj'N).trans (if_neg hD)
          rw [this] at hj'
          have : c ∈ W \ B := by rw [hj']; exact hcB
          exact (Finset.mem_sdiff.1 this).2 hcB
        calc J.k * (J.partyVoters j).card / J.n ≤ J.k * N'.card / J.n :=
              Nat.div_le_div_right (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
          _ ≤ (W ∩ B).card := hle
      · have hAj : J.A j = W \ B := (if_neg hj).trans (if_neg hD)
        rw [hAj, Finset.inter_eq_right.2 Finset.sdiff_subset]
        exact min_le_right _ _
  have hfJ : W ∈ f J := by
    rw [hf J (I3_partyList I2 W B N' hk ⟨c, hcB⟩)]; exact hLQ
  -- local embedding I2 → J
  have hbu : N'.biUnion I2.A = N'.biUnion J.A := by
    apply Finset.biUnion_congr rfl
    intro j hj
    rw [hBN j hj]; exact (if_pos hj).symm
  have hrel : I2.relevant W N' = J.relevant W N' := by
    show W ∪ N'.biUnion I2.A = W ∪ N'.biUnion J.A
    exact congrArg (W ∪ ·) hbu
  have hemb : I2.LocallyEmbeds J N' W N' W := by
    refine ⟨rfl, hcomm, hcommJ, id, id, ?_, ?_, ?_, ?_, ?_⟩
    · exact Set.bijOn_id _
    · exact Set.injOn_id _
    · intro x hx; simpa [hrel] using hx
    · simp
    · intro j hj x _
      show x ∈ I2.A j ↔ x ∈ J.A j
      rw [hBN j hj, show J.A j = B from if_pos hj]
  have hNJ : N' ∈ w J W := hw.2.2 I2 J W W N' N' rfl hN' hemb
  have hempty : w J W = ∅ := (hw.2.1 J W hcommJ).1 hfJ
  rw [hempty] at hNJ
  exact hNJ

end AP_W

theorem solution (f : ProportionalityNotion) (w : WitnessFn)
    (hf : LowerQuotaExtension f) (hc : CohesivenessBased f w) (hp : MergeProofness f w) :
    Refines PJRPlus f := by
  intro I W hW
  have hW' : I.IsCommittee W ∧ I.PJRPlusCond W := hW
  obtain ⟨hcomm, hpjr⟩ := hW'
  by_contra hWf
  have hne : w I W ≠ ∅ := fun h => hWf ((hc.1.2.1 I W hcomm).2 h)
  obtain ⟨N', hN'⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨c, hc0⟩ := hc.2 I W hcomm hWf N' hN'
  have hc' : ∀ i ∈ N', c ∈ I.A i ∧ c ∉ W := fun i hi => Finset.mem_sdiff.1 (hc0 i hi)
  have hN'ne : N'.Nonempty := by
    rcases N'.eq_empty_or_nonempty with h | h
    · exact absurd (h ▸ hN') (hc.1.1 I W hcomm)
    · exact h
  obtain ⟨i0, hi0⟩ := hN'ne
  set P := N'.biUnion I.A with hP
  have hPC : P ⊆ I.C := Finset.biUnion_subset.2 (fun i _ => I.A_subset i)
  have hle : I.k * N'.card / I.n ≤ (W ∩ P).card := by
    rcases Nat.eq_zero_or_pos (I.k * N'.card / I.n) with h0 | hpos
    · omega
    · have hcard : N'.card ≤ I.n := by simpa using Finset.card_le_univ N'
      refine le_trans (hpjr _ hpos ?_ c ?_ N' ?_ ?_) (Finset.card_le_card ?_)
      · apply Nat.div_le_of_le_mul
        calc I.k * N'.card ≤ I.k * I.n := Nat.mul_le_mul_left _ hcard
          _ = I.n * I.k := Nat.mul_comm _ _
      · exact Finset.mem_sdiff.2 ⟨I.A_subset i0 (hc' i0 hi0).1, (hc' i0 hi0).2⟩
      · intro j hj
        simp only [Instance.supporters, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hc' j hj).1
      · exact Nat.div_mul_le_self _ _
      · intro x hx
        simp only [Instance.groupWinners, Finset.mem_biUnion, Finset.mem_inter] at hx
        obtain ⟨j, hj, hxA, hxW⟩ := hx
        exact Finset.mem_inter.2 ⟨hxW, Finset.mem_biUnion.2 ⟨j, hj, hxA⟩⟩
  have hA' : ∀ j, (if j ∈ N' then P else I.A j) ⊆ I.C := by
    intro j; split_ifs
    · exact hPC
    · exact I.A_subset j
  have hN2 : N' ∈ w (I.withProfile (fun j => if j ∈ N' then P else I.A j) hA') W := by
    refine hp.2 I W hcomm N' hN' _ hA' (fun j hj => if_neg hj) (fun j hj => ⟨?_, ?_⟩)
    · rw [if_pos hj]; exact Finset.subset_biUnion_of_mem I.A hj
    · rw [if_pos hj]
  exact AP_W.core f w hf hc.1 (I.withProfile (fun j => if j ∈ N' then P else I.A j) hA') W hcomm N' hN2 P (fun j hj => if_pos hj) c
    (Finset.mem_biUnion.2 ⟨i0, hi0, (hc' i0 hi0).1⟩) hle
