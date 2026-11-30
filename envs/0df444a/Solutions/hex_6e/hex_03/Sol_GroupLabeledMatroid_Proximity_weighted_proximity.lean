-- Prove2me | solution 1 for GroupLabeledMatroid.Proximity.weighted_proximity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:30:08.983792+00:00
-- url     : https://prove2.me/submissions/fb8850a8-a9ed-477b-b9a1-2fc53f03fb3c

import Theorems.hex_4e.hex_89.Thm_GroupLabeledMatroid_Proximity_block_label_count

open GroupLabeledMatroid.Proximity

namespace P2M_MAIN

variable {E G : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]

/-- Bases of `(M ↾ R) ／ J` when `R` contains a base and `J ⊆ R` is independent. -/
theorem minor_isBase_iff (M : Matroid E) (A0 R J X : Finset E) (hA0 : M.IsBase (A0 : Set E))
    (hA0R : A0 ⊆ R) (hRE : (R : Set E) ⊆ M.E) (hJ : M.Indep (J : Set E)) (hJR : J ⊆ R) :
    ((M.restrict (R : Set E)).contract (J : Set E)).IsBase (X : Set E) ↔
      M.IsBase ((X ∪ J : Finset E) : Set E) ∧ Disjoint X J ∧ X ⊆ R := by
  have hJ' : (M.restrict (R : Set E)).Indep (J : Set E) := by
    rw [Matroid.restrict_indep_iff]; exact ⟨hJ, by exact_mod_cast hJR⟩
  rw [hJ'.contract_isBase_iff, Matroid.isBase_restrict_iff hRE]
  constructor
  · rintro ⟨hb, hd⟩
    have hsub : ((X : Set E) ∪ J) ⊆ R := hb.subset
    have hbase : M.IsBase ((X : Set E) ∪ J) :=
      hA0.isBase_of_isBasis_superset (by exact_mod_cast hA0R) hb
    refine ⟨by push_cast; exact hbase, by exact_mod_cast hd, ?_⟩
    intro x hx
    have : x ∈ ((X : Set E) ∪ J) := Or.inl hx
    exact_mod_cast hsub this
  · rintro ⟨hb, hd, hXR⟩
    push_cast at hb
    refine ⟨hb.isBasis_of_subset hRE ?_, by exact_mod_cast hd⟩
    intro x hx
    rcases hx with hx | hx
    · exact_mod_cast hXR hx
    · exact_mod_cast hJR hx

theorem card_eq_of_isBase (M : Matroid E) (X Y : Finset E) (hX : M.IsBase (X : Set E))
    (hY : M.IsBase (Y : Set E)) : X.card = Y.card := by
  have h := hX.encard_eq_encard_of_isBase hY
  rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

end P2M_MAIN

open P2M_MAIN in
theorem solution {E G : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup G] [DecidableEq G] (M : Matroid E) (ℓ : E → G) (c : E → ℝ)
    (F : Finset G) (A : Finset E) (hA : IsMinimumBase M c A)
    (hex : ∃ D : Finset E, IsAvoidingBase M ℓ F D) :
    ∃ B : Finset E, IsMinimumAvoidingBase M ℓ c F B ∧ baseDistance A B ≤ F.card := by
  classical
  -- the finite family of avoiding bases
  set S : Finset (Finset E) := Finset.univ.filter (fun D => IsAvoidingBase M ℓ F D) with hS
  have hSne : S.Nonempty := by
    obtain ⟨D, hD⟩ := hex; exact ⟨D, by simp [hS, hD]⟩
  obtain ⟨D1, hD1S, hD1min⟩ := S.exists_min_image (costSum c) hSne
  set T : Finset (Finset E) := S.filter (fun D => costSum c D ≤ costSum c D1) with hT
  have hTne : T.Nonempty := ⟨D1, by simp [hT, hD1S]⟩
  obtain ⟨B0, hB0T, hB0min⟩ := T.exists_min_image (baseDistance A) hTne
  have hB0S : B0 ∈ S := (Finset.mem_filter.1 hB0T).1
  have hB0c : costSum c B0 ≤ costSum c D1 := (Finset.mem_filter.1 hB0T).2
  have hB0av : IsAvoidingBase M ℓ F B0 := (Finset.mem_filter.1 hB0S).2
  have hD1av : IsAvoidingBase M ℓ F D1 := (Finset.mem_filter.1 hD1S).2
  have hminav : IsMinimumAvoidingBase M ℓ c F B0 := by
    refine ⟨hB0av, fun D hD => ?_⟩
    exact hB0c.trans (hD1min D (by simp [hS, hD]))
  refine ⟨B0, hminav, ?_⟩
  -- notation
  have hAb : M.IsBase (A : Set E) := hA.1
  have hBb : M.IsBase (B0 : Set E) := hB0av.1
  have hcardAB : A.card = B0.card := card_eq_of_isBase M A B0 hAb hBb
  have hA'card : (A \ B0).card = (B0 \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A B0
    have h2 := Finset.card_sdiff_add_card_inter B0 A
    rw [Finset.inter_comm] at h2
    omega
  set J := A ∩ B0 with hJdef
  set A' := A \ B0 with hA'def
  set B' := B0 \ A with hB'def
  have hdist : baseDistance A B0 = A'.card := rfl
  by_cases hA'e : A'.card = 0
  · rw [hdist, hA'e]; exact Nat.zero_le _
  set R := A ∪ B0 with hRdef
  have hRE : (R : Set E) ⊆ M.E := by
    intro x hx
    simp only [hRdef, Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx
    rcases hx with hx | hx
    · exact hAb.subset_ground hx
    · exact hBb.subset_ground hx
  have hJind : M.Indep (J : Set E) :=
    hAb.indep.subset (by intro x hx; simp only [hJdef, Finset.coe_inter] at hx; exact hx.1)
  have hJR : J ⊆ R := fun x hx => Finset.mem_union_left _ (Finset.mem_inter.1 hx).1
  set M' := (M.restrict (R : Set E)).contract (J : Set E) with hM'
  have hbase : ∀ X : Finset E, M'.IsBase (X : Set E) ↔
      M.IsBase ((X ∪ J : Finset E) : Set E) ∧ Disjoint X J ∧ X ⊆ R :=
    fun X => minor_isBase_iff M A R J X hAb Finset.subset_union_left hRE hJind hJR
  have hA'J : A' ∪ J = A := by
    ext x; simp [hA'def, hJdef]; tauto
  have hB'J : B' ∪ J = B0 := by
    ext x; simp [hB'def, hJdef]; tauto
  have hA'd : Disjoint A' J := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp_all [hA'def, hJdef]
  have hB'd : Disjoint B' J := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp_all [hB'def, hJdef]
  have hA'base : M'.IsBase (A' : Set E) := by
    rw [hbase, hA'J]
    exact ⟨hAb, hA'd, fun x hx => Finset.mem_union_left _ (Finset.mem_sdiff.1 hx).1⟩
  have hB'base : M'.IsBase (B' : Set E) := by
    rw [hbase, hB'J]
    exact ⟨hBb, hB'd, fun x hx => Finset.mem_union_right _ (Finset.mem_sdiff.1 hx).1⟩
  have hcostU : ∀ X : Finset E, Disjoint X J → costSum c (X ∪ J) = costSum c X + costSum c J :=
    fun X hX => Finset.sum_union hX
  have hlabU : ∀ X : Finset E, Disjoint X J → labelSum ℓ (X ∪ J) = labelSum ℓ X + labelSum ℓ J :=
    fun X hX => Finset.sum_union hX
  -- key lemma: cheap bases of M' other than B' have shifted label in F
  have key : ∀ D : Finset E, M'.IsBase (D : Set E) → costSum c D ≤ costSum c B' → D ≠ B' →
      labelSum ℓ D + labelSum ℓ J ∈ F := by
    intro D hD hDc hDne
    by_contra hnot
    obtain ⟨hDb, hDd, hDR⟩ := (hbase D).1 hD
    have hav : IsAvoidingBase M ℓ F (D ∪ J) := ⟨hDb, by rw [hlabU D hDd]; exact hnot⟩
    have hc1 : costSum c (D ∪ J) ≤ costSum c D1 := by
      rw [hcostU D hDd]
      have := hcostU B' hB'd
      rw [hB'J] at this
      linarith
    have hT' : D ∪ J ∈ T := by simp [hT, hS, hav, hc1]
    have hle := hB0min (D ∪ J) hT'
    -- distance comparison
    have hDsub : D ⊆ A' ∪ B' := by
      intro x hx
      have hxR := hDR hx
      have hxJ : x ∉ J := Finset.disjoint_left.1 hDd hx
      simp only [hRdef, Finset.mem_union] at hxR
      simp only [hA'def, hB'def, hJdef, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hxJ ⊢
      tauto
    have hDcard : D.card = B'.card := card_eq_of_isBase M' D B' hD hB'base
    have hinter : (A' ∩ D).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hDB : D ⊆ B' := by
        intro x hx
        rcases Finset.mem_union.1 (hDsub hx) with h | h
        · have : x ∈ A' ∩ D := Finset.mem_inter.2 ⟨h, hx⟩
          rw [hemp] at this; simp at this
        · exact h
      exact hDne (Finset.eq_of_subset_of_card_le hDB (by omega))
    have heq : A \ (D ∪ J) = A' \ D := by
      ext x; simp [hA'def, hJdef]; tauto
    have hlt : (A' \ D).card < A'.card := by
      obtain ⟨x, hx⟩ := hinter
      apply Finset.card_lt_card
      refine ⟨Finset.sdiff_subset, fun h => ?_⟩
      have := h (Finset.mem_inter.1 hx).1
      exact (Finset.mem_sdiff.1 this).2 (Finset.mem_inter.1 hx).2
    have : baseDistance A (D ∪ J) = (A' \ D).card := by
      unfold baseDistance; rw [heq]
    omega
  -- block pair
  have hminA' : IsMinimumBase M' c A' := by
    refine ⟨hA'base, fun D hD => ?_⟩
    obtain ⟨hDb, hDd, -⟩ := (hbase D).1 hD
    have h1 := hA.2 _ hDb
    rw [hcostU D hDd, ← hA'J, hcostU A' hA'd] at h1
    linarith
  have huniq : IsUniqueLabelMinimum M' ℓ c B' := by
    refine ⟨hB'base, fun D hD hlab => ?_⟩
    have hB0F : labelSum ℓ B' + labelSum ℓ J ∉ F := by
      rw [← hlabU B' hB'd, hB'J]; exact hB0av.2
    have hcle : costSum c B' ≤ costSum c D := by
      by_contra hlt
      push Not at hlt
      have hne : D ≠ B' := by rintro rfl; exact lt_irrefl _ hlt
      exact hB0F (hlab ▸ key D hD hlt.le hne)
    refine ⟨hcle, fun hceq => ?_⟩
    by_contra hne
    exact hB0F (hlab ▸ key D hD hceq.le hne)
  have hdisj : Disjoint A' B' := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp_all [hA'def, hB'def]
  have hground : ((A' ∪ B' : Finset E) : Set E) = M'.E := by
    rw [hM', Matroid.contract_ground, Matroid.restrict_ground_eq]
    ext x
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.mem_diff, hA'def, hB'def,
      hRdef, hJdef, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have hblock : IsBlockPair M' ℓ c A' B' := ⟨hminA', huniq, hdisj, hground⟩
  have hrank : M'.eRank.toNat = B'.card := by
    rw [← hB'base.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard]; rfl
  have hpos : 0 < M'.eRank.toNat := by rw [hrank]; omega
  have hcount := block_label_count M' ℓ c A' B' hblock hpos
  rw [hrank] at hcount
  -- labels of cheap bases
  have hsub : labelsUnder M' ℓ c (costSum c B') ⊆
      insert (labelSum ℓ B') (F.image (fun g => g - labelSum ℓ J)) := by
    intro g hg
    unfold labelsUnder at hg
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset] at hg
    obtain ⟨D, ⟨-, hD, hDc⟩, rfl⟩ := hg
    by_cases hDB : D = B'
    · subst hDB; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_image]
      exact ⟨_, key D hD hDc hDB, by abel⟩
  have hcard := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le (labelSum ℓ B') (F.image (fun g => g - labelSum ℓ J))
  have h3 : (F.image (fun g => g - labelSum ℓ J)).card ≤ F.card := Finset.card_image_le
  rw [hdist]
  omega
