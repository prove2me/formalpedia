-- Prove2me | solution 1 for TwoMasterRoommates.Capped.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-19T16:40:14.25123+00:00
-- url     : https://prove2.me/submissions/fc79601f-cc6f-4fed-bf0f-2916d7c6e089

import Definitions.hex_d9.hex_b6.Def_TwoMasterRoommates_Capped_Residual

open TwoMasterRoommates.Capped

theorem solution {ι R : Type} [Fintype ι] [DecidableEq ι] [LinearOrder R]
    (K : Kernel ι R) (M : ι → ι) (hT : Mandatory K) (hM : KSolution K M) :
    (∀ u z, Bad K M u → Bad K M z → u ≠ z →
      Disjoint (Set.Ico (K.r u) (K.r (M u))) (Set.Ico (K.r z) (K.r (M z)))) ∧
    (∀ u w, Bad K M u → K.kind w = .active → w ≠ u →
      K.r u < K.r w → K.r w < K.r (M u) →
      K.marked w = true ∧ K.kind (M w) = .token ∧ K.r (M w) ≤ K.r u) ∧
    (∀ u z, Bad K M u → Bad K M z → u ≠ z →
      Disjoint ({u, M u} : Set ι) {z, M z}) := by
  have inv : Function.Involutive M := hM.1.1
  have nb := hM.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro u z hu hz hne
    apply Set.disjoint_left.mpr
    intro t ht ht'
    exact nb u z hne hu.1 hz.1
      ⟨lt_of_le_of_lt ht'.1 ht.2, lt_of_le_of_lt ht.1 ht'.2⟩
  · intro u w hu hw hne huw hwu
    have hle : K.r (M w) ≤ K.r u :=
      le_of_not_gt (fun h => nb u w hne.symm hu.1 hw ⟨hwu, h⟩)
    have hmu : M w ≠ u := by
      intro he
      have hmw : M u = w := by rw [← he, inv w]
      rw [hmw] at hwu
      exact lt_irrefl _ hwu
    have hna : K.kind (M w) ≠ .active := by
      intro ha
      apply nb u (M w) hmu.symm hu.1 ha
      exact ⟨lt_of_le_of_lt hle hu.2, by rw [inv w]; exact huw⟩
    have htoken : K.kind (M w) = .token := by
      cases h : K.kind (M w) with
      | active => exact False.elim (hna h)
      | token => rfl
      | optional => exact False.elim (hT (M w) h)
    have hp := hM.2.1 w
    simp [KPermitted, hw, htoken] at hp
    exact ⟨hp, htoken, hle⟩
  · intro u z hu hz hne
    have hmu : M u ≠ z := by
      intro he
      have hmz : M z = u := by rw [← he, inv u]
      have h₁ := hu.2
      have h₂ := hz.2
      rw [he] at h₁
      rw [hmz] at h₂
      exact lt_asymm h₁ h₂
    apply Set.disjoint_left.mpr
    intro a ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with h₁ | h₁ <;> rcases hb with h₂ | h₂
    · exact hne (h₁.symm.trans h₂)
    · exact hmu (by rw [h₁.symm.trans h₂, inv z])
    · exact hmu (h₁.symm.trans h₂)
    · exact hne (inv.injective (h₁.symm.trans h₂))
