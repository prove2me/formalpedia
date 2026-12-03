-- Prove2me | solution 1 for DiestelGraphTheory.components_after_adding_Jordan_curve
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T22:58:37.383438+00:00
-- url     : https://prove2.me/submissions/40e41185-f03c-4cd1-a090-4715b13c3775

import Theorems.hex_d7.hex_e2.Thm_janiszewski_compact_preconnected_intersection

open Set

theorem solution (K C I J : Set ℂ)
    (hK : IsCompact K) (hC : IsCompact C)
    (hMeet : IsPreconnected (K ∩ C)) (hNew : IsPreconnected (C \ K))
    (hNewNonempty : (C \ K).Nonempty)
    (hI : IsOpen I) (hJ : IsOpen J) (hIc : IsPreconnected I) (hJc : IsPreconnected J)
    (hDisj : Disjoint I J) (hCover : I ∪ J = Cᶜ)
    (hFrontI : frontier I = C) (hFrontJ : frontier J = C) :
    let before : Set (Set ℂ) := {F | ∃ p ∈ Kᶜ, F = connectedComponentIn Kᶜ p}
    let after : Set (Set ℂ) := {F | ∃ p ∈ (K ∪ C)ᶜ, F = connectedComponentIn (K ∪ C)ᶜ p}
    ∃ D ∈ before, after = (before \ {D}) ∪ {D ∩ I, D ∩ J} ∧
      D ∩ I ≠ D ∩ J ∧ D ∩ I ∉ before ∧ D ∩ J ∉ before := by
  classical
  intro before after
  obtain ⟨z, hz⟩ := hNewNonempty
  let U := Kᶜ
  let V := (K ∪ C)ᶜ
  let D := connectedComponentIn U z
  have hzU : z ∈ U := hz.2
  have hzD : z ∈ D := mem_connectedComponentIn hzU
  have hDOpen : IsOpen D := hK.isClosed.isOpen_compl.connectedComponentIn
  have hNewD : C \ K ⊆ D := hNew.subset_connectedComponentIn hz fun _ h => h.2
  have hIhit : (D ∩ I).Nonempty :=
    mem_closure_iff.mp (frontier_subset_closure (hFrontI.symm ▸ hz.1)) D hDOpen hzD
  have hJhit : (D ∩ J).Nonempty :=
    mem_closure_iff.mp (frontier_subset_closure (hFrontJ.symm ▸ hz.1)) D hDOpen hzD
  have hVU : V ⊆ U := fun _ h h' => h (Or.inl h')
  have hVC : V ⊆ Cᶜ := fun _ h h' => h (Or.inr h')
  have hCD : D ⊆ U := connectedComponentIn_subset _ _
  have sides (S T : Set ℂ) (hS : IsOpen S) (hT : IsOpen T)
      (hSc : IsPreconnected S) (hST : Disjoint S T) (hSTcover : S ∪ T = Cᶜ)
      {a : ℂ} (ha : a ∈ S) : connectedComponentIn Cᶜ a = S := by
    have hSC : S ⊆ Cᶜ := hSTcover ▸ subset_union_left
    refine Subset.antisymm ?_ (hSc.subset_connectedComponentIn ha hSC)
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hS hT hST
      (hSTcover.symm ▸ connectedComponentIn_subset _ _)
      ⟨a, mem_connectedComponentIn (hSC ha), ha⟩
  have sidesI {a : ℂ} (ha : a ∈ I) : connectedComponentIn Cᶜ a = I :=
    sides I J hI hJ hIc hDisj hCover ha
  have sidesJ {a : ℂ} (ha : a ∈ J) : connectedComponentIn Cᶜ a = J :=
    sides J I hJ hI hJc hDisj.symm ((union_comm J I).trans hCover) ha
  have split_component (a : ℂ) (ha : a ∈ V) :
      connectedComponentIn V a = connectedComponentIn U a ∩ connectedComponentIn Cᶜ a := by
    apply Subset.antisymm
    · intro b hb
      have hs := connectedComponentIn_subset V a
      exact ⟨isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn ha) (hs.trans hVU) hb,
        isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn ha) (hs.trans hVC) hb⟩
    · intro b hb
      have hbV : b ∈ V := fun h => h.elim
        (connectedComponentIn_subset U a hb.1) (connectedComponentIn_subset Cᶜ a hb.2)
      exact janiszewski_compact_preconnected_intersection K C a b hK hC hMeet ha hbV hb.1 hb.2
  have unaffected (a : ℂ) (ha : a ∈ U) (hDiff : connectedComponentIn U a ≠ D) :
      a ∈ V ∧ connectedComponentIn V a = connectedComponentIn U a := by
    have hSub : connectedComponentIn U a ⊆ V := by
      intro y hy
      intro hyKOrC
      rcases hyKOrC with hyK | hyC
      · exact connectedComponentIn_subset U a hy hyK
      · have hyD := hNewD ⟨hyC, connectedComponentIn_subset U a hy⟩
        exact hDiff ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq hyD).symm)
    have haV := hSub (mem_connectedComponentIn ha)
    refine ⟨haV, Subset.antisymm ?_ ?_⟩
    · rw [split_component a haV]
      exact inter_subset_left
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn ha) hSub
  have recover_side (S : Set ℂ) (hSC : S ⊆ Cᶜ)
      (hSide : ∀ {a}, a ∈ S → connectedComponentIn Cᶜ a = S) (hHit : (D ∩ S).Nonempty) :
      D ∩ S ∈ after := by
    obtain ⟨a, haD, haS⟩ := hHit
    have haV : a ∈ V := fun h => h.elim (hCD haD) (hSC haS)
    refine ⟨a, haV, ?_⟩
    rw [split_component a haV, hSide haS, ← connectedComponentIn_eq haD]
  have hIC : I ⊆ Cᶜ := hCover ▸ subset_union_left
  have hJC : J ⊆ Cᶜ := hCover ▸ subset_union_right
  have no_old_side (S : Set ℂ) (hSC : S ⊆ Cᶜ) (hHit : (D ∩ S).Nonempty) : D ∩ S ∉ before := by
    rintro ⟨a, ha, hEq⟩
    obtain ⟨b, hbD, hbS⟩ := hHit
    have hb : b ∈ connectedComponentIn U a := hEq ▸ ⟨hbD, hbS⟩
    have hSame : D ∩ S = D :=
      hEq.trans ((connectedComponentIn_eq hb).trans (connectedComponentIn_eq hbD).symm)
    have hzSide : z ∈ D ∩ S := hSame.symm ▸ hzD
    exact hSC hzSide.2 hz.1
  refine ⟨D, ⟨z, hzU, rfl⟩, ?_, ?_, no_old_side I hIC hIhit, no_old_side J hJC hJhit⟩
  · ext R
    constructor
    · rintro ⟨a, ha, hR⟩
      by_cases heq : connectedComponentIn U a = D
      · have haSides : a ∈ I ∪ J := hCover.symm ▸ hVC ha
        rcases haSides with hai | haj
        · exact Or.inr (mem_insert_iff.mpr (Or.inl
            (hR.trans (by rw [split_component a ha, heq, sidesI hai]))))
        · exact Or.inr (mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr
            (hR.trans (by rw [split_component a ha, heq, sidesJ haj])))))
      · have hR' := hR.trans (unaffected a (hVU ha) heq).2
        exact Or.inl ⟨⟨a, hVU ha, hR'⟩, fun h => heq (hR'.symm.trans h)⟩
    · rintro (⟨⟨a, ha, hR⟩, hDiff⟩ | hnew)
      · have h := unaffected a ha (fun h => hDiff (hR.trans h))
        exact ⟨a, h.1, hR.trans h.2.symm⟩
      · rcases mem_insert_iff.mp hnew with rfl | h
        · exact recover_side I hIC sidesI hIhit
        · rw [mem_singleton_iff.mp h]
          exact recover_side J hJC sidesJ hJhit
  · intro h
    obtain ⟨a, haD, haI⟩ := hIhit
    have haJ : a ∈ J := (h ▸ (show a ∈ D ∩ I from ⟨haD, haI⟩)).2
    exact Set.disjoint_left.mp hDisj haI haJ
