-- Prove2me | solution 1 for PinningSync.Strong.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:38:03.234477+00:00
-- url     : https://prove2.me/submissions/a25cf1e2-571e-4da9-b9f2-2e69cba7ca7a

import Mathlib
import Definitions.hex_9c.hex_c1.Def_PinningSync_Strong_Setting

open PinningSync.Strong

/-- A permutation of `Fin N` sending the first `card S` indices into `S` and the rest into `Sᶜ`. -/
lemma pinSync_perm_of_finset {N : ℕ} (S : Finset (Fin N)) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i : Fin N, (σ i ∈ S ↔ i.val < S.card) := by
  classical
  set m := S.card
  have hm : m ≤ N := by simpa using S.card_le_univ
  have h1 : Fintype.card {x // x ∈ S} = m := by simp [m]
  have h2 : Fintype.card {x // x ∉ S} = N - m := by
    rw [Fintype.card_subtype_compl]; simp [m]
  let e1 : {x // x ∈ S} ≃ Fin m := Fintype.equivFinOfCardEq h1
  let e2 : {x // x ∉ S} ≃ Fin (N - m) := Fintype.equivFinOfCardEq h2
  let τ : Fin N ≃ Fin N :=
    ((Equiv.sumCompl (· ∈ S)).symm.trans ((e1.sumCongr e2).trans finSumFinEquiv)).trans
      (finCongr (by omega))
  refine ⟨τ.symm, fun i => ?_⟩
  set x := τ.symm i
  have hx : τ x = i := by simp [x]
  rw [← hx]
  by_cases h : x ∈ S
  · simp only [τ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos h, Equiv.sumCongr_apply,
      Sum.map_inl, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
    simp [h]
  · simp only [τ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg h, Equiv.sumCongr_apply,
      Sum.map_inr, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
    simp [h]

theorem solution {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (hoff : ∀ i j, i ≠ j → 0 ≤ G i j) :
    IsIrred G ↔ IsStronglyConnected G := by
  classical
  constructor
  · intro hirr
    by_contra hsc
    simp only [IsStronglyConnected, not_forall] at hsc
    obtain ⟨a, b, hab, hnot⟩ := hsc
    -- T = vertices reachable from a (with a itself); S = its complement
    let T : Finset (Fin N) := Finset.univ.filter (fun k => k = a ∨ Relation.TransGen (edge G) a k)
    let S : Finset (Fin N) := Tᶜ
    have hbS : b ∈ S := by simp [S, T, Ne.symm hab, hnot]
    have haS : a ∉ S := by simp [S, T]
    have closed : ∀ t s, t ∈ T → s ∈ S → G s t = 0 := by
      intro t s ht hs
      by_contra hne
      have hts : t ≠ s := by rintro rfl; simp [S] at hs; exact hs ht
      have hpos : 0 < G s t := lt_of_le_of_ne (hoff s t (Ne.symm hts)) (Ne.symm hne)
      have he : edge G t s := ⟨hts, hpos⟩
      apply (Finset.mem_compl.mp hs)
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      right
      rcases ht with rfl | ht
      · exact Relation.TransGen.single he
      · exact ht.tail he
    obtain ⟨σ, hσ⟩ := pinSync_perm_of_finset S
    apply hirr
    refine ⟨σ, S.card, ?_, ?_, ?_⟩
    · exact Finset.card_pos.mpr ⟨b, hbS⟩
    · have : S.card < N := by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ S, fun h => haS (h ▸ Finset.mem_univ a)⟩)
        simpa using this
      omega
    · intro i j hi hj
      have hsi : σ i ∈ S := (hσ i).mpr hi
      have htj : σ j ∈ T := by
        have : σ j ∉ S := fun h => absurd ((hσ j).mp h) (by omega)
        simpa [S] using this
      exact closed _ _ htj hsi
  · intro hsc hred
    obtain ⟨σ, m, hm1, hmN, hzero⟩ := hred
    have hN : 0 < N := by omega
    let a : Fin N := σ ⟨m, by omega⟩
    let b : Fin N := σ ⟨0, hN⟩
    have hab : a ≠ b := by
      intro h
      have := σ.injective h
      simp [Fin.ext_iff] at this
      omega
    -- everything reachable from a stays in the column block σ(≥ m)
    have key : ∀ y, Relation.TransGen (edge G) a y → m ≤ (σ.symm y).val := by
      intro y hy
      induction hy with
      | @single c he =>
        by_contra hlt
        push Not at hlt
        have := hzero (σ.symm c) ⟨m, by omega⟩ hlt le_rfl
        simp only [Equiv.apply_symm_apply] at this
        exact absurd he.2 (by simp [a] at this ⊢; rw [this])
      | @tail c d _ he ih =>
        by_contra hlt
        push Not at hlt
        have := hzero (σ.symm d) (σ.symm c) hlt ih
        simp only [Equiv.apply_symm_apply] at this
        exact absurd he.2 (by rw [this]; exact lt_irrefl 0)
    have := key b (hsc a b hab)
    simp [b] at this
    omega
