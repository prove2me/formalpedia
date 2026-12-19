-- Prove2me | solution 1 for PosNegVotes.theorem_5_cvd_transfer
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:03:39.069784+00:00
-- url     : https://prove2.me/submissions/e7aedb40-721c-4710-bacf-0df61ab01b35

import Mathlib
import Definitions.hex_04.hex_03.Def_PosNegVotes_SymmetricUtility
import Definitions.hex_67.hex_3a.Def_PosNegVotes_VetoDeletion

open PosNegVotes Finset

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (R : Rule V C) (hR : IsRule R) (g : ℕ → ℝ) (hg_mono : Monotone g)
    (hg_lip : ∀ ℓ ℓ' : ℕ, ℓ' ≤ ℓ → g ℓ - g ℓ' ≤ (ℓ : ℝ) - ℓ')
    (hguar : ∀ (E' : Election V C) (ℓ : ℕ) (S : Finset V), S.Nonempty → E'.IsCohesive S ℓ →
      g ℓ ≤ E'.avgsat S (R E'))
    (E : Election V C) (T : Finset C) (hCVD : SatisfiesCVD R E T)
    (ℓ : ℕ) (S : Finset V) (hS : S.Nonempty) (hcoh : E.IsCohesive S ℓ) :
    g ℓ ≤ E.avgsat S (R (E.restrictVetoes T)) := by
  let E' := E.restrictVetoes T
  let W := R E'
  let B := E.commonDisapproved S \ T
  have hD : (E.commonDisapproved S).card ≤ (E'.commonDisapproved S).card + B.card := by
    refine le_trans (card_le_card (t := E'.commonDisapproved S ∪ B) ?_) (card_union_le _ _)
    intro c hc
    by_cases ht : c ∈ T
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, fun i hi =>
        mem_inter.mpr ⟨(mem_filter.mp hc).2 i hi, ht⟩⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hc, ht⟩)
  have hfrac : (S.card : ℝ) / Fintype.card V ≤ 1 := by
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast S.card_le_univ
  have hc : E'.IsCohesive S (ℓ - B.card : ℕ) := by
    unfold Election.IsCohesive at *
    change (↑(ℓ - B.card : ℕ) : ℝ) ≤ (S.card : ℝ) / Fintype.card V *
      (↑(E'.commonDisapproved S).card + ↑(min E.k (E.commonApproved S).card))
    by_cases h : B.card ≤ ℓ
    · rw [Nat.cast_sub h]
      have hd : ((E.commonDisapproved S).card : ℝ) ≤
          (E'.commonDisapproved S).card + (B.card : ℝ) := by exact_mod_cast hD
      have hs := mul_le_mul_of_nonneg_left hd
        (show 0 ≤ (S.card : ℝ) / Fintype.card V by positivity)
      linarith [mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg (α := ℝ) B.card)]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
      positivity
  have hgain : E'.avgsat S W + B.card ≤ E.avgsat S W := by
    unfold Election.avgsat
    have hpos : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
    rw [div_add' _ _ _ hpos.ne', div_le_div_iff_of_pos_right hpos]
    have hb : (∑ _i ∈ S, (B.card : ℝ)) = (S.card : ℝ) * B.card := by simp
    rw [mul_comm (B.card : ℝ), ← hb, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    let X : Finset (C ⊕ C) := B.image Sum.inr
    let Y := E'.ballotItems i ∩ completeOutcome W
    have hd : Disjoint Y X := by
      rw [Finset.disjoint_left]
      intro c hy hx
      obtain ⟨b, hb', rfl⟩ := mem_image.mp hx
      have he : b ∈ E.D i ∩ T := inr_mem_disjSum.mp (mem_inter.mp hy).1
      exact (mem_sdiff.mp hb').2 (mem_inter.mp he).2
    have hsub : Y ∪ X ⊆ E.ballotItems i ∩ completeOutcome W := by
      intro c h
      rcases mem_union.mp h with hy | hx
      · obtain ⟨ha, hw⟩ := mem_inter.mp hy
        refine mem_inter.mpr ⟨?_, hw⟩
        cases c with
        | inl b => exact inl_mem_disjSum.mpr (inl_mem_disjSum.mp ha)
        | inr b => exact inr_mem_disjSum.mpr (mem_inter.mp (inr_mem_disjSum.mp ha)).1
      · obtain ⟨b, hb', rfl⟩ := mem_image.mp hx
        obtain ⟨hd', ht⟩ := mem_sdiff.mp hb'
        exact mem_inter.mpr ⟨inr_mem_disjSum.mpr ((mem_filter.mp hd').2 i hi),
          inr_mem_disjSum.mpr (mem_compl.mpr (hCVD b ht))⟩
    have hn := card_le_card hsub
    rw [card_union_of_disjoint hd, show X.card = B.card from card_image_of_injective _ Sum.inr_injective] at hn
    exact_mod_cast hn
  have hl := hg_lip ℓ (ℓ - B.card) (Nat.sub_le _ _)
  have hdiff : (ℓ : ℝ) ≤ ↑(ℓ - B.card : ℕ) + (B.card : ℝ) := by
    exact_mod_cast (show ℓ ≤ ℓ - B.card + B.card by omega)
  exact le_trans (show g ℓ ≤ E'.avgsat S W + B.card by
    have hg : g (ℓ - B.card) ≤ E'.avgsat S W := hguar E' _ S hS hc
    linarith) hgain
