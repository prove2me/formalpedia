-- Prove2me | solution 1 for NevoPeevaHallEngine.gapFree_iff_complement_noInducedC4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:56:41.685638+00:00
-- url     : https://prove2.me/submissions/83223be5-d4ad-4bf3-8645-4843de5d3309

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
import Theorems.hex_18.hex_42.Thm_NevoPeevaHallEngine_complement_adj_of_ne

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n) :
    IsGapFree G ↔ HasNoInducedC4 (complement G) := by
  constructor
  · intro hgf a b c d hab hac had hbc hbd hcd hab' hbc' hcd' hda'
    rw [complement_adj_of_ne G hab] at hab'
    rw [complement_adj_of_ne G hbc] at hbc'
    rw [complement_adj_of_ne G hcd] at hcd'
    rw [complement_adj_of_ne G (Ne.symm had)] at hda'
    have hgab : G.adj a b = false := by cases h : G.adj a b <;> rw [h] at hab' <;> cases hab' <;> rfl
    have hgbc : G.adj b c = false := by cases h : G.adj b c <;> rw [h] at hbc' <;> cases hbc' <;> rfl
    have hgcd : G.adj c d = false := by cases h : G.adj c d <;> rw [h] at hcd' <;> cases hcd' <;> rfl
    have hgda : G.adj d a = false := by cases h : G.adj d a <;> rw [h] at hda' <;> cases hda' <;> rfl
    rw [complement_adj_of_ne G hac, complement_adj_of_ne G hbd]
    cases hgac : G.adj a c with
    | false => exact Or.inl rfl
    | true =>
        cases hgbd : G.adj b d with
        | false => exact Or.inr rfl
        | true =>
            have hcross := hgf a c b d hgac hgbd hab had (Ne.symm hbc) hcd
            rcases hcross with h1 | h2 | h3 | h4
            · rw [hgab] at h1; cases h1
            · rw [G.symm a d, hgda] at h2; cases h2
            · rw [G.symm c b, hgbc] at h3; cases h3
            · rw [hgcd] at h4; cases h4
  · intro hnc4 u1 v1 u2 v2 he1 he2 h12 h14 h32 h34
    have huv1 : u1 ≠ v1 := by intro h; subst h; rw [G.loopless] at he1; cases he1
    have huv2 : u2 ≠ v2 := by intro h; subst h; rw [G.loopless] at he2; cases he2
    cases ha : G.adj u1 u2 with
    | true => exact Or.inl rfl
    | false =>
      cases hb : G.adj u1 v2 with
      | true => exact Or.inr (Or.inl rfl)
      | false =>
        cases hc : G.adj v1 u2 with
        | true => exact Or.inr (Or.inr (Or.inl rfl))
        | false =>
          cases hd : G.adj v1 v2 with
          | true => exact Or.inr (Or.inr (Or.inr rfl))
          | false =>
            have h1 : (complement G).adj u1 u2 = true := by rw [complement_adj_of_ne G h12, ha]; rfl
            have h2 : (complement G).adj u2 v1 = true := by
              rw [complement_adj_of_ne G (Ne.symm h32), G.symm u2 v1, hc]; rfl
            have h3 : (complement G).adj v1 v2 = true := by rw [complement_adj_of_ne G h34, hd]; rfl
            have h4 : (complement G).adj v2 u1 = true := by
              rw [complement_adj_of_ne G (Ne.symm h14), G.symm v2 u1, hb]; rfl
            have hdiag := hnc4 u1 u2 v1 v2 h12 huv1 h14 (Ne.symm h32) huv2 h34 h1 h2 h3 h4
            rw [complement_adj_of_ne G huv1, complement_adj_of_ne G huv2] at hdiag
            rw [he1, he2] at hdiag
            cases hdiag with
            | inl hx => cases hx
            | inr hx => cases hx
