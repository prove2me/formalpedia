-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P20.boolean_quasipoint_generates_sector
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:54:29.373804+00:00
-- url     : https://prove2.me/submissions/9adb2046-b0eb-4ab8-acc0-27a1587e8df6

import Definitions.hex_60.hex_88.Def_QAlgorithms_Papers_Independent_Intakethird100_P20

open Set QAlgorithms.Papers.Independent.Intakethird100.P20

universe u

theorem solution {L : Type u} [CompleteLattice L] (perp : L → L) (horth : IsOrthomodular perp)
    (S : Set L) (hS : IsBooleanSector perp S)
    (B : Set L) (hB : IsBooleanQuasipoint perp B) (hBS : B ⊆ S) :
    ortholatticeGenerated perp B = S := by
  classical
  have hcomm : ∀ x ∈ S, ∀ y ∈ S, LatticeCommutes perp x y := by
    intro x hx y hy
    change x = (x ⊓ y) ⊔ (x ⊓ perp y)
    simpa only [(horth.1.1 y).2, inf_top_eq] using
      hS.2.1.1 x hx y hy (perp y) (hS.1.2.2.1 y hy)
  have hmem (d : L) (hd : d ∈ S) (hproper : ∀ b ∈ B, b ⊓ d ≠ ⊥) : d ∈ B := by
    let C : Set L := {x ∈ S | ∃ b ∈ B, b ⊓ d ≤ x}
    have hBC : B ⊆ C := fun b hb => ⟨hBS hb, b, hb, inf_le_left⟩
    have hC : IsBooleanFilterBase perp C := by
      refine ⟨⟨hB.1.1.1.mono hBC, ?_, ?_⟩, ?_⟩
      · rintro ⟨_, b, hb, hbd⟩
        exact hproper b hb (bot_unique hbd)
      · rintro x ⟨_, b, hb, hbx⟩ y ⟨_, c, hc, hcy⟩
        obtain ⟨e, he, heb, hec⟩ := hB.1.1.2.2 b hb c hc
        exact ⟨e ⊓ d, ⟨(hS.1.2.2.2 e (hBS he) d hd).1, e, he, le_rfl⟩,
          (inf_le_inf_right d heb).trans hbx, (inf_le_inf_right d hec).trans hcy⟩
      · rintro x ⟨hx, _⟩ y ⟨hy, _⟩
        exact hcomm x hx y hy
    obtain ⟨b, hb⟩ := hB.1.1.1
    have hdC : d ∈ C := ⟨hd, b, hb, inf_le_right⟩
    rwa [hB.2 C hC hBC] at hdC
  refine Subset.antisymm (fun _ ha => ha S hS.1 hBS) ?_
  intro a ha T hT hBT
  by_cases hmeet : ∀ b ∈ B, b ⊓ a ≠ ⊥
  · exact hBT (hmem a ha hmeet)
  · push Not at hmeet
    obtain ⟨b, hb, hba⟩ := hmeet
    have hsplit := hcomm b (hBS hb) a ha
    change b = (b ⊓ a) ⊔ (b ⊓ perp a) at hsplit
    have hbperp : b ≤ perp a := by
      rw [hba, bot_sup_eq] at hsplit
      exact hsplit.le.trans inf_le_right
    have hperp : perp a ∈ B := by
      refine hmem (perp a) (hS.1.2.2.1 a ha) ?_
      intro c hc hca
      obtain ⟨e, he, heb, hec⟩ := hB.1.1.2.2 b hb c hc
      have heBot : e ≤ (⊥ : L) := hca ▸ le_inf hec (heb.trans hbperp)
      exact hB.1.1.2.1 (bot_unique heBot ▸ he)
    simpa only [horth.1.2.2 a] using hT.2.2.1 (perp a) (hBT hperp)
