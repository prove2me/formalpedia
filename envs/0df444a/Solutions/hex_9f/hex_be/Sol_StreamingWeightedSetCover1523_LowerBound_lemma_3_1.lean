-- Prove2me | solution 1 for StreamingWeightedSetCover1523.LowerBound.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:56:31.900376+00:00
-- url     : https://prove2.me/submissions/e03a1fe7-9e88-473a-8393-e6013bd70146

import Mathlib
import Definitions.hex_eb.hex_57.Def_StreamingWeightedSetCover1523_LowerBound_HardInstance

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

namespace StreamingWeightedSetCover1523.LowerBound

namespace L31

theorem transcript_rect {X Y : Type} (π : DetCCHard.Protocol X Y) :
    ∀ τ : List Bool, ∃ (R : Set X) (T : Set Y),
      {xy : X × Y | protocolTranscript π xy.1 xy.2 = τ} = R ×ˢ T := by
  induction π with
  | leaf b =>
    intro τ
    refine ⟨{_x | τ = []}, Set.univ, ?_⟩
    ext ⟨x, y⟩
    simp [protocolTranscript, eq_comm]
  | alice f p₀ p₁ ih₀ ih₁ =>
    intro τ
    rcases τ with _ | ⟨b, τ'⟩
    · refine ⟨∅, Set.univ, ?_⟩
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, protocolTranscript, Set.mem_prod, Set.mem_empty_iff_false,
        false_and, iff_false]
      split_ifs <;> simp
    · cases b
      · obtain ⟨R, T, h⟩ := ih₀ τ'
        refine ⟨{x | f x = false} ∩ R, T, ?_⟩
        ext ⟨x, y⟩
        have hxy := Set.ext_iff.1 h (x, y)
        simp only [Set.mem_ofPred_eq, Set.mem_prod] at hxy
        simp only [Set.mem_ofPred_eq, protocolTranscript, Set.mem_prod, Set.mem_inter_iff]
        cases hf : f x <;> simp [hxy]
      · obtain ⟨R, T, h⟩ := ih₁ τ'
        refine ⟨{x | f x = true} ∩ R, T, ?_⟩
        ext ⟨x, y⟩
        have hxy := Set.ext_iff.1 h (x, y)
        simp only [Set.mem_ofPred_eq, Set.mem_prod] at hxy
        simp only [Set.mem_ofPred_eq, protocolTranscript, Set.mem_prod, Set.mem_inter_iff]
        cases hf : f x <;> simp [hxy]
  | bob g p₀ p₁ ih₀ ih₁ =>
    intro τ
    rcases τ with _ | ⟨b, τ'⟩
    · refine ⟨∅, Set.univ, ?_⟩
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, protocolTranscript, Set.mem_prod, Set.mem_empty_iff_false,
        false_and, iff_false]
      split_ifs <;> simp
    · cases b
      · obtain ⟨R, T, h⟩ := ih₀ τ'
        refine ⟨R, {y | g y = false} ∩ T, ?_⟩
        ext ⟨x, y⟩
        have hxy := Set.ext_iff.1 h (x, y)
        simp only [Set.mem_ofPred_eq, Set.mem_prod] at hxy
        simp only [Set.mem_ofPred_eq, protocolTranscript, Set.mem_prod, Set.mem_inter_iff]
        cases hg : g y <;> simp [hxy]
      · obtain ⟨R, T, h⟩ := ih₁ τ'
        refine ⟨R, {y | g y = true} ∩ T, ?_⟩
        ext ⟨x, y⟩
        have hxy := Set.ext_iff.1 h (x, y)
        simp only [Set.mem_ofPred_eq, Set.mem_prod] at hxy
        simp only [Set.mem_ofPred_eq, protocolTranscript, Set.mem_prod, Set.mem_inter_iff]
        cases hg : g y <;> simp [hxy]

theorem reach_rect {X Y : Type} (π : DetCCHard.Protocol X Y) :
    ∀ w : List Bool, ∃ (R : Set X) (T : Set Y),
      {xy : X × Y | protocolReaches π w xy.1 xy.2} = R ×ˢ T := by
  induction π with
  | leaf b =>
    intro w
    rcases w with _ | ⟨c, w⟩
    · exact ⟨Set.univ, Set.univ, by ext; simp [protocolReaches]⟩
    · exact ⟨∅, Set.univ, by ext; simp [protocolReaches]⟩
  | alice f p₀ p₁ ih₀ ih₁ =>
    intro w
    rcases w with _ | ⟨c, w⟩
    · exact ⟨Set.univ, Set.univ, by ext; simp [protocolReaches]⟩
    · cases c
      · obtain ⟨R, T, h⟩ := ih₀ w
        refine ⟨{x | f x = false} ∩ R, T, ?_⟩
        ext ⟨x, y⟩
        have hxy := Set.ext_iff.1 h (x, y)
        simp only [Set.mem_ofPred_eq, Set.mem_prod] at hxy
        simp [protocolReaches, hxy, and_assoc]
      · obtain ⟨R, T, h⟩ := ih₁ w
        refine ⟨{x | f x = true} ∩ R, T, ?_⟩
        ext ⟨x, y⟩
        have hxy := Set.ext_iff.1 h (x, y)
        simp only [Set.mem_ofPred_eq, Set.mem_prod] at hxy
        simp [protocolReaches, hxy, and_assoc]
  | bob g p₀ p₁ ih₀ ih₁ =>
    intro w
    rcases w with _ | ⟨c, w⟩
    · exact ⟨Set.univ, Set.univ, by ext; simp [protocolReaches]⟩
    · cases c
      · obtain ⟨R, T, h⟩ := ih₀ w
        refine ⟨R, {y | g y = false} ∩ T, ?_⟩
        ext ⟨x, y⟩
        have hxy := Set.ext_iff.1 h (x, y)
        simp only [Set.mem_ofPred_eq, Set.mem_prod] at hxy
        simp only [Set.mem_ofPred_eq, protocolReaches, hxy, Set.mem_prod, Set.mem_inter_iff]
        tauto
      · obtain ⟨R, T, h⟩ := ih₁ w
        refine ⟨R, {y | g y = true} ∩ T, ?_⟩
        ext ⟨x, y⟩
        have hxy := Set.ext_iff.1 h (x, y)
        simp only [Set.mem_ofPred_eq, Set.mem_prod] at hxy
        simp only [Set.mem_ofPred_eq, protocolReaches, hxy, Set.mem_prod, Set.mem_inter_iff]
        tauto

end L31

end StreamingWeightedSetCover1523.LowerBound

open StreamingWeightedSetCover1523.LowerBound in
theorem solution {X Y : Type} (π : DetCCHard.Protocol X Y) :
    (∀ τ : List Bool, ∃ (R : Set X) (T : Set Y),
      {xy : X × Y | protocolTranscript π xy.1 xy.2 = τ} = R ×ˢ T) ∧
    (∀ w : List Bool, ∃ (R : Set X) (T : Set Y),
      {xy : X × Y | protocolReaches π w xy.1 xy.2} = R ×ˢ T) :=
  ⟨L31.transcript_rect π, L31.reach_rect π⟩

#print axioms solution
