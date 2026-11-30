-- Prove2me | solution 1 for OAI.TreeEdit.BinaryLower.matchingSpan_gap_budget
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T18:21:18.021619+00:00
-- url     : https://prove2.me/submissions/de6c6d01-c188-4cd6-84ae-53d009beafa0

import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching
import Definitions.hex_86.hex_e0.Def_OAI_Combinatorics_BinaryEdit_FiniteActivityBridge
import Definitions.hex_a7.hex_fc.Def_OAI_Combinatorics_BinaryEdit_FiniteFourier
import Definitions.hex_b8.hex_ac.Def_OAI_Combinatorics_BinaryEdit_ScalarCutsBool
import Definitions.hex_73.hex_b2.Def_OAI_Combinatorics_BinaryEdit_FiniteCoordinates
import Definitions.hex_bd.hex_e2.Def_OAI_Combinatorics_BinaryEdit_FiniteWordDetection
import Definitions.hex_99.hex_0f.Def_OAI_Combinatorics_BinaryEdit_CheapTranslations
import Definitions.hex_50.hex_79.Def_OAI_Combinatorics_BinaryEdit_Distortion
import Definitions.hex_5e.hex_5a.Def_OAI_Combinatorics_BinaryEdit_EditMetric
import Definitions.hex_a1.hex_63.Def_OAI_Combinatorics_BinaryEdit_ParameterImage
import Definitions.hex_d4.hex_a1.Def_OAI_Combinatorics_BinaryEdit_FiniteParameters
import Definitions.hex_8a.hex_ca.Def_OAI_Combinatorics_BinaryEdit_EncodedImage
import Definitions.hex_0c.hex_43.Def_OAI_Combinatorics_BinaryEdit_FiniteFamilyTransfer
import Definitions.hex_cf.hex_ab.Def_OAI_Combinatorics_BinaryEdit_CodeNumerics
import Definitions.hex_d3.hex_62.Def_OAI_Combinatorics_BinaryEdit_RandomMatching
import Definitions.hex_f0.hex_d4.Def_OAI_Combinatorics_BinaryEdit_SegmentMatchingCount
import Definitions.hex_98.hex_45.Def_OAI_Combinatorics_BinaryEdit_CodeUnionBound
import Definitions.hex_0b.hex_9b.Def_OAI_Combinatorics_BinaryEdit_SegmentCode
import Definitions.hex_82.hex_c3.Def_OAI_Combinatorics_BinaryEdit_CodeAdditive
import Definitions.hex_54.hex_91.Def_OAI_Combinatorics_BinaryEdit_MatchingSpanBudget

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower
theorem h49_span_disj {r n : ℕ} {β : Type*} [DecidableEq β]
    (f : Fin r → Fin n) (hf : StrictMono f) (label : Fin r → β)
    (hc : ∀ {i j k}, i ≤ j → j ≤ k → label i = label k → label j = label i)
    {b c : β} (hbc : b ≠ c) :
    Disjoint (matchingSpan f label b) (matchingSpan f label c) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  rw [mem_matchingSpan] at hp hq
  obtain ⟨i, j, hi, hj, hip, hpj⟩ := hp
  obtain ⟨i', j', hi', hj', hip', hpj'⟩ := hq
  have h1 : i ≤ j' := hf.le_iff_le.1 (hip.trans hpj')
  have h2 : i' ≤ j := hf.le_iff_le.1 (hip'.trans hpj)
  rcases le_total i i' with h | h
  · have := hc h h2 (hi.trans hj.symm)
    exact hbc (hi.symm.trans (this.symm.trans hi'))
  · have := hc h h1 (hi'.trans hj'.symm)
    exact hbc (hi.symm.trans (this.trans hi'))

theorem solution {r n : ℕ} {β : Type*} [DecidableEq β]
    (f : Fin r → Fin n) (hf : StrictMono f) (label : Fin r → β)
    (hc : ∀ {i j k}, i ≤ j → j ≤ k → label i = label k → label j = label i)
    (s : Finset β) :
    (∑ b ∈ s, ((matchingSpan f label b).card -
      (Finset.univ.filter fun i => label i = b).card)) ≤ n - r := by
  classical
  let G : Finset (Fin n) := Finset.univ \ Finset.univ.image f
  have hG : G.card = n - r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  have hterm : ∀ b ∈ s, (matchingSpan f label b).card -
      (Finset.univ.filter fun i => label i = b).card ≤ (matchingSpan f label b ∩ G).card := by
    intro b _
    have hsub : matchingSpan f label b \ G ⊆ (Finset.univ.filter fun i => label i = b).image f := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      obtain ⟨hp1, hp2⟩ := hp
      have : p ∈ Finset.univ.image f := by
        by_contra hh; exact hp2 (by simp [G, hh])
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp this
      rw [mem_matchingSpan] at hp1
      obtain ⟨i0, j0, h0, h1, hle1, hle2⟩ := hp1
      have a1 : i0 ≤ i := hf.le_iff_le.1 hle1
      have a2 : i ≤ j0 := hf.le_iff_le.1 hle2
      have := hc a1 a2 (h0.trans h1.symm)
      exact Finset.mem_image.mpr ⟨i, by simp [this, h0], rfl⟩
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_image_le (s := Finset.univ.filter fun i => label i = b) (f := f)
    have c3 := Finset.card_sdiff_add_card_inter (matchingSpan f label b) G
    omega
  calc _ ≤ ∑ b ∈ s, (matchingSpan f label b ∩ G).card := Finset.sum_le_sum hterm
    _ = (s.biUnion fun b => matchingSpan f label b ∩ G).card := by
        rw [Finset.card_biUnion]
        intro b _ c _ hbc
        exact Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left (h49_span_disj f hf label hc hbc))
    _ ≤ G.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun b _ => Finset.inter_subset_right)
    _ = n - r := hG

