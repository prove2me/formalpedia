-- Prove2me | solution 1 for GlobalTheory.T.exists_splitSeq_linkIn_orthogonal_eq_linkIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:53:51.63414+00:00
-- url     : https://prove2.me/submissions/bc323dc9-3042-4dae-8808-7bfec1fafe5e

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_53.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsSplitSeqLinkInOrthogonalEqLinkIn
import Theorems.hex_68.hex_f5.Thm_GlobalTheory_SeqCx_RowLink_mem_splitSeq_iff
import Theorems.hex_af.hex_bd.Thm_GlobalTheory_SeqCx_RowLink_append_mem_splitSeq_iff
import Theorems.hex_82.hex_95.Thm_GlobalTheory_SeqCx_RowLink_dot_corr_of_orth
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_SeqCx_RowLink_form_dot_corr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory.SeqCx Matrix
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (N : ℕ) (γ σ : List ((Fin N → R) × (Fin N → R))), γ ∈ splitSeq R N → σ ∈ splitSeq R N → (∀ y ∈ σ, ∀ z ∈ γ, y.2 ⬝ᵥ z.1 = 0) → ∃ ρ ∈ splitSeq R N, ρ.length = γ.length + σ.length ∧ linkIn {x | x ∈ splitSeq R N ∧ ∀ y ∈ x, ∀ z ∈ γ, y.2 ⬝ᵥ z.1 = 0} {y | ∀ z ∈ γ, z.2 ⬝ᵥ y.1 = 0} σ = linkIn (splitSeq R N) Set.univ ρ := by
  intro R _ N γ σ hγ hσ hσγ
  obtain ⟨σ', hσ'eq⟩ : ∃ s, s = σ.map (fun y => (GlobalTheory.SeqCx.RowLink.corr γ y.1, y.2)) := ⟨_, rfl⟩
  have hc : ∀ y ∈ σ, ∀ v, y.2 ⬝ᵥ GlobalTheory.SeqCx.RowLink.corr γ v = y.2 ⬝ᵥ v :=
    fun y hy v => GlobalTheory.SeqCx.RowLink.dot_corr_of_orth γ y.2 v (hσγ y hy)
  have hσ's : σ' ∈ splitSeq R N := by
    rw [GlobalTheory.SeqCx.RowLink.mem_splitSeq_iff] at hσ ⊢
    rw [hσ'eq]
    refine ⟨?_, ?_⟩
    · intro y' hy'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
      show y.2 ⬝ᵥ GlobalTheory.SeqCx.RowLink.corr γ y.1 = 1
      rw [hc y hy]
      exact hσ.1 y hy
    · rw [List.pairwise_map]
      refine hσ.2.imp_of_mem ?_
      intro a b ha hb hab
      simp only [GlobalTheory.SeqCx.RowLink.Orth] at hab ⊢
      exact ⟨(hc a ha b.1).trans hab.1, (hc b hb a.1).trans hab.2⟩
  have horth : ∀ a ∈ γ, ∀ b ∈ σ', GlobalTheory.SeqCx.RowLink.Orth a b := by
    intro a ha b hb
    rw [hσ'eq] at hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    simp only [GlobalTheory.SeqCx.RowLink.Orth]
    exact ⟨GlobalTheory.SeqCx.RowLink.form_dot_corr γ hγ a ha y.1, hσγ y hy a ha⟩
  have hρ : γ ++ σ' ∈ splitSeq R N :=
    (GlobalTheory.SeqCx.RowLink.append_mem_splitSeq_iff γ σ').mpr ⟨hγ, hσ's, horth⟩
  refine ⟨γ ++ σ', hρ, by rw [List.length_append, hσ'eq, List.length_map], ?_⟩
  ext w
  simp only [linkIn, Set.mem_setOf_eq, Set.mem_univ, implies_true, true_and, List.append_assoc,
    GlobalTheory.SeqCx.RowLink.append_mem_splitSeq_iff, List.mem_append]
  constructor
  · rintro ⟨hS, ⟨-, hw, hσw⟩, hz⟩
    refine ⟨hγ, ⟨hσ's, hw, ?_⟩, ?_⟩
    · intro a ha b hb
      rw [hσ'eq] at ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      have h1 := hσw y hy b hb
      simp only [GlobalTheory.SeqCx.RowLink.Orth] at h1 ⊢
      exact ⟨h1.1, (GlobalTheory.SeqCx.RowLink.dot_corr_of_orth γ b.2 y.1 (hz b (Or.inr hb))).trans h1.2⟩
    · intro a ha b hb
      rcases hb with hb | hb
      · exact horth a ha b hb
      · simp only [GlobalTheory.SeqCx.RowLink.Orth]
        exact ⟨hS b hb a ha, hz b (Or.inr hb) a ha⟩
  · rintro ⟨-, ⟨-, hw, hσ'w⟩, hγx⟩
    refine ⟨fun x hx z hz => And.left (hγx z hz x (Or.inr hx)), ⟨hσ, hw, ?_⟩, ?_⟩
    · intro a ha b hb
      have hbγ : ∀ z ∈ γ, b.2 ⬝ᵥ z.1 = 0 := fun z hz => And.right (hγx z hz b (Or.inr hb))
      have h1 := hσ'w (GlobalTheory.SeqCx.RowLink.corr γ a.1, a.2)
        (by rw [hσ'eq]; exact List.mem_map.mpr ⟨a, ha, rfl⟩) b hb
      simp only [GlobalTheory.SeqCx.RowLink.Orth] at h1 ⊢
      exact ⟨h1.1, (GlobalTheory.SeqCx.RowLink.dot_corr_of_orth γ b.2 a.1 hbγ).symm.trans h1.2⟩
    · intro y hy z hz
      rcases hy with hy | hy
      · exact hσγ y hy z hz
      · exact And.right (hγx z hz y (Or.inr hy))
end _root_.GlobalTheory.T
