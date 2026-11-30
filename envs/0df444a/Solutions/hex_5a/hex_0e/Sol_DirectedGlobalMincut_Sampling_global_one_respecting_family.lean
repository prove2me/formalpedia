-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.global_one_respecting_family
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:13:49.615662+00:00
-- url     : https://prove2.me/submissions/aef66d59-00a5-4d9f-9eb6-349278c4d4aa

import Mathlib
import Theorems.hex_df.hex_6e.Thm_DirectedGlobalMincut_Sampling_one_respecting_family

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace GOF

variable {n m : ℕ}

lemma helper (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (ht : 16 * n ≤ 2 ^ t)
    (lam0 : ℝ) (hlam0 : 1 ≤ lam0)
    (hall : ∀ S, IsRootedCut r S → lam0 ≤ ∑ e ∈ G.enteringArcs S, w e) :
    ∃ F : Finset (Finset (Fin m)), F.card ≤ (2 * (m + 1)) ^ t ∧ (∀ T ∈ F, IsTree G r T) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, w e = lam0 → ∃ T ∈ F, OneRespects G T S := by
  by_cases hR : (Finset.univ.filter (fun S : Finset (Fin n) => IsRootedCut r S)).Nonempty
  · obtain ⟨S1, hS1, hmin1⟩ := Finset.exists_min_image _
      (fun S => ∑ e ∈ G.enteringArcs S, w e) hR
    have hS1r : IsRootedCut r S1 := (Finset.mem_filter.1 hS1).2
    have hlam1 : lam0 ≤ ∑ e ∈ G.enteringArcs S1, w e := hall S1 hS1r
    obtain ⟨F, hF1, hF2, hF3⟩ := one_respecting_family G r w hw (∑ e ∈ G.enteringArcs S1, w e)
      (hlam0.trans hlam1)
      (fun S hS => hmin1 S (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩)) ⟨S1, hS1r, rfl⟩
      T₀ hT₀ t ht
    refine ⟨F, hF1, hF2, fun S hS hSeq => hF3 S hS ?_⟩
    have := hmin1 S (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩)
    linarith
  · refine ⟨∅, by simp, by simp, fun S hS _ => ?_⟩
    exact absurd ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩⟩ hR

lemma rev_entering (G : Graph n m) (S : Finset (Fin n)) :
    (reverseGraph G).enteringArcs (Finset.univ \ S) = G.enteringArcs S := by
  ext e
  simp only [Digraph.enteringArcs, reverseGraph, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_univ, true_and, not_not]
  tauto

end GOF

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 1 ≤ lam)
    (hcut : ∀ S, IsCut S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀)
    (T₁ : Finset (Fin m)) (hT₁ : IsTree (reverseGraph G) r T₁) (t : ℕ) (ht : 16 * n ≤ 2 ^ t) :
    ∃ F₀ F₁ : Finset (Finset (Fin m)), F₀.card ≤ (2 * (m + 1)) ^ t ∧
      F₁.card ≤ (2 * (m + 1)) ^ t ∧ (∀ T ∈ F₀, IsTree G r T) ∧
      (∀ T ∈ F₁, IsTree (reverseGraph G) r T) ∧
      ∀ S, IsCut S → ∑ e ∈ G.enteringArcs S, w e = lam →
        (r ∉ S → ∃ T ∈ F₀, OneRespects G T S) ∧
        (r ∈ S → ∃ T ∈ F₁, OneRespects (reverseGraph G) T (Finset.univ \ S)) := by
  obtain ⟨F₀, h01, h02, h03⟩ := GOF.helper G r w hw T₀ hT₀ t ht lam hlam
    (fun S hS => hcut S ⟨hS.1, fun h => hS.2 (h ▸ Finset.mem_univ r)⟩)
  obtain ⟨F₁, h11, h12, h13⟩ := GOF.helper (reverseGraph G) r w hw T₁ hT₁ t ht lam hlam
    (fun U hU => by
      have hc : IsCut (Finset.univ \ U) := by
        refine ⟨⟨r, by simp [hU.2]⟩, fun h => ?_⟩
        obtain ⟨u, hu⟩ := hU.1
        have : u ∈ Finset.univ \ U := by rw [h]; exact Finset.mem_univ u
        simp [hu] at this
      have := hcut _ hc
      have key : Finset.univ \ (Finset.univ \ U) = U := by ext; simp
      rwa [← GOF.rev_entering, key] at this)
  refine ⟨F₀, F₁, h01, h11, h02, h12, fun S hS hSeq => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · exact h03 S ⟨hS.1, hr⟩ hSeq
  · apply h13
    · refine ⟨?_, by simp [hr]⟩
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      exact hS.2 (Finset.eq_univ_of_forall fun v => hne (Finset.mem_univ v))
    · rw [GOF.rev_entering]; exact hSeq
