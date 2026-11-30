-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.global_min_cut_one_respected_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:33:40.973158+00:00
-- url     : https://prove2.me/submissions/3df9df35-f3d3-4859-a04f-b1b4a3998651

import Mathlib
import Theorems.hex_30.hex_c2.Thm_DirectedGlobalMincut_Sampling_every_min_cut_contains_one_respected

open Classical
open DirectedGlobalMincut.Sampling
open BasicPackArb.Main

namespace GPR

variable {n m : ℕ}

lemma rev_entering (G : Graph n m) (S : Finset (Fin n)) :
    (reverseGraph G).enteringArcs (Finset.univ \ S) = G.enteringArcs S := by
  ext e
  simp only [Digraph.enteringArcs, reverseGraph, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_univ, true_and, not_not]
  tauto

lemma compl_compl (U : Finset (Fin n)) : Finset.univ \ (Finset.univ \ U) = U := by
  ext; simp

lemma side (H : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (lam : ℝ) (hlam : 0 < lam)
    (hcutH : ∀ U, IsRootedCut r U → lam ≤ ∑ e ∈ H.enteringArcs U, w e)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree H r T₀) :
    ∃ T, IsTree H r T ∧ ∀ S, IsRootedCut r S → ∑ e ∈ H.enteringArcs S, w e = lam →
      ∃ S' ⊆ S, IsRootedCut r S' ∧ ∑ e ∈ H.enteringArcs S', w e = lam ∧ OneRespects H T S' := by
  by_cases h : ∃ S, IsRootedCut r S ∧ ∑ e ∈ H.enteringArcs S, w e = lam
  · obtain ⟨S0, hS0, hS0w⟩ := h
    have hmin : ∀ S, IsRootedMinimum H w r S → ∑ e ∈ H.enteringArcs S, w e = lam := by
      intro S hS
      refine le_antisymm ?_ (hcutH S hS.1)
      have := hS.2 S0 hS0
      unfold cutWeight at this
      linarith
    obtain ⟨T, hT, hall⟩ := every_min_cut_contains_one_respected H r w hw lam hlam hcutH hmin
    refine ⟨T, hT, fun S hS hSw => ?_⟩
    have hSm : IsRootedMinimum H w r S := ⟨hS, fun U hU => by
      unfold cutWeight; rw [hSw]; exact hcutH U hU⟩
    obtain ⟨S', hsub, hS', h1⟩ := hall S hSm
    exact ⟨S', hsub, hS'.1, hmin S' hS', h1⟩
  · refine ⟨T₀, hT₀, fun S hS hSw => absurd ⟨S, hS, hSw⟩ h⟩

end GPR

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsCut S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀)
    (T₁ : Finset (Fin m)) (hT₁ : IsTree (reverseGraph G) r T₁) :
    ∃ T T', IsTree G r T ∧ IsTree (reverseGraph G) r T' ∧
      ∀ S, IsCut S → ∑ e ∈ G.enteringArcs S, w e = lam →
        (r ∉ S → ∃ S' ⊆ S, IsCut S' ∧ ∑ e ∈ G.enteringArcs S', w e = lam ∧
            OneRespects G T S') ∧
        (r ∈ S → ∃ S', S ⊆ S' ∧ IsCut S' ∧ ∑ e ∈ G.enteringArcs S', w e = lam ∧
            OneRespects (reverseGraph G) T' (Finset.univ \ S')) := by
  have rootedCut : ∀ U, IsRootedCut r U → IsCut U := fun U hU =>
    ⟨hU.1, fun h => hU.2 (h ▸ Finset.mem_univ r)⟩
  have complCut : ∀ U, IsRootedCut r U → IsCut (Finset.univ \ U) := fun U hU => by
    refine ⟨⟨r, by simp [hU.2]⟩, fun h => ?_⟩
    obtain ⟨u, hu⟩ := hU.1
    have : u ∈ Finset.univ \ U := by rw [h]; exact Finset.mem_univ u
    simp [hu] at this
  obtain ⟨T, hT, hG⟩ := GPR.side G r w hw lam hlam
    (fun U hU => hcut U (rootedCut U hU)) T₀ hT₀
  obtain ⟨T', hT', hR⟩ := GPR.side (reverseGraph G) r w hw lam hlam
    (fun U hU => by
      have := hcut _ (complCut U hU)
      rwa [← GPR.rev_entering, GPR.compl_compl] at this) T₁ hT₁
  refine ⟨T, T', hT, hT', fun S hS hSw => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · obtain ⟨S', hsub, hS', hw', h1⟩ := hG S ⟨hS.1, hr⟩ hSw
    exact ⟨S', hsub, rootedCut S' hS', hw', h1⟩
  · have hU : IsRootedCut r (Finset.univ \ S) := by
      refine ⟨?_, by simp [hr]⟩
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      exact hS.2 (Finset.eq_univ_of_forall fun v => hne (Finset.mem_univ v))
    obtain ⟨U', hsub, hU', hw', h1⟩ := hR _ hU (by rw [GPR.rev_entering]; exact hSw)
    refine ⟨Finset.univ \ U', ?_, complCut U' hU', ?_, ?_⟩
    · intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hvU
      have := hsub hvU
      simp [hv] at this
    · rw [← GPR.rev_entering, GPR.compl_compl]; exact hw'
    · rw [GPR.compl_compl]; exact h1
