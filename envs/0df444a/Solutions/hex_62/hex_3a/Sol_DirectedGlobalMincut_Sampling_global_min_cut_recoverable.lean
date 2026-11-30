-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.global_min_cut_recoverable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:51:43.181065+00:00
-- url     : https://prove2.me/submissions/d1fee63e-ed87-4c43-a15e-aab276e5be6b

import Mathlib
import Theorems.hex_c9.hex_5d.Thm_DirectedGlobalMincut_Sampling_global_simultaneous_pair

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsCut S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (hmin : ∀ S, IsMinimumCut G w S → ∑ e ∈ G.enteringArcs S, w e = lam)
    (hex : ∃ S, IsMinimumCut G w S) :
    ∃ T T', IsTree G r T ∧ IsTree (reverseGraph G) r T' ∧
      ∃ S, IsMinimumCut G w S ∧
        ((r ∉ S ∧ OneRespects G T S) ∨
          (r ∈ S ∧ OneRespects (reverseGraph G) T' (Finset.univ \ S))) := by
  obtain ⟨T, T', hT, hT', h1, h2⟩ := global_simultaneous_pair G r w hw lam hlam hcut hmin
  refine ⟨T, T', hT, hT', ?_⟩
  obtain ⟨S₀, hS₀⟩ := hex
  by_cases hr : r ∈ S₀
  · -- take a maximal min cut containing S₀
    let F := Finset.univ.filter (fun S : Finset (Fin n) => IsMinimumCut G w S ∧ S₀ ⊆ S)
    have hF : F.Nonempty := ⟨S₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS₀, le_refl _⟩⟩
    obtain ⟨S, hSF, hSmax⟩ := F.exists_max_image Finset.card hF
    obtain ⟨-, hS, hsub⟩ := Finset.mem_filter.1 hSF
    refine ⟨S, hS, Or.inr ⟨hsub hr, h2 S hS (fun S' hS' hss => ?_) (hsub hr)⟩⟩
    have := hSmax S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS', hsub.trans hss⟩)
    exact (Finset.eq_of_subset_of_card_le hss this).symm
  · let F := Finset.univ.filter (fun S : Finset (Fin n) => IsMinimumCut G w S ∧ S ⊆ S₀)
    have hF : F.Nonempty := ⟨S₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS₀, le_refl _⟩⟩
    obtain ⟨S, hSF, hSmin⟩ := F.exists_min_image Finset.card hF
    obtain ⟨-, hS, hsub⟩ := Finset.mem_filter.1 hSF
    have hrS : r ∉ S := fun h => hr (hsub h)
    refine ⟨S, hS, Or.inl ⟨hrS, h1 S hS (fun S' hS' hss => ?_) hrS⟩⟩
    have := hSmin S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS', hss.trans hsub⟩)
    exact Finset.eq_of_subset_of_card_le hss this
