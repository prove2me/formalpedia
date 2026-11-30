-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.min_cut_reverse_complement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:38:31.923131+00:00
-- url     : https://prove2.me/submissions/884d327e-913f-4a65-a46e-457054f95885

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling
open BasicPackArb.Main

namespace OMR

variable {n m : ℕ}

lemma rev_entering (G : Graph n m) (S : Finset (Fin n)) :
    (reverseGraph G).enteringArcs (Finset.univ \ S) = G.enteringArcs S := by
  ext e
  simp only [Digraph.enteringArcs, reverseGraph, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_univ, true_and, not_not]
  tauto

lemma cc (U : Finset (Fin n)) : Finset.univ \ (Finset.univ \ U) = U := by
  ext; simp

lemma rev_entering' (G : Graph n m) (U : Finset (Fin n)) :
    (reverseGraph G).enteringArcs U = G.enteringArcs (Finset.univ \ U) := by
  have := rev_entering G (Finset.univ \ U)
  rwa [cc] at this

lemma isCut_compl (U : Finset (Fin n)) : IsCut U → IsCut (Finset.univ \ U) := by
  rintro ⟨hne, hnu⟩
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hnu (Finset.eq_univ_of_forall fun v => h (Finset.mem_univ v))
  · intro h
    obtain ⟨u, hu⟩ := hne
    have : u ∈ Finset.univ \ U := by rw [h]; exact Finset.mem_univ u
    simp [hu] at this

lemma minCut_rev (G : Graph n m) (w : Fin m → ℝ) (U : Finset (Fin n)) :
    IsMinimumCut (reverseGraph G) w U ↔ IsMinimumCut G w (Finset.univ \ U) := by
  constructor
  · rintro ⟨hc, hm⟩
    refine ⟨isCut_compl U hc, fun W hW => ?_⟩
    have := hm _ (isCut_compl W hW)
    unfold cutWeight at this ⊢
    rwa [rev_entering', rev_entering', cc] at this
  · rintro ⟨hc, hm⟩
    have hc' : IsCut U := by have := isCut_compl _ hc; rwa [cc] at this
    refine ⟨hc', fun W hW => ?_⟩
    have := hm _ (isCut_compl W hW)
    unfold cutWeight at this ⊢
    rwa [rev_entering', rev_entering']

end OMR

theorem solution {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (U : Finset (Fin n)) :
    cutWeight (reverseGraph G) w U = cutWeight G w (Finset.univ \ U) ∧
    (IsCut U ↔ IsCut (Finset.univ \ U)) ∧
    (IsMinimumCut (reverseGraph G) w U ↔ IsMinimumCut G w (Finset.univ \ U)) := by
  refine ⟨by unfold cutWeight; rw [OMR.rev_entering'], ⟨OMR.isCut_compl U, fun h => ?_⟩,
    OMR.minCut_rev G w U⟩
  have := OMR.isCut_compl _ h
  rwa [OMR.cc] at this
