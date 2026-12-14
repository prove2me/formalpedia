-- Prove2me | solution 1 for NoMenuRevenue186.TrustedXOS.observation_4_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:33.530163+00:00
-- url     : https://prove2.me/submissions/8476622f-fd14-46dd-a991-e9a86c35a8ef

import Mathlib
import Definitions.hex_a1.hex_a8.Def_NoMenuRevenue186_TrustedXOS_Scores

open NoMenuRevenue186.TrustedXOS

private lemma uniform_support {α : Type} {s : Finset α} {x : α} (fallback : α)
    (hx : x ∈ s) : x ∈ (FiniteLaw.uniform s fallback).law.support := by
  classical
  rw [FiniteLaw.uniform, dif_pos (show s.Nonempty from ⟨x, hx⟩)]
  simpa only [PMF.support_uniformOfFinset, Finset.mem_coe] using hx

theorem solution {n : ℕ} (C : Construction n) (hC : C.Valid)
    (P : Protocol n) (hP : P.Feasible C.instanceLaw)
    (a : C.Seed) (B : Finset (Bundle n)) (S : Bundle n) (h : C.Supported a B S) :
    C.score P a B (a.2 S) =
      (C.simulated P a B (a.2 S)).payment / (2 : ℝ) ^ (a.2 S).val := by
  classical
  obtain ⟨ha, hB, hcard, hinter⟩ := h
  have ⟨hSA, hSB⟩ := Finset.mem_inter.mp
    (show S ∈ a.1 ∩ B by rw [hinter]; exact Finset.mem_singleton_self S)
  have hfill : B.erase S ∈ (C.F \ a.1).powersetCard (C.R - 1) := by
    refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem hSB, hcard]⟩
    intro T hT
    obtain ⟨hne, hTB⟩ := Finset.mem_erase.mp hT
    refine Finset.mem_sdiff.mpr ⟨hB hTB, fun hTA => hne ?_⟩
    have hm := Finset.mem_inter.mpr ⟨hTA, hTB⟩
    rwa [hinter, Finset.mem_singleton] at hm
  have hD : C.prior a ∈ C.instanceLaw.law.support := by
    simp only [Construction.instanceLaw, FiniteLaw.map, PMF.mem_support_map_iff]
    exact ⟨a, uniform_support _ ha, rfl⟩
  have hv : C.value B (a.2 S) ∈ (C.prior a).law.support := by
    simp only [Construction.prior, FiniteLaw.bind, FiniteLaw.map,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    refine ⟨S, uniform_support _ hSA, B.erase S, uniform_support _ hfill, ?_⟩
    rw [Finset.insert_erase hSB]
  have hp : C.Passes P a B (a.2 S) := by
    refine ⟨(C.simulated P a B (a.2 S)).payment_nonneg, ?_, ?_⟩
    · exact sub_nonneg.mp (hP.1 _ hD _ hv)
    · intro l
      exact hP.2 _ hD _ hv (P.buyer (C.value B l))
  rw [Construction.score, if_pos hp]
