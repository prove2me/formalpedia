-- Prove2me | solution 1 for AgainstProb.corollary_B_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:48:03.672304+00:00
-- url     : https://prove2.me/submissions/bca932fb-ea0e-491e-8608-da8ae1e88490

import Mathlib
import Definitions.hex_0c.hex_98.Def_AgainstProb_Decoding
import Theorems.hex_e2.hex_eb.Thm_AgainstProb_lemma_B_10

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology
open scoped ENNReal InnerProductSpace

open AgainstProb

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) (M : Set (POVM H)) :
    AsymptoticEntropyAtMost M
      (fun n => (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) + Real.logb 2 n + 3))) := by
  obtain ⟨P, hP, ε, hε, hO⟩ := AgainstProb.lemma_B_10 (H := H) hinf
  refine ⟨P, hP, ε, hε, fun n => ?_⟩
  obtain ⟨O, hpos, hcard, D, hD⟩ := hO n
  refine ⟨O, hpos, hcard, D, fun ρ => lt_of_le_of_lt ?_ (hD ρ)⟩
  apply Filter.limsup_le_limsup (Filter.Eventually.of_forall (fun k => ?_))
  apply biSup_mono
  intro N hN
  exact Set.image_mono (Set.subset_univ M) hN
