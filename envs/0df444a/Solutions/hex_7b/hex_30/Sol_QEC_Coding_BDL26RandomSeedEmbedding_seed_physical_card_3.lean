-- Prove2me | solution 3 for QEC.Coding.BDL26RandomSeedEmbedding.seed_physical_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:17.7625+00:00
-- url     : https://prove2.me/submissions/ae984725-4de2-47e7-8aa0-8c53836146e9

import Definitions.hex_a0.hex_8e.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_PhysicalLocality
import Definitions.hex_15.hex_a5.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_RandomizedEmbeddingStep
import Definitions.hex_45.hex_c4.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_SeedEmbedding
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RandomSeedEmbedding
open Classical BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RandomPerturbation BDL26RandomPhysicalLocality BDL26CSSHamiltonian
open Semantics Semantics.Davies
open QEC.Coding.ProbabilisticConstruction.SphericalCap
theorem solution (S : OddScale) : Fintype.card (Physical S 0) = 5 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
