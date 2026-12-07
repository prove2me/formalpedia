-- Prove2me | solution 3 for QEC.Coding.BDL26RandomSeedEmbedding.seed_face_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:24.210766+00:00
-- url     : https://prove2.me/submissions/559505ba-6daf-451c-a43c-b5a6288af5ad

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
theorem solution (S : OddScale) : Fintype.card (state S 0).presentation.Face = 4 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
