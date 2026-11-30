-- Prove2me | solution 1 for QEC.Coding.BDL26RandomSeedEmbedding.five_le_twice_parameter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T00:33:03.84854+00:00
-- url     : https://prove2.me/submissions/58a4a141-4186-49fd-9d27-116e0c18aeca

import Definitions.hex_a0.hex_8e.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_PhysicalLocality
import Definitions.hex_15.hex_a5.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_RandomizedEmbeddingStep
import Definitions.hex_45.hex_c4.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_SeedEmbedding
import Theorems.hex_96.hex_2c.Thm_QEC_Coding_BDL26RandomSeedEmbedding_four_le_parameter

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RandomSeedEmbedding
open Classical BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RandomPerturbation BDL26RandomPhysicalLocality BDL26CSSHamiltonian
open Semantics Semantics.Davies
open QEC.Coding.ProbabilisticConstruction.SphericalCap
namespace QEC.Coding.BDL26RandomSeedEmbedding
theorem _root_.solution {L : ℝ} (p : GeometricParameters L) : (5 : ℝ) ≤ 2*p.t := by
  have h := four_le_parameter p
  linarith
end QEC.Coding.BDL26RandomSeedEmbedding
