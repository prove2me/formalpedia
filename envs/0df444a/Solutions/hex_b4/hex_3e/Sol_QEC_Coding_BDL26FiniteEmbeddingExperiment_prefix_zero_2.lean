-- Prove2me | solution 2 for QEC.Coding.BDL26FiniteEmbeddingExperiment.prefix_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:10:59.867591+00:00
-- url     : https://prove2.me/submissions/452b84ad-3586-40bd-a045-2761b08470d9

import Definitions.hex_3a.hex_cb.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_EmbeddingKernel
import Definitions.hex_45.hex_c4.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_SeedEmbedding
import Definitions.hex_b0.hex_54.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperiment_Core
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26FiniteEmbeddingExperiment
open Classical MeasureTheory ProbabilityTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RandomPerturbation
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
theorem solution {L : ℝ} (p : GeometricParameters L) (n : ℕ)
    (h : 0 ≤ n) (z : Experiment p n) : experimentPrefix p 0 n h z = () := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
