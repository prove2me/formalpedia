-- Prove2me | solution 1 for QEC.Coding.BDL26RandomPerturbation.physical_successor_rz_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T08:34:34.389106+00:00
-- url     : https://prove2.me/submissions/db86e2f6-4b60-46f2-ad5d-184b17fea263

import Definitions.hex_a0.hex_8e.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_PhysicalLocality
import Definitions.hex_15.hex_a5.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_RandomizedEmbeddingStep
import Definitions.hex_ff.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_PhysicalSuccessor
import Theorems.hex_83.hex_6f.Thm_QEC_Coding_BDL26RandomPerturbation_physical_successor_ae

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RandomPerturbation
open Classical BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RXLocalReplacement
open BDL26RandomPhysicalLocality BDL26BoundedValence BDL26TannerLocalRegularity
open BDL26CSSHamiltonian Semantics Semantics.Davies
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling MeasureTheory
variable {L : ℝ}
namespace QEC.Coding.BDL26RandomPerturbation
theorem _root_.solution (p : GeometricParameters L) (k : Nat)
    (J : Vertex (state (perturbationOddScale p) (2*k+1)).presentation → Space)
    (hJ : IsBoundedDensityLocalMap (state (perturbationOddScale p) (2*k+1)).presentation J p.t) :
    ∀ᵐ T ∂physicalTableLaw p (2*k+1), PhysicalSuccessorFacts p (2*k+1) J T :=
  physical_successor_ae p (2*k+1) J hJ
end QEC.Coding.BDL26RandomPerturbation
