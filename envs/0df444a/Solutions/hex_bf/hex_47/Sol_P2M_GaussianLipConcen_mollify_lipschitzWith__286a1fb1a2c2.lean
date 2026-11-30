-- Prove2me | solution 1 for P2M_GaussianLipConcen_mollify_lipschitzWith__286a1fb1a2c2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:53:20.589117+00:00
-- url     : https://prove2.me/submissions/5e1e3d9d-bf60-4778-bb60-6eeb757a4c5d

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_8e.hex_fa.Thm_GaussianSobolev_mollify_lipschitzWith


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
open Filter Topology
open scoped NNReal Topology
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GaussianLipConcen
theorem _root_.solution {f : 𝔼 → ℝ} {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hf : LipschitzWith L f) : LipschitzWith L (mollify ε f) :=
  mollify_lipschitzWith hε hf
end GaussianLipConcen
