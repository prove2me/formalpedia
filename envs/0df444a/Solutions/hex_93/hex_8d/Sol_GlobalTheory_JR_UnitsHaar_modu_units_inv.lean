-- Prove2me | solution 1 for GlobalTheory.JR.UnitsHaar.modu_units_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:52:36.66897+00:00
-- url     : https://prove2.me/submissions/729d72ac-b671-4da7-b9c5-01e2822f1786

import Mathlib
import Definitions.hex_8b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeftMulTau
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorNiceRingArtinianReducedOpenUnits
import Definitions.hex_7d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleUnitsHaarMeasureDivAbsIsHaarMeasure
import Theorems.hex_55.hex_5a.Thm_GlobalTheory_GaugeEx_modu_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitsHaar
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E]
  [Unram F E] (A : Et F E)
omit [Unram F E]
namespace GlobalTheory.JR.UnitsHaar
theorem _root_.solution (u : A.Kˣ) :
    (GlobalTheory.GaugeEx.modu A.K u)⁻¹ = distribHaarChar A.K u⁻¹ := by
  rw [GlobalTheory.GaugeEx.modu_units, map_inv]
end GlobalTheory.JR.UnitsHaar
