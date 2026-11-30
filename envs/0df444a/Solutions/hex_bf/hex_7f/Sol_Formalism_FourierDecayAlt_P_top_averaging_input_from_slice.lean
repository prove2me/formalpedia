-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.top_averaging_input_from_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:52:47.19975+00:00
-- url     : https://prove2.me/submissions/e3073968-6c61-4238-8c72-fba56e63e14f

import Definitions.hex_9f.hex_6b.Def_Formalism_HermitianCurvature_OrbitalIntegralDiagonalSlice
import Definitions.hex_61.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChangeOfVariablesXy
import Definitions.hex_6f.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensityLemmaOfReductions
import Definitions.hex_78.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThresholdOfLargeConstant
import Definitions.hex_d0.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnitriangularEqOneOfMinorsNonzero
import Definitions.hex_f9.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InnerDensityOfAveraging
import Definitions.hex_85.hex_a2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AveragingVanishes
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Definitions.hex_d2.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerPairs
import Definitions.hex_c9.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InnerAveragingInputOfSliceData
import Theorems.hex_b0.hex_60.Thm_Formalism_FourierDecayAlt_P_averaging_datum_of_slice_point

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6 Formalism.FourierDecayAlt.DensityAveraging Formalism.FourierDecayAlt.OrbitalSlices
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.OrbitalSlices.AvgInputTopOfSlice := by
  intro hG hT
  obtain ⟨C₁, C₂, hR⟩ := hG
  obtain ⟨CV₀, hCV⟩ := hT C₁ C₂
  refine ⟨CV₀, ?_⟩
  intro CV hCV' k r Wp Wq _ _ _ _ _ _ D A ε mm F' γ h1 h2 h3 h4
  obtain ⟨S, hS⟩ := hCV CV hCV' k r Wp Wq D A ε mm F' γ h1 h2 h3 h4
  exact averaging_datum_of_slice_point hR S hS
end Formalism.FourierDecayAlt.P
