-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.loc_iot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:32.883727+00:00
-- url     : https://prove2.me/submissions/a6b78f54-ca42-4597-ab9a-2d16b4705ad8

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
import Theorems.hex_33.hex_6a.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_iotL_mem
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
theorem _root_.solution {m : ℕ∞} {f : Mat k r → E} {g : Mat k r} (h : CapelliWordSumExpansion.Loc m f (iotL k r g)) :
    CapelliWordSumExpansion.Loc m (fun y => f (iotL k r y)) g := by
  obtain ⟨U, f', hU, hgU, hf', he⟩ := h
  exact ⟨iotL k r ⁻¹' U, fun y => f' (iotL k r y), hU.preimage (iotL k r).continuous, hgU,
    hf'.comp (iotL k r).contDiff.contDiffOn (fun y hy => hy), fun y hy hyG => he _ hy (iotL_mem hyG)⟩
end Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
