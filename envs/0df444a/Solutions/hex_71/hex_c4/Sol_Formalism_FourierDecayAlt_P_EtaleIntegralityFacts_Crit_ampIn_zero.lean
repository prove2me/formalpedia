-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.EtaleIntegralityFacts.Crit.ampIn_zero
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:13:03.335818+00:00
-- url     : https://prove2.me/submissions/fee3f86a-c465-4155-83fe-21bcf8955fb0

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_fa.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhaseFunctionCriticalPoints
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_75.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RemainderNormLeStrictUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_bd.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardCharacterExists
import Definitions.hex_ff.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FourierUniquenessMirabolic
import Definitions.hex_db.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeakApproximationGL
import Definitions.hex_89.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WhittakerVanishingImpliesZero
import Definitions.hex_d3.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CuspidalIrreducibleSubrep
import Definitions.hex_69.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhaseFunctionDerivatives
import Definitions.hex_fc.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EtaleIntegralityFacts
import Theorems.hex_1a.hex_4b.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_y_le_MXY
import Theorems.hex_36.hex_25.Thm_Formalism_FourierDecayAlt_P_matrix_cutoff_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.EtaleIntegralityFacts Formalism.FourierDecayAlt.P.EtaleIntegralityFacts.Crit
open Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.EtaleIntegralityFacts Matrix Filter Topology
namespace Formalism.FourierDecayAlt.P.EtaleIntegralityFacts.Crit
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (β : ℂ) (m : ℕ) (ε : ℝ)
    (Φ : Mat (m + 1 + 1) → V) (D t : ℂ) (p : XY m) (ht : 0 < ‖t‖ ^ (-ε)) (h : 2 * ‖t‖ ^ (-ε) ≤ ‖p.2‖) :
    ampIn β m ε Φ D t p = 0 := by
  have h2 : 2 * ‖t‖ ^ (-ε) ≤ ‖MXY m D t p‖ := h.trans (y_le_MXY m D t p)
  have h3 := ((matrix_cutoff_spec (m + 1 + 1)).1 (‖t‖ ^ (-ε)) (MXY m D t p) ht).2.2.2 h2
  simp [ampIn, amp, cutPhi, h3]
end Formalism.FourierDecayAlt.P.EtaleIntegralityFacts.Crit
