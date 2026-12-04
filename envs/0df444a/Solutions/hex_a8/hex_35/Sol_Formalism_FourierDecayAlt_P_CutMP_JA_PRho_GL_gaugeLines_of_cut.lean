-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.PRho.GL.gaugeLines_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:18:49.0238+00:00
-- url     : https://prove2.me/submissions/6b836cae-663f-4783-85b6-ab01f4c26662

import Definitions.hex_57.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLinesCut
import Definitions.hex_e1.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLExistsOf
import Definitions.hex_7c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLIsoAlg
import Definitions.hex_f1.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLLieGrp
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_2e.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLinesAsm
import Theorems.hex_54.hex_f3.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRho_GL_AsmPf_base
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRho Formalism.FourierDecayAlt.P.CutMP.JA.PRho.GL
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA.PRho.GL
theorem _root_.solution : GaugeLinesOfCut := by
  intro hR hL Cc E _ _ _ Wp Wq _ _ _ _ _ _ S T f χ ν' m₀ top A₀ v e hH hk ζ hζ ρ Fr hFr w x
  obtain ⟨hB, hFrame, -, hQQ⟩ := hH
  have hpl := (hB.1.2.2.2.1.2 v).2.2.2.1
  exact AsmPf.base hR hL (D.parOf S v) (T v).base e hpl hk hFrame hQQ ζ hζ ρ Fr hFr w x
end Formalism.FourierDecayAlt.P.CutMP.JA.PRho.GL
