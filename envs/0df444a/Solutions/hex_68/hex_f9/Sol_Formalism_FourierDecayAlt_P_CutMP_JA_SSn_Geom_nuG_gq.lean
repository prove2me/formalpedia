-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.nuG_gq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:15:24.463696+00:00
-- url     : https://prove2.me/submissions/54b1e333-e2c7-4cbe-9a88-0a4d158ba61b

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Theorems.hex_3d.hex_ea.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_unitH_smul
import Theorems.hex_23.hex_f6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_prWv_eq
import Theorems.hex_38.hex_a4.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_prW_smul
import Theorems.hex_1d.hex_14.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_xcof_gq
import Theorems.hex_77.hex_d2.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_gq_wb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Matrix Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.GsFr
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') (c : Fin r → ℂ)
    (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (ζ : ℂ) :
    nuG z z' (bigCell k r c (μsec ζ)) = phD c • nu0 k r z z' μsec ζ := by
  unfold nuG omW nu0
  rw [xcof_gq z z' hz hz' c, prW_smul, unitH_smul, gq_wb c _ hz', prWv_eq]
  rfl
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
