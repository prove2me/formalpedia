-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.emb_wq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:33:20.156075+00:00
-- url     : https://prove2.me/submissions/93e75370-00a5-4b1a-94e8-5576347fb033

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Theorems.hex_77.hex_d2.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_gq_wb
import Theorems.hex_e6.hex_28.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_jV_inWb
import Theorems.hex_ce.hex_61.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_gq_wq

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
variable (z z' : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
theorem _root_.solution {μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hz : inWb k r z) (h : μᴴ * Hb k * μ = Hb k) :
    B2.embWb k r μ *ᵥ wq k r z μ = z := by
  rw [← gq_wb (fun _ => (1 : ℂ)) μ (show inWb k r (wq k r z μ) from jV_inWb _), gq_wq z (fun _ => (1 : ℂ)) hz h]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
