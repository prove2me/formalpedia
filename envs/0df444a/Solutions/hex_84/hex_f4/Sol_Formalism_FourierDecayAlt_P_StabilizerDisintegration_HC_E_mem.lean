-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC.E_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:06:31.082415+00:00
-- url     : https://prove2.me/submissions/1220500a-8865-4171-84c2-cdb780487ddc

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Theorems.hex_13.hex_f1.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_rn_col
import Theorems.hex_1e.hex_4b.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_cstr_extC
import Theorems.hex_ff.hex_f7.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_rn_fix_z_iff
import Theorems.hex_cd.hex_c6.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_uMap_fix
import Theorems.hex_be.hex_26.Thm_Formalism_FourierDecayAlt_P_Ux2_rn_rset
import Theorems.hex_10.hex_7f.Thm_Formalism_FourierDecayAlt_P_Ux2_rset_sub_nset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux2
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (x : X0 k r) : E z x ∈ C2.N0set k r z := by
  have hN : E z x ∈ Nset k r := rset_sub_nset (rn_rset (embX z x))
  refine ⟨hN, Formalism.FourierDecayAlt.P.Dx2.VV.uMap_fix hz fun b => ?_⟩
  unfold fvec
  split_ifs with hb
  · exact rn_col _ ⟨b.val, hb⟩
  · exact (rn_fix_z_iff hz _).2 (cstr_extC hz x.1)
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
