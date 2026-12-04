-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL.prWv_inW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:33:23.526585+00:00
-- url     : https://prove2.me/submissions/d92b2dad-1fc7-4f58-bff7-a1d5bd308d85

import Definitions.hex_83.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCut
import Definitions.hex_38.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapNrmW
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_cd.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoFrameLoc
import Theorems.hex_3e.hex_1a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_herm_alt
import Theorems.hex_df.hex_6e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_blockProjection_mem_block
import Theorems.hex_8c.hex_dd.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_inWb_add
import Theorems.hex_07.hex_e1.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_inWb_smul
import Theorems.hex_12.hex_c2.Thm_Formalism_FourierDecayAlt_P5_HerB_inWb_add
import Theorems.hex_b9.hex_52.Thm_Formalism_FourierDecayAlt_P5_HerB_inWb_smul
import Theorems.hex_03.hex_4d.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_inWb_smul
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_6f.hex_7a.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_inWb_add
import Theorems.hex_30.hex_55.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_inWb_smul
import Theorems.hex_ad.hex_fb.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_add
import Theorems.hex_ed.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_smul
import Theorems.hex_8e.hex_2a.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_add_left__13aa38a1a87a
import Theorems.hex_53.hex_e1.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_smul_left__bcf36eb50b87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z) (y : Fin (2 * r + k + 1) → ℂ) :
    InW k r z (SSn.prWv k r z y) := by
  refine ⟨inWb_add (blockProjection_mem_block y) (inWb_smul _ hz), ?_⟩
  unfold SSn.prWv
  rw [P.Qx8.herm_add_left', P.Qx8.herm_smul_left', herm_alt]
  have : ((Tz k r z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp
  push_cast
  ring
end Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
