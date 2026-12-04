-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3.det_tilde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:00:12.377081+00:00
-- url     : https://prove2.me/submissions/84de4402-ea11-4c2e-a3d8-ed2aac88a3a1

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_7a.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GeometryEquivarianceEmbedding
import Theorems.hex_49.hex_e0.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_sset_N
import Theorems.hex_fb.hex_a5.Thm_Formalism_FourierDecayAlt_P_unipotent_map_frame
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_42.hex_8c.Thm_PI_UnitaryGroupMassFormula_GsFr_unitri_det
import Theorems.hex_b3.hex_e5.Thm_PI_UnitaryGroupMassFormula_GsFr_zhat_N
import Theorems.hex_70.hex_a3.Thm_PI_UnitaryGroupMassFormula_GsFr_zhat_UW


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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.AdmissibleLieWords
open PI.UnitaryGroupMassFormula.GsFr PI.UnitaryGroupMassFormula.DLm.Gram
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z')
    {n h n' h' g : B.Mat k r} (hn : n ∈ Nset k r) (hh : h ∈ UWset k r z) (hn' : n' ∈ Nset k r)
    (hh' : h' ∈ UWset k r z') (hd : (Zhat k r z z' g).det ≠ 0) :
    (Zhat k r z z' (h⁻¹ * (n⁻¹ * g * n') * h')).det ≠ 0 := by
  have Nc := Formalism.FourierDecayAlt.P.unipotent_radical_closed k r
  have Wz := Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z
  have hF := Formalism.FourierDecayAlt.P.unipotent_map_frame k r z hz
  have hF' := Formalism.FourierDecayAlt.P.unipotent_map_frame k r z' hz'
  rw [zhat_UW (Wz.inv_mem h hh) hh', zhat_N hz hz' (Nc.inv_mem n hn) hn' g,
    Matrix.nonsing_inv_nonsing_inv n (Nc.unit n hn), Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    unitri_det (hF.1 n (sset_N hn)).2.1, unitri_det (hF'.1 n' (sset_N hn')).2.1]
  simpa using hd
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
