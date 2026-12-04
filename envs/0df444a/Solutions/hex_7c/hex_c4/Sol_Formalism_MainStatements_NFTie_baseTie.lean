-- Prove2me | solution 1 for Formalism.MainStatements.NFTie.baseTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:54:28.426847+00:00
-- url     : https://prove2.me/submissions/5beb7a9c-4096-4542-9753-6a7f8e1f418f

import Definitions.hex_fb.hex_f4.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_TransferGaugeGeneratorZbarInv
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Definitions.hex_53.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellValues
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_70.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDJDJComm
import Definitions.hex_c7.hex_94.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_HsVecProjLe
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_35.hex_7a.Thm_Formalism_MainStatements_NFTie_transfer_gauge_generator_gg_inv
import Theorems.hex_a8.hex_ea.Thm_Formalism_MainStatements_NFTie_transfer_gauge_generator_ggi
import Theorems.hex_09.hex_1d.Thm_Formalism_MainStatements_NFTie_transfer_gauge_generator_z
import Theorems.hex_c0.hex_2e.Thm_Formalism_MainStatements_NFTie_transfer_gauge_generator_z_inv
import Theorems.hex_a1.hex_20.Thm_Formalism_MainStatements_NFTie_transfer_gauge_generator_zbar
import Theorems.hex_47.hex_74.Thm_Formalism_MainStatements_NFTie_transfer_gauge_generator_zbar_inv
import Theorems.hex_8f.hex_d3.Thm_Formalism_MainStatements_NFTie_transfer_operator_c
import Theorems.hex_25.hex_fe.Thm_Formalism_MainStatements_NFTie_transfer_operator_c_inv
import Theorems.hex_39.hex_5c.Thm_Formalism_MainStatements_NFTie_transfer_operator_cbar
import Theorems.hex_6e.hex_c4.Thm_Formalism_MainStatements_NFTie_transfer_operator_cbar_inv
import Theorems.hex_29.hex_23.Thm_Formalism_MainStatements_NFTie_transfer_operator_p
import Theorems.hex_87.hex_b4.Thm_Formalism_MainStatements_NFTie_transfer_operator_pbar
import Theorems.hex_df.hex_c6.Thm_Formalism_MainStatements_NFTie_transfer_torus_action


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
open Formalism Formalism.MainStatements Formalism.MainStatements.NFTie
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)}
namespace Formalism.MainStatements.NFTie
theorem _root_.solution (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π') (hk : 2 ≤ P.k) (he : IsFrameB P Bs e)
    (hG : GaugeQQ P Bs e) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') :
    Formalism.FourierDecayAlt.P.NormalFormRelations.BaseTie X (trL hpl hk he) where
  op l j := by
    fin_cases j
    · exact transfer_operator_p hpl hk he X l
    · exact transfer_operator_c hpl hk he X l
    · exact transfer_operator_c_inv hpl hk he X l
    · exact transfer_operator_pbar hpl hk he X l
    · exact transfer_operator_cbar hpl hk he X l
    · exact transfer_operator_cbar_inv hpl hk he X l
  fn j := by
    fin_cases j
    · exact transfer_gauge_generator_z hpl hk he X
    · exact transfer_gauge_generator_z_inv hpl hk he X
    · exact transfer_gauge_generator_zbar hpl hk he X
    · exact transfer_gauge_generator_zbar_inv hpl hk he X
    · exact transfer_gauge_generator_ggi hpl hk he X
    · exact transfer_gauge_generator_gg_inv hpl hk he X
  t Y a b := transfer_torus_action hpl hk he X hG Y a b
end Formalism.MainStatements.NFTie
