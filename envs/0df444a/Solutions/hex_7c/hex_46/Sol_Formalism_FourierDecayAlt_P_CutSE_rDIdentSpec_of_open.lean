-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.rDIdentSpec_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:52:06.69715+00:00
-- url     : https://prove2.me/submissions/8dcb0787-32b4-4c10-899e-f387eb76a55c

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_13.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSYReal
import Definitions.hex_15.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSCoordAdj
import Definitions.hex_8a.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSSection
import Definitions.hex_51.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDOpFF
import Definitions.hex_5a.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDResRad
import Definitions.hex_b7.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSIpInt
import Definitions.hex_0d.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSFund
import Definitions.hex_16.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpecAsm
import Theorems.hex_80.hex_4f.Thm_Formalism_FourierDecayAlt_P_CutSE_rDIdentSpec_of_cut
import Theorems.hex_29.hex_7d.Thm_Formalism_FourierDecayAlt_P_CutSE_rDSCoordAdj_of_p
import Theorems.hex_c0.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutSE_radial_operator_function_field
import Theorems.hex_01.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutSE_radial_residue_formula
import Theorems.hex_88.hex_f2.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_Y_real
import Theorems.hex_dc.hex_32.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_function_adjoint
import Theorems.hex_bb.hex_dd.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_fundamental_identity
import Theorems.hex_85.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_inner_product_linear
import Theorems.hex_c8.hex_23.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_section_identity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (h0 : RDSOpAv) (h1 : RDSOpR) (h2 : RDSOpRv) (h3 : RDSOpA)
    (hp : RDSPAdj) (hQ : RDSQQAdj) (hX : RDSXiTest) (hP : RDSPair) : RDIdentSpec :=
  rDIdentSpec_of_cut spectral_Y_real h0 h1 h2 h3 spectral_inner_product_linear (rDSCoordAdj_of_p hp) spectral_function_adjoint hQ hX spectral_fundamental_identity spectral_section_identity hP
    radial_residue_formula radial_operator_function_field
end Formalism.FourierDecayAlt.P.CutSE
