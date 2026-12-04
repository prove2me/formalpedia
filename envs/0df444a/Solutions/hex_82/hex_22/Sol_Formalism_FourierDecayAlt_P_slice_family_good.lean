-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.slice_family_good
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:53:32.771491+00:00
-- url     : https://prove2.me/submissions/8b729128-6182-46fb-ad2d-a68f2b7f322b

import Definitions.hex_66.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH2
import Definitions.hex_3f.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGAsm
import Definitions.hex_6a.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGGfStep
import Definitions.hex_ae.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGRadProper
import Definitions.hex_79.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGParamSmooth
import Definitions.hex_68.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH_SFG_PtSmooth
import Definitions.hex_8a.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSliceFamGood
import Theorems.hex_de.hex_c9.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_sliceFamGood_of
import Theorems.hex_bc.hex_7e.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_gram_function_induction
import Theorems.hex_3f.hex_d1.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_radial_proper
import Theorems.hex_83.hex_bb.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_parameter_smooth
import Theorems.hex_83.hex_46.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_point_smooth
import Theorems.hex_56.hex_ff.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_point_mem_unitary_group
import Theorems.hex_1d.hex_a6.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_ckExt_proof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
theorem solution : CutSH.SliceFamGood := by
  exact Formalism.FourierDecayAlt.P.CutSH.SFG.sliceFamGood_of (Formalism.FourierDecayAlt.P.CutSH.SFG.gram_function_induction) (Formalism.FourierDecayAlt.P.CutSH.SFG.radial_proper) (Formalism.FourierDecayAlt.P.CutSH.SFG.parameter_smooth) (Formalism.FourierDecayAlt.P.CutSH.SFG.point_smooth) (Formalism.FourierDecayAlt.P.CutSH.SFG.point_mem_unitary_group) (Formalism.FourierDecayAlt.P.CutSH.SFG.ckExt_proof)
