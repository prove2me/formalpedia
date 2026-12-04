-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.fe_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:43:08.137476+00:00
-- url     : https://prove2.me/submissions/22d20f83-bab0-4fba-b533-788b767f084a

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_08.hex_51.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD_zero
import Theorems.hex_c8.hex_4a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_multiplierPair_zero
import Theorems.hex_32.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_zero
import Theorems.hex_d1.hex_ad.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_zero
import Theorems.hex_0c.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution : FE P 0 := ⟨0, 0, by rw [cjD_zero, multiplierPair_zero], fun q => by rw [map_zero, norm_zero]⟩
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
