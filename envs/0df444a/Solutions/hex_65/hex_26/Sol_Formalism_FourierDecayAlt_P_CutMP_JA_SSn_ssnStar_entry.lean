-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.ssnStar_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:11:00.574593+00:00
-- url     : https://prove2.me/submissions/1068ffc1-a1ef-4c88-9302-b64248cbd560

import Definitions.hex_d0.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddOp
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
import Theorems.hex_10.hex_86.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_ssn_entry
import Theorems.hex_b4.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD_cjD
import Theorems.hex_66.hex_d5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_star_fnP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open scoped ComplexConjugate Matrix
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn
theorem _root_.solution {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (l : ℕ)
    (ρ π : M.Ty P) :
    (star (L.Drb * L.Dri * SS P (DQ P) l)) ρ π =
      (DQ P).fnP (cjD P (ssnB P l π ρ)) (cjD P (cjD P (ssnB P l π ρ))) := by
  rw [Matrix.star_apply, ssn_entry P hL, star_fnP, cjD_cjD]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn
