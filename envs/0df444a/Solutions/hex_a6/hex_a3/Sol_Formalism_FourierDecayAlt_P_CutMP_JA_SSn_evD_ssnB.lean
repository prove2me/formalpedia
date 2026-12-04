-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.evD_ssnB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:21:40.286375+00:00
-- url     : https://prove2.me/submissions/89e4afa8-53ce-4599-9a46-8eb96aad5c0a

import Definitions.hex_d0.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddOp
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
import Theorems.hex_42.hex_fd.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_evD_phR
import Theorems.hex_c3.hex_7b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evD_alg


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
theorem _root_.solution (l : ℕ) (ρ π : M.Ty P) (q : Qp P.r P.TT) :
    evD P q (ssnB P l ρ π) = ssnV P l ρ π q := by
  unfold ssnB ssnV
  split_ifs
  · rw [map_mul, evD_alg, evD_phR P]
  · exact map_zero _
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn
