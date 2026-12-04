-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.norm_izi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:16:54.0804+00:00
-- url     : https://prove2.me/submissions/21ca6893-e521-4821-afc9-6300ad2437ab

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_3a.hex_f3.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evD_inv
import Theorems.hex_f4.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_vz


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
variable {P}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution (hTT : 0 < P.TT) (q : Qp P.r P.TT) :
    ‖evD P q ((DQ P).inv ((DQ P).x M.vz))‖ ≤ (Real.sqrt P.TT)⁻¹ := by
  rw [evD_inv P hTT.le, coordE_vz, norm_inv]
  refine inv_anti₀ (Real.sqrt_pos.2 hTT) ((Real.sqrt_le_iff).2 ⟨norm_nonneg _, ?_⟩)
  rw [Complex.sq_norm]; exact q.2.2.le
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
