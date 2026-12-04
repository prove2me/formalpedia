-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_norm__R_74c1475bf237
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:40.060035+00:00
-- url     : https://prove2.me/submissions/a5a4bf5e-6497-4043-84a1-3b0471e29a98

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_db.hex_ff.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evaluation_of_coordinate_variable
import Theorems.hex_3a.hex_f3.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evD_inv
import Theorems.hex_ee.hex_6d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_prod_norm_ne
import Theorems.hex_3e.hex_51.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_coordE_vc
import Theorems.hex_4b.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_coordE_vcb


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
theorem _root_.solution (hTT : 0 ≤ P.TT) (q : Qp P.r P.TT) : ‖evD P q (βR P)‖ ≤ 1 := by
  have h1 := prod_norm_ne q
  simp only [βR, map_mul, map_prod, evaluation_of_coordinate_variable, evD_inv P hTT, coordE_vc, coordE_vcb, norm_mul, norm_prod, norm_inv,
    Complex.norm_conj]
  rw [Finset.prod_inv_distrib]
  field_simp
  rfl
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
