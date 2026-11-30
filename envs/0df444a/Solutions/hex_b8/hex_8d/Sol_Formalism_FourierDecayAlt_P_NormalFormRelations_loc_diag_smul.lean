-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.loc_diag_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:33:14.827152+00:00
-- url     : https://prove2.me/submissions/d0dd87f4-4855-4ed3-ade4-9769d604f0a5

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
import Theorems.hex_7f.hex_9c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_central
import Theorems.hex_b3.hex_ef.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_diag
import Theorems.hex_88.hex_ee.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_MulBy_congr
import Theorems.hex_88.hex_06.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_kap_central
import Theorems.hex_66.hex_cd.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_kap_diag
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {P : M.Par}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (a : M.Ty P → ℂ) (x y : (MA.DQ P).Pr) (hx : MA.sc P (MA.DQ P) x ∈ locAlg P)
    (hy : MA.sc P (MA.DQ P) y ∈ locAlg P) : (Matrix.diagonal fun π => x + a π • y) ∈ locAlg P := by
  have e : (Matrix.diagonal fun π => x + a π • y) =
      MA.sc P (MA.DQ P) x + MA.kap P (MA.DQ P) a * MA.sc P (MA.DQ P) y := by
    rw [kap_diag, MA.sc, MA.sc, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_add]
    congr 1
  rw [e]
  exact add_mem hx (mul_mem (loc_central _ (kap_central a)) hy)
end Formalism.FourierDecayAlt.P.NormalFormRelations
