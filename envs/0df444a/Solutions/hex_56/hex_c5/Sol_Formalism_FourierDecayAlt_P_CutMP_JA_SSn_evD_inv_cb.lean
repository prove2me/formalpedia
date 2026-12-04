-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.evD_inv_cb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:42:50.39059+00:00
-- url     : https://prove2.me/submissions/7fa4dfb3-7978-4772-b3b3-40f77f7fdbff

import Definitions.hex_d0.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddOp
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
import Theorems.hex_4b.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_coordE_vcb
import Theorems.hex_51.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inv_val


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
theorem _root_.solution (l : Fin P.r) (q : Qp P.r P.TT) :
    evD P q ((DQ P).inv ((DQ P).x (M.vcb l))) = (conj (q.1.1 l))⁻¹ := by
  rw [← Formalism.FourierDecayAlt.P.MAx2.Adj.coordE_vcb l q.1]
  refine Formalism.FourierDecayAlt.P.MAx2.Adj.inv_val _ (fun q => ?_) q
  show Formalism.FourierDecayAlt.MA.coordE (M.vcb l) q.1 ≠ 0
  rw [Formalism.FourierDecayAlt.P.MAx2.Adj.coordE_vcb]
  exact (map_ne_zero _).2 (q.2.1 l)
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn
