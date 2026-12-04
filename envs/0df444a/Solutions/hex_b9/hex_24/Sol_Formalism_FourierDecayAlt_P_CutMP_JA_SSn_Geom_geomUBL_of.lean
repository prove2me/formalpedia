-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.geomUBL_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:42:02.073473+00:00
-- url     : https://prove2.me/submissions/c03d7c52-fee4-4123-8d3b-3f2f2dfa6d69

import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
import Theorems.hex_d6.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_ubl_nuG
import Theorems.hex_0f.hex_8c.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_ubl_nuG__e1331cbdbd56
import Theorems.hex_c8.hex_78.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_ubl_ioG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
theorem _root_.solution (h6 : UBLInvSqrt) : GeomUBL := by
  intro k r z z' _ hz hz' ε hε
  refine ⟨⟨r + 1, 2 * (r + 1), by omega, le_rfl, fun n => S7.ubl_nuG h6 hz hz' hε n⟩,
    ⟨r + 1, 2 * (r + 1), by omega, le_rfl, fun n => S7.ubl_nuG' h6 hz hz' hε n⟩,
    ⟨4 * (r + 1), 2 * (r + 1), le_rfl, le_rfl,
      fun n => S7.ubl_ioG hz hz' (fun n => S7.ubl_nuG' h6 hz hz' hε n) hε n⟩⟩
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
