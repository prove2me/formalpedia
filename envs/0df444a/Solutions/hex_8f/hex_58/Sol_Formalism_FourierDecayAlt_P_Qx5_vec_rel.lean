-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.vec_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:53:53.858224+00:00
-- url     : https://prove2.me/submissions/16e2db5a-b646-48da-883e-e1bdc1b39890

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_81.hex_62.Thm_Formalism_FourierDecayAlt_P_Qx5_end_ext
import Theorems.hex_e7.hex_8d.Thm_Formalism_FourierDecayAlt_P_Qx5_ev_M
import Theorems.hex_c7.hex_9b.Thm_Formalism_FourierDecayAlt_P_Qx5_comm_EM
import Theorems.hex_d0.hex_36.Thm_Formalism_FourierDecayAlt_P_Qx5_eh_y
import Theorems.hex_b9.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx5_eh_zb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Qx2
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
variable (z z' : Fin (2 * r + k + 1) → ℂ)
namespace Formalism.FourierDecayAlt.P.Qx5
theorem _root_.solution (hD : IsOpen D) : VecRel (Eh (E := E) hD) (fun c => Mh hD (fun g => yv k r z i g c) (sm_y z c))
    (xbv k r z' i) (Mh hD (zbF k r z z' i) (sm_zb z z')) := by
  constructor
  · intro a b c
    refine end_ext fun v g hg => ?_
    rw [comm_EM hD a b _ v hg, eh_y]
    split_ifs
    · rw [LinearMap.neg_apply, Submodule.coe_neg, Pi.neg_apply, ev_M hD _ v hg, neg_smul]
    · rw [zero_smul]; rfl
  · intro a b
    refine end_ext fun v g hg => ?_
    rw [comm_EM hD a b _ v hg, eh_zb, LinearMap.neg_apply, Submodule.coe_neg, Pi.neg_apply, LinearMap.smul_apply,
      Submodule.coe_smul, Pi.smul_apply, ev_M hD _ v hg, smul_smul, neg_smul]
end Formalism.FourierDecayAlt.P.Qx5
