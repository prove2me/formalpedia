-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.RZ_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:43:03.313645+00:00
-- url     : https://prove2.me/submissions/42e61aaf-4b81-4b0e-bc94-db0fef074e10

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_37.hex_cb.Thm_Formalism_FourierDecayAlt_P_Qx5_rd_subX
import Theorems.hex_9c.hex_f2.Thm_Formalism_FourierDecayAlt_P_Qx5_hpart1_sub
import Theorems.hex_68.hex_76.Thm_Formalism_FourierDecayAlt_P_Qx5_hpart2_sub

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
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx5
theorem _root_.solution {f : Mx k r → E} (hf : SmoothLev k r i D f) {g Z W : Mx k r} (hg : g ∈ Glev k r i ∩ D)
    (hZ : LieC k r i Z) (hW : LieC k r i W) :
    RZ (Hpk k r) (Z - W) f g = RZ (Hpk k r) Z f g - RZ (Hpk k r) W f g := by
  unfold RZ
  rw [hpart1_sub, hpart2_sub, rd_subX hf hg hZ.1 hW.1, rd_subX hf hg hZ.2 hW.2, smul_sub]
  abel
end Formalism.FourierDecayAlt.P.Qx5
