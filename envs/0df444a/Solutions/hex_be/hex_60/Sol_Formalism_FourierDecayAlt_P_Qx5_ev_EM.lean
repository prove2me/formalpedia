-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.ev_EM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:05:25.110571+00:00
-- url     : https://prove2.me/submissions/41cc37e5-35d5-4242-8866-2de6f33cbbcc

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_df.hex_52.Thm_Formalism_FourierDecayAlt_P_Qx5_eh_leib
import Theorems.hex_db.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx5_ev_E
import Theorems.hex_e7.hex_8d.Thm_Formalism_FourierDecayAlt_P_Qx5_ev_M
import Theorems.hex_5f.hex_36.Thm_Formalism_FourierDecayAlt_P_Qx2_good_eh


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
namespace Formalism.FourierDecayAlt.P.Qx5
theorem _root_.solution (hD : IsOpen D) (a b : Fin (mdim k r i)) {c : Mx k r → ℂ} (hc : SmoothLev k r i D c) (v : VS k r i D E)
    {g : Mx k r} (hg : g ∈ Glev k r i ∩ D) :
    (Eh hD a b (Mh hD c hc v) : Mx k r → E) g =
      c g • EH k r (posL k r i a) (posL k r i b) (v : Mx k r → E) g +
        EH k r (posL k r i a) (posL k r i b) c g • (v : Mx k r → E) g := by
  rw [ev_E hD a b _ hg, (good_eh hD a b).loc _ (fun y => c y • (v : Mx k r → E) y) (fun x hx => ev_M hD hc v hx) g hg]
  exact eh_leib hc v.2.1 hg a b
end Formalism.FourierDecayAlt.P.Qx5
