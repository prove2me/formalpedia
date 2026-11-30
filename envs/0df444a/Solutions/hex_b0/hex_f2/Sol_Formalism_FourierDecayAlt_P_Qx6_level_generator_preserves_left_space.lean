-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.level_generator_preserves_left_space
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:29:50.143052+00:00
-- url     : https://prove2.me/submissions/05513f20-5a24-43fc-9c39-5e57e2620015

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_5f.hex_56.Thm_Formalism_FourierDecayAlt_P_Qx6_level_generator_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (hEP : EabPres) {z z' : Fin (2 * r + k + 1) → ℂ} {i : Fin (r + 1)} {D : Set (Mx k r)}
    (hD : IsDom k r z z' i D) (a b : Fin (mdim k r i)) : E0 E i hD.1 a b ∈ keepAlg (VLeft z i hD.1) := by
  intro F hF g hg n hn
  have h1 := ((hEP E k r z i D a b F F 0 hD.1 F.2.1 F.2.1).2.1 (fun g hg n hn => (dom_left hD hg hn).2) hF) g hg n hn
  rw [level_generator_apply hD.1 a b F hg, level_generator_apply hD.1 a b F (dom_left hD hg hn)]
  exact h1
end Formalism.FourierDecayAlt.P.Qx6
