-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierT.polynomial_le_decay_threshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:47:32.125023+00:00
-- url     : https://prove2.me/submissions/8d23ecc6-537a-47d7-80eb-34453b7d2658

import Mathlib
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_82.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PolynomialLeDecayThreshold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierT
namespace Formalism.L2.SG.Pf.CarrierT
theorem _root_.solution (r k i : ℝ) (hr : 0 ≤ r) (hk : 0 ≤ k) (hi0 : 0 ≤ i) (hi : i ≤ r) :
    9 * (i + 1) * (127 * (r + 1) ^ 3 * (20 * (r + 1) * (2 * r + k + 1) ^ 2 + (2 * r + k + 1) ^ 3) + 1) +
      20 * (r + 1) * (1 + 3 * (r + 1)) * i +
      (6 * i + 3 * (r + 1)) * (5 + 3 * (r + 1) * (20 * (r + 1) + 2) * (2 * r + k + 1) + 20 * (r + 1) * r) ≤
    25000 * (2 * r + k + 1) ^ 7 := by
  lift r to NNReal using hr
  lift k to NNReal using hk
  lift i to NNReal using hi0
  calc _ ≤ 9 * ((r : ℝ) + 1) * (127 * ((r : ℝ) + 1) ^ 3 * (20 * ((r : ℝ) + 1) * (2 * (r : ℝ) + k + 1) ^ 2 +
          (2 * (r : ℝ) + k + 1) ^ 3) + 1) +
        20 * ((r : ℝ) + 1) * (1 + 3 * ((r : ℝ) + 1)) * r +
        (6 * (r : ℝ) + 3 * ((r : ℝ) + 1)) * (5 + 3 * ((r : ℝ) + 1) * (20 * ((r : ℝ) + 1) + 2) *
          (2 * (r : ℝ) + k + 1) + 20 * ((r : ℝ) + 1) * r) := by gcongr
    _ ≤ 25000 * (2 * (r : ℝ) + k + 1) ^ 7 := by
      rw [← sub_nonneg]
      ring_nf
      positivity
end Formalism.L2.SG.Pf.CarrierT
