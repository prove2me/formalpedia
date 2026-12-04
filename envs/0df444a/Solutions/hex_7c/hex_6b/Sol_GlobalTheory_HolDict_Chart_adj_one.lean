-- Prove2me | solution 1 for GlobalTheory.HolDict.Chart.adj_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:43:49.548215+00:00
-- url     : https://prove2.me/submissions/91c8e00c-07d3-42de-a4d8-f8f07f71155f

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpData
import Definitions.hex_d3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjInvol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HolDict GlobalTheory.SmoothForms NormedSpace
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Chart
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Hm : ι → Mt n} (hH : ∀ τ, (Hm τ).IsHermitian ∧ (Hm τ).det ≠ 0)
include hH
omit [DecidableEq ι]
namespace GlobalTheory.HolDict.Chart
theorem _root_.solution : adj Hm 1 = 1 := funext fun τ => by
  change (Hm τ)⁻¹ * (1 : Mt n)ᴴ * Hm τ = 1
  rw [conjTranspose_one, mul_one, nonsing_inv_mul _ (hH τ).2.isUnit]
end GlobalTheory.HolDict.Chart
