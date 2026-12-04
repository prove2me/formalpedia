-- Prove2me | solution 1 for GlobalTheory.HolDict.Chart.sum_sgl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:00:09.71903+00:00
-- url     : https://prove2.me/submissions/cc80c73e-afd1-4ce0-afad-81482e59c539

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
namespace GlobalTheory.HolDict.Chart
theorem _root_.solution (X : Alg n ι) : ∑ τ, sgl τ (X τ) = X := Finset.univ_sum_single (X : ι → Mt n)
end GlobalTheory.HolDict.Chart
