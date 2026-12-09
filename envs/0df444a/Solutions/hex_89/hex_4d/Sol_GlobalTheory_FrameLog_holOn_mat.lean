-- Prove2me | solution 1 for GlobalTheory.FrameLog.holOn_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:03:39.947483+00:00
-- url     : https://prove2.me/submissions/7a6189dd-caee-48b0-8b7b-223026cde926

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_bf.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPf
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantLogarithm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul mat hermC sgn)
open ReciprocityTheory.ChartRestriction.G
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FrameLog
variable {N : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (X : Data E N)
variable {X}
namespace GlobalTheory.FrameLog
theorem _root_.solution (τ : X.Ψ) (U : Set (Frame X.Ψ N)) : HolOn (fun x : Frame X.Ψ N => mat x τ) U := fun i j => by
  have : Differentiable ℂ fun x : Frame X.Ψ N => x τ i j := by fun_prop
  exact this.differentiableOn
end GlobalTheory.FrameLog
