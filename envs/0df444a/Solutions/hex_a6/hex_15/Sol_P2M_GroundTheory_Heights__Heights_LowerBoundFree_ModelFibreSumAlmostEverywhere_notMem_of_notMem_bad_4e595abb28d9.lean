-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_notMem_of_notMem_bad_4e595abb28d9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:16:05.365484+00:00
-- url     : https://prove2.me/submissions/8423a5cb-da9f-4f11-9af1-cd893cfa0b92

import Mathlib
import Definitions.hex_62.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelFibreSumAe
import Definitions.hex_cb.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeF
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_15.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreSumAeFibres

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.ModelFibreSumAlmostEverywhere
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}
  (M : CxModel P e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.ModelFibreSumAlmostEverywhere
theorem _root_.solution {E : Set M.Xc} {x : M.Xc} (hx : x ∉ modelBad M Ψ E) : x ∉ E :=
  fun h => hx (Or.inl h)
end GroundTheory.Heights₂.Heights.LowerBoundFree.ModelFibreSumAlmostEverywhere
