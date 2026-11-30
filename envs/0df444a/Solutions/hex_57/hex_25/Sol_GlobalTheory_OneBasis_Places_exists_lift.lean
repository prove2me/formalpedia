-- Prove2me | solution 1 for GlobalTheory.OneBasis.Places.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:23:08.958465+00:00
-- url     : https://prove2.me/submissions/7716f7c9-afb4-4cd5-906f-72dc88b191e8

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_3c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMatrixBasisAllPlacesTorsionDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.Places
namespace GlobalTheory.OneBasis.Places
theorem _root_.solution {F : Type} [Field F] (O : ValuationSubring F) {r : ℕ} (A : Matrix (Fin r) (Fin r) F)
    (h : ∀ i j, A i j ∈ O) : ∃ A' : Matrix (Fin r) (Fin r) O, A'.map O.subtype = A :=
  ⟨fun i j => ⟨A i j, h i j⟩, rfl⟩
end GlobalTheory.OneBasis.Places
