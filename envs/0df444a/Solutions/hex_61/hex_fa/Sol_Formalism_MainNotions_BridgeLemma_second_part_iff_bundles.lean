-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.second_part_iff_bundles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:42:45.932268+00:00
-- url     : https://prove2.me/submissions/c3bb0091-0d5a-4e8d-a6e4-33d2da4eb57d

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (A C : ℝ) :
    Conclusion2 D n₀ A C ↔ ∀ X : CData, X.HypB n₀ A → X.ConB C := by
  constructor
  · intro h X hX
    exact h X.I X.b X.lam X.g X.g₀ X.e X.H X.σ X.w X.Hs X.σs X.tens X.μf X.fund X.R X.Re X.h hX.1 hX.2.1 hX.2.2
  · intro h I b lam g g₀ e H _ _ _ σ w Hs _ _ _ σs tens μf _ fund R Re hh hS hC hG
    exact h { I := I, b := b, lam := lam, g := g, g₀ := g₀, e := e, H := H, σ := σ, w := w, Hs := Hs, σs := σs,
              tens := tens, μf := μf, fund := fund, R := R, Re := Re, h := hh } ⟨hS, hC, hG⟩
end Formalism.MainNotions.BridgeLemma
