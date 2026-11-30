-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.SvG_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:59:52.860784+00:00
-- url     : https://prove2.me/submissions/1158a658-4a4f-4883-880f-b71e4ba3199b

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}
open Formalism.BasicNotions
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (X : Inst D L) (K : Consts) (a b : HH D → ℤ) (q : ℕ) (t0 : HH D) :
    ((⌈Formalism.MainNotions.G.Sv X K a b q t0⌉.toNat : ℕ) : ℝ) = Formalism.MainNotions.G.Sv X K a b q t0 := by
  have key : ∀ s : ℝ, 0 ≤ s → (((⌈((⌈s⌉ : ℤ) : ℝ)⌉).toNat : ℕ) : ℝ) = ((⌈s⌉ : ℤ) : ℝ) := by
    intro s hs
    rw [Int.ceil_intCast, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.ceil_nonneg hs)]
  unfold Formalism.MainNotions.G.Sv
  exact key _ (Finset.sum_nonneg fun j _ => le_max_left _ _)
end Formalism.MainNotions.FormalGroupSystem.Pf
