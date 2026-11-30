-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.fiber_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:00:41.900399+00:00
-- url     : https://prove2.me/submissions/9e5c759a-ddbb-4a56-9d5b-1539472eaafb

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
import Theorems.hex_42.hex_2e.Thm_Formalism_MainNotions_ColumnSystems_Pf_ppath_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]
omit [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (LL : ChainLetters N) (s : Set (Tx r LL)) (hs : ∀ x y : Tx r LL, x.1.1.mu = y.1.1.mu → x ∈ s → y ∈ s)
    (x0 : {x : Tx r LL // x ∈ s}) :
    Nat.card {y : {x : Tx r LL // x ∈ s} // y.1.1.1.mu = x0.1.1.1.mu} =
      Nat.card {I : ℤ → Finset (Fin r) // IsSt x0.1.1.1.mu I} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun y => (⟨y.1.1.1.2, by have h := y.1.1.2; rw [y.2] at h; exact h⟩ :
      {I : ℤ → Finset (Fin r) // IsSt x0.1.1.1.mu I})) ⟨?_, ?_⟩)
  · intro y y' h
    have hI : y.1.1.1.2 = y'.1.1.1.2 := congrArg Subtype.val h
    have hP : y.1.1.1.1 = y'.1.1.1.1 := ppath_ext (y.2.trans y'.2.symm)
    exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext hP hI)))
  · rintro ⟨I, hI⟩
    exact ⟨⟨⟨⟨(x0.1.1.1, I), hI⟩, hs x0.1 _ rfl x0.2⟩, rfl⟩, rfl⟩
end Formalism.MainNotions.ColumnSystems.Pf
