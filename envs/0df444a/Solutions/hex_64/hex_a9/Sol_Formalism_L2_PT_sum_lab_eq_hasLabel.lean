-- Prove2me | solution 1 for Formalism.L2.PT.sum_lab_eq_hasLabel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:26:30.025075+00:00
-- url     : https://prove2.me/submissions/a1908a41-16c0-4dd6-a316-1f38882e6851

import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Definitions.hex_33.hex_9b.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_IntertwiningIsomorphisms_IsoIffIntertwiningHolds
import Definitions.hex_1c.hex_57.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_PendTie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial CategoryTheory
open Formalism Formalism.L2 Formalism.L2.PT
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT Formalism.IrreducibleCountingLemmas.TYPES
variable {g : ℕ} [Fact g.Prime] {C : LabelConv (ZMod g)} {O : LabelMap (ZMod g) C} {L : LzData g}
namespace Formalism.L2.PT
theorem _root_.solution (t : LzTieC O L) (hL : HCLabelO O) {r : ℕ} (hr : 1 ≤ r)
    (f : (ZMod g)[X]) :
    (∑ τ : L.Irr r, if L.lab τ = f then L.idem τ else 0) =
      ∑ τ : L.Irr r, (open Classical in if HasLabelO O (t.rep τ) f then zIdem (t.rep τ) else 0) := by
  classical
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : L.lab τ = f
  · rw [if_pos h, if_pos (h ▸ t.lab_eq τ hr), t.idem_eq]
  · rw [if_neg h, if_neg]
    intro hf
    exact h ((hL r hr (t.rep τ) (t.rep_simple τ)).2 _ _ (t.lab_eq τ hr) hf)
end Formalism.L2.PT
