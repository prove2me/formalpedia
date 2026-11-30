-- Prove2me | solution 1 for GlobalTheory.Compare.TeichmullerRoots.card_rootsBar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:15:53.155717+00:00
-- url     : https://prove2.me/submissions/e224d2aa-f8b8-4469-a7ff-392a638f8afb

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_49.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FactorSeriesSupport
import Definitions.hex_41.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TeichmullerRoots

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.Compare GlobalTheory.Compare.TeichmullerRoots
open Formalism.BasicNotions Formalism.CyclotomicNorms GlobalTheory.IndefiniteRowSideFullHecke.FactorSeriesSupport
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.Compare.TeichmullerRoots
theorem _root_.solution (f : (ZMod g)[X]) : (rootsBar f).card = f.natDegree := by
  unfold rootsBar
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
end GlobalTheory.Compare.TeichmullerRoots
