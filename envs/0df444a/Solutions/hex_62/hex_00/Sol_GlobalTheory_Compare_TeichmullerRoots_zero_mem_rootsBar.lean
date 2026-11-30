-- Prove2me | solution 1 for GlobalTheory.Compare.TeichmullerRoots.zero_mem_rootsBar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:02:49.814443+00:00
-- url     : https://prove2.me/submissions/dc56f442-ecad-4fe2-a0d4-4bdeb430b1ad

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
theorem _root_.solution {f : (ZMod g)[X]} (hf : f.Monic) : 0 ∈ rootsBar f ↔ f.coeff 0 = 0 := by
  unfold rootsBar
  rw [mem_roots (hf.map _).ne_zero, IsRoot, ← coeff_zero_eq_eval_zero, coeff_map]
  exact map_eq_zero_iff _ (RingHom.injective _)
end GlobalTheory.Compare.TeichmullerRoots
