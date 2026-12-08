-- Prove2me | solution 3 for CrystallineSemistableComparison.B.subEl_gT
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:19:27.935548+00:00
-- url     : https://prove2.me/submissions/2e5c7a52-d75b-40c5-87d7-f79c9f63b346

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_d0.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapAcrFromBase
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.B
open PAlg
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O]
variable {F : Fn O} (κ : O →+* OC l)
theorem solution (V : F.Sub) (k : Bool) (n : ℕ) :
    gT V.fn κ k n ⋙ subThick V (bs l k n) rfl (κb κ k n) = subEl κ V ⋙ gT F κ k n := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold V.fn; try unfold subThick; try unfold rfl; first | rfl | omega | ring | norm_num | simp_all | grind)
