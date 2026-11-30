-- Prove2me | solution 1 for P2M_UpperTheory_Ru_crystallineComparison_Th_ex__eb5d40255007
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:32:20.78165+00:00
-- url     : https://prove2.me/submissions/aad73f38-52a8-4b36-a6f9-59d57c77d05e

import Definitions.hex_13.hex_48.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_ZeroPull
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_14.hex_32.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TPullTMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.Th
variable {C : Type 1} [Category.{0} C]
namespace UpperTheory.Ru.crystallineComparison.Th
theorem _root_.solution (P : C ⥤ Type) (S : ShortComplex (Coef C)) (h : S.ShortExact) (j : ℕ) :
    Function.Exact (tδ P S h j) (tMap P S.f (j + 1)) :=
  (Classical.choose_spec (les_ex P S h)).2.2.2.2 j
end UpperTheory.Ru.crystallineComparison.Th
