-- Prove2me | solution 1 for CrystallineSemistableComparison.TwSeq.res_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:42:10.018153+00:00
-- url     : https://prove2.me/submissions/d46c5368-5bf7-4f5a-80f8-307063f5ea8a

import Mathlib
import Definitions.hex_2d.hex_02.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_TwGenRes
import Definitions.hex_ef.hex_50.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_SheafSectionLemmas
import Definitions.hex_01.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_LocBind
import Definitions.hex_15.hex_0e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_RootLoc
import Definitions.hex_41.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_MorphZeroOfSec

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
open CategoryTheory Limits AlgebraicGeometry Opposite
open CrystallineSemistableComparison CrystallineSemistableComparison.TwSeq
open GlobalTheory.EtC
namespace CrystallineSemistableComparison.TwSeq
theorem _root_.solution {R : Type} [CommRing R] {X : Shv R} {V U : Scheme.{0}} (g : V ⟶ U) (k : ℕ) (x : Sec X U) :
    Sec.res g (k • x) = k • Sec.res g x := map_nsmul (X.obj.map g.op).hom k x
end CrystallineSemistableComparison.TwSeq
