-- Prove2me | solution 1 for PIW.MassDataColumns.massDataColumns_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:32:54.125459+00:00
-- url     : https://prove2.me/submissions/875a29af-f3f6-404a-86fb-43597ddba0eb

import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_87.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Development

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace PIW.MassDataColumns
theorem _root_.solution (h1 : ColsDimStep) (h2 : ColsIdxStep) :
    ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf)
      (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (L : LocIn (TypX X))
      (A : AnIn), InColumnsAt X hb hK FdN FdN' u u' X0 L A := by
  intro D X hb hK FdN FdN' u u' X0 L A hH
  exact And.intro (h1 X hb hK u hH.1 hH.2.1)
    (And.intro (h2 X hb hK u hH.1 hH.2.1)
      (And.intro (h1 X hb hK u' hH.1 hH.2.1) (h2 X hb hK u' hH.1 hH.2.1)))
end PIW.MassDataColumns
