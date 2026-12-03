-- Prove2me | solution 1 for masses_at_instance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:06:00.409359+00:00
-- url     : https://prove2.me/submissions/ea529587-53f7-4504-9b57-3f2991964dd5

import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_3d.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_Assembly
import Definitions.hex_e9.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_FundamentalDomainOfCompactOpen
import Definitions.hex_f7.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ContinuousCrdAllSymm
import Definitions.hex_b8.hex_f6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataMasses
import Theorems.hex_89.hex_50.Thm_P2M_massDataMasses_of__3fc10c54eef1
import Theorems.hex_72.hex_6a.Thm_MassDataMassesW_kCompactOpen_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG.TypedSets
theorem _root_.solution (hH : MassDataMassesW.HinfCompact) (hC : MassDataMassesW.ClassFinite)
    (hSA : MassDataMassesW.StrongApproxN) :
    ∀ {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I)
      (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf) (u u' : D.what₂.Word)
      (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (L : Formalism.L2.SG.TypedSets.LocIn (Formalism.L2.SG.TypedSets.TypX X))
      (A : Formalism.L2.SG.TypedSets.AnIn), Formalism.L2.SG.TypedSets.InMassesAt X hb hK FdN FdN' u u' X0 L A := by
  intro D X
  exact massDataMasses_of' hH MassDataMassesW.kCompactOpen_holds hC hSA X
