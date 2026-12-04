-- Prove2me | solution 1 for Formalism.L2.SG.Pf.exists_fund_srat_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:43:22.012157+00:00
-- url     : https://prove2.me/submissions/1bde4926-c9d6-4368-9ced-45dc1d665b67

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Theorems.hex_78.hex_c4.Thm_Formalism_L2_SG_Pf_exists_fund_srat
import Theorems.hex_5d.hex_43.Thm_Formalism_L2_SG_Pf_foldReady_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
variable (I : AutInst)
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word) :
    ∃ Fs : Set X.B.I.GA, MeasurableSet Fs ∧
      ∀ μ : Measure X.B.I.GA, IsFundamentalDomain (Formalism.L2.SG.PoincareInHH.PoincareSetting.Srat X u) Fs μ :=
  exists_fund_srat X u (foldReady_holds X.B.I)
end Formalism.L2.SG.Pf
