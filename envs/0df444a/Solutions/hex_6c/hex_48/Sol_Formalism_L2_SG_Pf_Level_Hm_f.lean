-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Level.Hm_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:37:13.813455+00:00
-- url     : https://prove2.me/submissions/9aa84891-8398-4581-a9ce-00ee6bd30380

import Mathlib
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_59.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelCore
import Definitions.hex_fc.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PsiTrCore
import Definitions.hex_d7.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_DdTraceCore
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Theorems.hex_d4.hex_5c.Thm_Formalism_L2_SG_Pf_Level_PW_f
import Theorems.hex_19.hex_81.Thm_Formalism_L2_SG_Pf_Level_Hm_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word}
namespace Formalism.L2.SG.Pf.Level
theorem _root_.solution {G : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E} (a : Fin D.R.rS) :
    Hm (X := X) (u := u) G *ᵥ X.fR a = X.fR a := Hm_fix G _ (PW_f X u a)
end Formalism.L2.SG.Pf.Level
