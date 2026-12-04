-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KernelOfEmbedding.toTerm_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:40:53.262406+00:00
-- url     : https://prove2.me/submissions/1b2f7d28-d2a7-451e-8026-8d5b38e21fa0

import Mathlib
import Definitions.hex_31.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KernelOfEmbedding
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
import Definitions.hex_33.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RightActionThreeFamilies
import Definitions.hex_ca.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLIota
import Definitions.hex_02.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActMass
import Definitions.hex_be.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ToTermAct
import Theorems.hex_bf.hex_7b.Thm_Formalism_L2_SG_Pf_SatGramActR_toTerm_tmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.PackageTie2 Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KernelOfEmbedding
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.KernelOfEmbedding
theorem _root_.solution (q : {Λ // Λ ∈ Y.what₂ u'}) (γ : Formalism.L2.SG.Pf.Act.GamL (Y.cs u') q) (t : TT Y u u') :
    (act Y q γ t).toTerm = t.toTerm :=
  Formalism.L2.SG.Pf.SatGramActR.toTerm_tmap _ _ _ _ t
end Formalism.L2.SG.Pf.KernelOfEmbedding
