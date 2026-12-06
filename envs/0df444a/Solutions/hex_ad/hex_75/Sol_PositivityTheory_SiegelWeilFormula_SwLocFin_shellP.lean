-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.shellP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:46:31.243981+00:00
-- url     : https://prove2.me/submissions/8a988b72-ca13-4894-a301-bc787fcd822f

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Theorems.hex_5b.hex_82.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_shellP_core
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
theorem _root_.solution : ShellP := fun F E _ _ _ _ _ σ M J n ψ v μv νv lam L₁ L₂ Φv g T h q hq =>
  Shell.shellP_core σ M J n ψ v μv νv lam L₁ L₂ Φv g T h q hq
end PositivityTheory.SiegelWeilFormula.SwLocFin
