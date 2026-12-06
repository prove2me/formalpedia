-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LFixW.trA_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:58:39.437355+00:00
-- url     : https://prove2.me/submissions/38af9e80-a6af-41e0-b8fb-9b7e4d30128e

import Definitions.hex_79.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWB
import Definitions.hex_c9.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LIdemEx
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition
import Definitions.hex_6b.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixW_C
import Theorems.hex_1e.hex_4c.Thm_PositivityTheory_Rg_Rsw_L_LFixW_trace_map
import Theorems.hex_11.hex_57.Thm_PositivityTheory_Rg_Rsw_L_LFixW_evFin_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped TensorProduct
open IsDedekindDomain NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU Filter
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LFixW
open Formalism.BasicNotions Formalism.L2.Theta GlobalTheory.StdUnn
variable {D : D7}
namespace PositivityTheory.Rg.Rsw.L.LFixW
theorem _root_.solution (z : AE D) (v : Pl D) :
    (trA z).2 v = Algebra.trace (Fv D.host.F v) (Fv D.host.F v ⊗[D.host.F] D.host.E) (cv D v z) := by
  rw [← evFin_apply]
  exact (trace_map (evFin D.host.F v) z).symm
end PositivityTheory.Rg.Rsw.L.LFixW
