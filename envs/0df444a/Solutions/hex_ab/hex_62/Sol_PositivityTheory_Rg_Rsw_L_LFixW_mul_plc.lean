-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LFixW.mul_plc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:13.806484+00:00
-- url     : https://prove2.me/submissions/af94342e-8f7e-43c9-a0a5-2d98a716b491

import Definitions.hex_79.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWB
import Definitions.hex_c9.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LIdemEx
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition
import Definitions.hex_6b.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixW_C
import Theorems.hex_09.hex_83.Thm_PositivityTheory_Rg_Rsw_L_LFixW_compFin_plc_self
import Theorems.hex_85.hex_d2.Thm_PositivityTheory_Rg_Rsw_L_LFixW_compFin_plc_ne
import Theorems.hex_31.hex_8e.Thm_PositivityTheory_Rg_Rsw_L_LFixW_compInf_plc
import Theorems.hex_81.hex_04.Thm_PositivityTheory_Rg_Rsw_L_LIdemEx_ae_ext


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
theorem _root_.solution (z : AE D) (v : Pl D) (t : Fv D.host.F v ⊗[D.host.F] D.host.E) :
    z * plc D.host.E v t = plc D.host.E v (cv D v z * t) := by
  refine LIdemEx.ae_ext _ _ (fun w => ?_) (fun w => ?_)
  · rw [map_mul, compInf_plc, compInf_plc, mul_zero]
  · rw [map_mul]
    by_cases h : w = v
    · subst h; rw [compFin_plc_self, compFin_plc_self]
    · rw [compFin_plc_ne h, compFin_plc_ne h, mul_zero]
end PositivityTheory.Rg.Rsw.L.LFixW
