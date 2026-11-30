-- Prove2me | solution 1 for PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:17:42.871984+00:00
-- url     : https://prove2.me/submissions/545b7495-bae2-4e34-ad0b-b3d8913aa59a

import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_93.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IrreducibleSmoothAdmissibleGL
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Theorems.hex_3e.hex_ea.Thm_GlobalTheory_CompanionTheory_SmGLBridge_irreducibleAdmissible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Tls2 PositivityTheory.Tls2.BZGL
namespace PositivityTheory.Tls2.BZGL
theorem _root_.solution : GlobalTheory.Published.IrreducibleAdmissibleGL :=
  fun k _ _ _ _ n V _ _ π hπ hirr => GlobalTheory.CompanionTheory.SmGLBridge.irreducibleAdmissible k (Fin n) V π hπ hirr
end PositivityTheory.Tls2.BZGL
