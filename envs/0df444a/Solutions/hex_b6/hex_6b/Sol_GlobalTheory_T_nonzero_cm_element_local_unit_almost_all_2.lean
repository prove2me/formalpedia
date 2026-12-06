-- Prove2me | solution 2 for GlobalTheory.T.nonzero_cm_element_local_unit_almost_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:00:49.446102+00:00
-- url     : https://prove2.me/submissions/5841f845-4b7e-47c5-9b16-098cf9d1e052

import Mathlib
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonzeroCmElementLocalUnitAlmostAll
import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_f3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonzeroCmElementLocalUnitAlmostAllStatement
import Theorems.hex_a4.hex_7f.Thm_GlobalTheory_UnitAlmostAll_unit_almost_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (Z : LocDat D) (x : D.host.E), x ≠ 0 →
    {p : PlF D | ¬ Formalism.MainNotions.S.LocNG.IsUnitO (Z.M p) ((D.s.atP p).ιE x)}.Finite := by
  first | exact @GlobalTheory.UnitAlmostAll.unit_almost_all | exact GlobalTheory.UnitAlmostAll.unit_almost_all | (intros; apply GlobalTheory.UnitAlmostAll.unit_almost_all <;> assumption)
end _root_.GlobalTheory.T
