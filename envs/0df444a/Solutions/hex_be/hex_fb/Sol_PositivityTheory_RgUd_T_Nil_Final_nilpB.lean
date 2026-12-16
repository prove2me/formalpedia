-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Final.nilpB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:50:14.779392+00:00
-- url     : https://prove2.me/submissions/5a42ddd1-f7eb-4cd7-a129-bfd71cf3daeb

import Definitions.hex_72.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_Assembly
import Definitions.hex_d3.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_FourP
import Definitions.hex_20.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseOrbits_BasePPf
import Definitions.hex_23.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_OrbP
import Definitions.hex_a5.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpB
import Theorems.hex_23.hex_e3.Thm_P2M_PositivityTheory_RgUd_T_Nil_usage___f221da5714a6
import Theorems.hex_c4.hex_d3.Thm_PositivityTheory_RgUd_T_Nil_Asm_nilpB_of
import Theorems.hex_b6.hex_2b.Thm_PositivityTheory_RgUd_T_Nil_Four_Final_fourP
import Theorems.hex_d4.hex_8c.Thm_PositivityTheory_RgUd_T_Nil_Four_Final_locQ
import Theorems.hex_53.hex_47.Thm_PositivityTheory_RgUd_T_Nil_Orb_Final_orbP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Final
namespace PositivityTheory.RgUd.T.Nil.Final
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k] :
    PositivityTheory.RgUd.T.NilpB (k := k) :=
  PositivityTheory.RgUd.T.Nil.Asm.nilpB_of k (PositivityTheory.RgUd.T.Nil.Four.Final.fourP k) (PositivityTheory.RgUd.T.Nil.Orb.Final.orbP k)
    (PositivityTheory.RgUd.T.Nil.Four.Final.locQ k) (PositivityTheory.RgUd.T.Nil.usage₁₀ k)
end PositivityTheory.RgUd.T.Nil.Final
