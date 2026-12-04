-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.Final.descA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:12:38.967004+00:00
-- url     : https://prove2.me/submissions/f3cc26f3-e139-4ae8-afbe-fc23b900b5a8

import Definitions.hex_e7.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_CharpolyNilpotence_IsNilpotentAevalCharpoly
import Definitions.hex_6f.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_NilpotentPowers_IsNilpotentPowSub
import Definitions.hex_e8.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_SliceVanOfFrob
import Definitions.hex_49.hex_88.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_Unimodularity_Imports
import Definitions.hex_62.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_FrobeniusReciprocity_FrobProof
import Definitions.hex_f1.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_FrobeniusReciprocity_DescFinal
import Theorems.hex_1b.hex_22.Thm_PositivityTheory_RgUd_T_Desc_Final_sliceVan
import Theorems.hex_4c.hex_7b.Thm_PositivityTheory_RgUd_T_Desc_Asm_descA_of
import Theorems.hex_3c.hex_a4.Thm_PositivityTheory_RgUd_T_Desc_JC_jcPoly


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.Final
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.T.Desc.Final
theorem _root_.solution [CharZero k] : DescA (k := k) := Asm.descA_of JC.jcPoly (sliceVan k)
end PositivityTheory.RgUd.T.Desc.Final
