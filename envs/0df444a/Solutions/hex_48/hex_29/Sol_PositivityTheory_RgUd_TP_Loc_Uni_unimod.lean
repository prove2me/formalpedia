-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Loc.Uni.unimod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T02:48:51.390303+00:00
-- url     : https://prove2.me/submissions/3980f517-2480-4c6a-89fc-3b9d506c4afb

import Definitions.hex_6d.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_RelIndexLatConj
import Definitions.hex_bf.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_Unimodularity_UnimodOfIndexSym
import Definitions.hex_fe.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_SymmetricIndices_DetMulLeftEq
import Definitions.hex_91.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_SymmetricIndices_IndexSym
import Theorems.hex_83.hex_7a.Thm_P2M_PositivityTheory_RgUd_TP_Loc_Uni_indexSym__90407f13551a
import Theorems.hex_28.hex_81.Thm_PositivityTheory_RgUd_T_Desc_SLF_Un2_unimod_of_indexSym


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Loc PositivityTheory.RgUd.TP.Loc.Uni
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT PositivityTheory.RgUd.T.Desc.SLT.Bi PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.TP.Loc.Uni
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    TraceForm k → PositivityTheory.RgUd.T.Desc.SLF.Unimod (k := k) := fun hT =>
  PositivityTheory.RgUd.T.Desc.SLF.Un2.unimod_of_indexSym (indexSym' hT)
end PositivityTheory.RgUd.TP.Loc.Uni
