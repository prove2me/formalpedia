-- Prove2me | solution 1 for P2M_PositivityTheory_RgUd_TP_Loc_Uni_indexSym__90407f13551a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:46:56.821399+00:00
-- url     : https://prove2.me/submissions/ec6270bc-4b3c-4d73-abb9-46a0e9fab36e

import Definitions.hex_6d.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_RelIndexLatConj
import Definitions.hex_bf.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_Unimodularity_UnimodOfIndexSym
import Definitions.hex_fe.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_SymmetricIndices_DetMulLeftEq
import Definitions.hex_91.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_SymmetricIndices_IndexSym
import Theorems.hex_4d.hex_5d.Thm_P2M_PositivityTheory_RgUd_TP_Loc_Uni_core__10e6e6381022
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f8.hex_9c.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_Lc_le
import Theorems.hex_5b.hex_a4.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_exists_shift
import Theorems.hex_8a.hex_b5.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_relIndex_Lc
import Theorems.hex_76.hex_3b.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_relIndex_Lc_conj
import Theorems.hex_0a.hex_60.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_relIndex_lat
import Theorems.hex_9e.hex_d0.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_relIndex_lat_conj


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
theorem _root_.solution (hT : TraceForm k) : IndexSym (k := k) := by
  intro n Z hZ g hg
  obtain ⟨τ, hsym, hnd, -⟩ := hT n Z hZ
  obtain ⟨c0, hc01, hc0⟩ := exists_shift Z g hg
  obtain ⟨c1, hc1⟩ := core' Z τ hsym hnd g hg
  refine ⟨c0 + c1, fun m hm m' hm' => ?_⟩
  have h1m : 1 ≤ m := by omega
  obtain ⟨r, rfl⟩ : ∃ r, m' = m + r := ⟨m' - m, by omega⟩
  have hr : c1 ≤ r := by omega
  refine ⟨Lc_le Z g hg c0 hc0 h1m (by omega), ?_, ?_⟩
  · rw [relIndex_Lc_conj Z g hg c0 hc0 h1m (by omega) (by omega), relIndex_Lc Z h1m (by omega),
      Bi.relIndex_lat_conj, Bi.relIndex_lat]
    exact (hc1 r hr).1
  · rw [relIndex_Lc Z h1m (by omega), Bi.relIndex_lat]
    exact (hc1 r hr).2
end PositivityTheory.RgUd.TP.Loc.Uni
