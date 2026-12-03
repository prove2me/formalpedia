-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.SLT.indexSym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:46:59.862993+00:00
-- url     : https://prove2.me/submissions/26e123ee-dbf4-43af-b081-864482c0d155

import Definitions.hex_66.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_OneAddMemZeroLattice
import Definitions.hex_80.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_DtExistsScaleFin
import Definitions.hex_6d.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_RelIndexLatConj
import Theorems.hex_0a.hex_60.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_relIndex_lat
import Theorems.hex_9e.hex_d0.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_relIndex_lat_conj
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_f8.hex_9c.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_Lc_le
import Theorems.hex_a1.hex_35.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_core
import Theorems.hex_5b.hex_a4.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_exists_shift
import Theorems.hex_8a.hex_b5.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_relIndex_Lc
import Theorems.hex_76.hex_3b.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_relIndex_Lc_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLT
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT.Bi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Desc.SLT
theorem _root_.solution [CharZero k] : IndexSym (k := k) := by
  intro n Z hZ g hg
  obtain ⟨c0, hc01, hc0⟩ := exists_shift Z g hg
  obtain ⟨c1, hc1⟩ := core Z hZ g hg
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
end PositivityTheory.RgUd.T.Desc.SLT
