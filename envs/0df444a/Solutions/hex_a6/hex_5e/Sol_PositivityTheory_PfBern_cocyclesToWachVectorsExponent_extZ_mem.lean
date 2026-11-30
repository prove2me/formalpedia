-- Prove2me | solution 1 for PositivityTheory.PfBern.cocyclesToWachVectorsExponent.extZ_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:08:12.542801+00:00
-- url     : https://prove2.me/submissions/a04c7899-a929-42ee-aa94-e774171a6ab8

import Mathlib
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
import Definitions.hex_86.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_LeviTransposeDistributions_BoundOneTwo
import Theorems.hex_22.hex_25.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_isOpenEmbedding_valGL
import Theorems.hex_76.hex_bf.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_extZ_val
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter ValuativeRel GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.GelfandKazhdan PositivityTheory.PfBern.ThmA
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.cocyclesToWachVectorsExponent
variable {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalDivisionRing k] {m : ℕ}
variable [T2Space k]
namespace PositivityTheory.PfBern.cocyclesToWachVectorsExponent
theorem _root_.solution (φ : SB (GL (Fin m) k)) : extZ φ ∈ SB (Matrix (Fin m) (Fin m) k) := by
  have hE := isOpenEmbedding_valGL (k := k) (m := m)
  have hK : IsCompact (Units.val '' tsupport φ.1) := φ.2.2.isCompact.image hE.continuous
  have hKc : IsClosed (Units.val '' tsupport φ.1) := hK.isClosed
  have hzero : ∀ y, y ∉ Units.val '' tsupport φ.1 → extZ φ y = 0 := by
    intro y hy
    unfold extZ
    split_ifs with h
    · exact image_eq_zero_of_notMem_tsupport (fun hm => hy ⟨h.unit, hm, h.unit_spec⟩)
    · rfl
  refine ⟨?_, HasCompactSupport.intro' hK hKc hzero⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  by_cases hy : IsUnit y
  · obtain ⟨u, rfl⟩ := hy
    have hφ := (IsLocallyConstant.iff_eventually_eq _).1 φ.2.1 u
    rw [← hE.map_nhds_eq, Filter.eventually_map]
    filter_upwards [hφ] with u' hu'
    rw [extZ_val, extZ_val, hu']
  · have hy' : y ∉ Units.val '' tsupport φ.1 := by
      rintro ⟨u, -, rfl⟩
      exact hy u.isUnit
    filter_upwards [hKc.isOpen_compl.mem_nhds hy'] with y' hy''
    rw [hzero y' hy'', hzero y hy']
end PositivityTheory.PfBern.cocyclesToWachVectorsExponent
