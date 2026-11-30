-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Fib1.continuousOn_zpart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:05:17.906804+00:00
-- url     : https://prove2.me/submissions/319592e2-c58a-4f5c-a2a6-66738a7501db

import Definitions.hex_33.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ZpartUnique
import Definitions.hex_85.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_CompactPowers_ExistsPowSmulMemOfIsCompact
import Definitions.hex_28.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ContinuousOnZpart
import Theorems.hex_ad.hex_1a.Thm_PositivityTheory_RgUd_TP_Nil_Fib1_exists_cpt
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_83.hex_db.Thm_PositivityTheory_RgUd_TP_Nil_Fib1_zpart_spec
import Theorems.hex_75.hex_6e.Thm_PositivityTheory_RgUd_TP_Nil_Fib1_zpart_unique
import Theorems.hex_0b.hex_04.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ozn_isClosed_nilpotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ValuativeRel Topology Filter Set
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib1
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.T.Nil.Orb.Ozn
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.TP.Nil.Fib1
theorem _root_.solution {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} (hZ : CR Z) : ContinuousOn (zpart Z) (CC Z) := by
  intro x hx
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨S, hS, hSZ, hSK⟩ := exists_cpt hZ hK
  have hmem : ∀ᶠ y in 𝓝[CC Z] x, zpart Z y ∈ S := by
    filter_upwards [nhdsWithin_le_nhds hKx, self_mem_nhdsWithin] with y hy1 hy2
    exact hSK y ⟨hy1, hy2⟩
  refine hS.tendsto_nhds_of_unique_mapClusterPt hmem ?_
  intro c hcS hcl
  refine zpart_unique hZ hx.2 (hSZ hcS) ?_ |>.symm
  by_contra hne
  have hU : IsOpen {p : Matrix (Fin n) (Fin n) k × Matrix (Fin n) (Fin n) k | ¬IsNilpotent (p.1 - p.2)} :=
    (isClosed_nilpotent.preimage (continuous_fst.sub continuous_snd)).isOpen_compl
  obtain ⟨A, B, hA, hB, hxA, hcB, hAB⟩ := isOpen_prod_iff.1 hU x c hne
  have hev : ∀ᶠ y in 𝓝[CC Z] x, y ∈ A ∧ y ∈ CC Z := by
    filter_upwards [nhdsWithin_le_nhds (hA.mem_nhds hxA), self_mem_nhdsWithin] with y h1 h2
    exact ⟨h1, h2⟩
  have hfr : ∃ᶠ y in 𝓝[CC Z] x, zpart Z y ∈ B := (mapClusterPt_iff_frequently.1 hcl) B (hB.mem_nhds hcB)
  obtain ⟨y, hyB, hyA, hyC⟩ := (hfr.and_eventually hev).exists
  exact hAB (Set.mk_mem_prod hyA hyB) (zpart_spec hyC).2
end PositivityTheory.RgUd.TP.Nil.Fib1
