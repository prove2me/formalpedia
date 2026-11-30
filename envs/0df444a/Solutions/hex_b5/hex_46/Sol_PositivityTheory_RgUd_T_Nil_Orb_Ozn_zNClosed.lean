-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Orb.Ozn.zNClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:05:17.276355+00:00
-- url     : https://prove2.me/submissions/fc02f09c-d722-4811-804a-9bc4a12b425b

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_30.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisExtra
import Definitions.hex_85.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_CompactPowers_ExistsPowSmulMemOfIsCompact
import Theorems.hex_be.hex_ed.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ozn_isCompact_inter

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
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.Ozn
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb GroundTheory.Automorphic.GLnLocal
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Nil.Orb.Ozn
theorem _root_.solution : ZNClosed (k := k) := by
  intro n Z hZ
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds x
  have h1 : x ∈ closure (ZN Z ∩ K) := by
    rw [mem_closure_iff_nhds] at hx ⊢
    intro U hU
    obtain ⟨y, hyU, hyZ⟩ := hx (U ∩ K) (inter_mem hU hKx)
    exact ⟨y, hyU.1, hyZ, hyU.2⟩
  rw [(isCompact_inter hZ hKc).isClosed.closure_eq] at h1
  exact h1.1
end PositivityTheory.RgUd.T.Nil.Orb.Ozn
