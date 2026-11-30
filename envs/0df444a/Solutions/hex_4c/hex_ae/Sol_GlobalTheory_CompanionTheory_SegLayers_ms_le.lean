-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SegLayers.ms_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:31:00.821124+00:00
-- url     : https://prove2.me/submissions/ef2ccfbd-f945-46e9-990c-e723dc8d029c

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_49.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedLayersHold
import Theorems.hex_3f.hex_54.Thm_GlobalTheory_CompanionTheory_SegLayers_ms_nodup
import Theorems.hex_3c.hex_a8.Thm_GlobalTheory_SmGL_Segment_mem_ms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegLayers
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.SegLayers
theorem _root_.solution {Δ : Segment k} {s : Multiset (IrrGL k)} (h : ∀ x ∈ Δ.carrier, x ∈ s) : Δ.ms ≤ s :=
  (Multiset.le_iff_subset (ms_nodup Δ)).2 fun _ hx => h _ (Segment.mem_ms.1 hx)
end GlobalTheory.CompanionTheory.SegLayers
