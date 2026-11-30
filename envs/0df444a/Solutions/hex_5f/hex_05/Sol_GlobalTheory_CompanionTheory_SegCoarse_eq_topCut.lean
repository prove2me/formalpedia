-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SegCoarse.eq_topCut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:56:02.678013+00:00
-- url     : https://prove2.me/submissions/5ad02b57-42e2-4b81-813d-965cdee8a15f

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_30.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcatApplyEquiv
import Theorems.hex_56.hex_cb.Thm_GlobalTheory_SmGL_Segment_ext_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegCoarse
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.SegCoarse
theorem _root_.solution {Δ : Segment k} {s : ℕ} {Γ : Fin s → Segment k} (h : IsTopCut Δ Γ) :
    Γ = topCut Δ (fun a => (Γ a).len) (fun a => (Γ a).len_pos) :=
  funext fun a => Segment.ext_first (by rw [h.2 a]; rfl) rfl
end GlobalTheory.CompanionTheory.SegCoarse
