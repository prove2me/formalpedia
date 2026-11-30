-- Prove2me | solution 1 for GlobalTheory.RgGu.whitRankStd_of_heredity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:18:40.842056+00:00
-- url     : https://prove2.me/submissions/4929e473-d090-4b93-b669-8a6e8f0f866a

import Mathlib
import Definitions.hex_68.hex_a8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_CuspStdSubGeneric
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_ae.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerRankHeredity_WhitStd
import Theorems.hex_7b.hex_3d.Thm_GlobalTheory_RgGu_rank_piTensor_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open scoped TensorProduct
open GlobalTheory GlobalTheory.RgGu
set_option maxHeartbeats 800000
namespace GlobalTheory.RgGu
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    GlobalTheory.BZMir.Leib.WhitHeredity k → GlobalTheory.BZSeg.WhitRankIrr k → GlobalTheory.BZSeg.WhitRankStd k := by
  intro k _ _ _ _ hW hI ψ hc h1 h N x hd
  have h2 : Module.rank ℂ (⨂[ℂ] a, TwJacquet (x a).rep (unipB k (Fin (x a).1)) (whitChar ψ (x a).1)) ≤ 1 :=
    rank_piTensor_le_one _ fun a => hI ψ hc h1 (x a).1 (x a).2.rep.V (x a).rep (x a).2.rep.smooth (x a).2.rep.irr
  obtain ⟨e⟩ := hW ψ hc h1 h N (fun a => (x a).1) hd (fun a => (x a).2.rep.V) (fun a => (x a).rep)
    (fun a => (x a).2.rep.smooth)
  have h3 := e.rank_eq
  change Module.rank ℂ (TwJacquet (multiProd (stdBlocks (fun a => (x a).1) hd) (fun a => (x a).rep)) (unipB k (Fin N))
    (whitChar ψ N)) ≤ 1
  rw [h3]
  exact h2
end GlobalTheory.RgGu
