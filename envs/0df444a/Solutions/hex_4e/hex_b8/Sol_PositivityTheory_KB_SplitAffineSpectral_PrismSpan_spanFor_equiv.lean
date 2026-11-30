-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.PrismSpan.spanFor_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:47:28.512374+00:00
-- url     : https://prove2.me/submissions/b44bca60-0047-4831-8277-1bb5eeae1b73

import Definitions.hex_56.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanStep
import Definitions.hex_47.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanForSubsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
namespace PositivityTheory.KB.SplitAffineSpectral.PrismSpan
theorem _root_.solution {A B : Type} [Group A] [Group B] (e : A ≃* B) (hB : SpanFor B) : SpanFor A := by
  intro q c hc hd
  obtain ⟨k, a, α, f, hf, hcf⟩ := hB q (fun z => c (fun j => e.symm (z j)))
    (fun g _ y => by
      simp only [map_mul]
      exact hc _ trivial _)
    (by
      funext z
      have := congrFun hd (fun j => e.symm (z j))
      simpa [dc] using this)
  refine ⟨k, a, fun i j => (α i j).comp (MulEquiv.toAdditive e).toAddMonoidHom, fun y => f (fun j => e (y j)),
    fun g _ y => ?_, ?_⟩
  · simp only [map_mul]
    exact hf _ trivial _
  · funext y
    have := congrFun hcf (fun j => e (y j))
    simp only [MulEquiv.symm_apply_apply] at this
    rw [this]
    simp [Finset.sum_apply, cupH, dc]
end PositivityTheory.KB.SplitAffineSpectral.PrismSpan
