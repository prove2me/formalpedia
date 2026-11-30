-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPf.conormal_retraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:33:02.869871+00:00
-- url     : https://prove2.me/submissions/14c83b81-616e-402c-b37d-37e101f4b0e1

import Definitions.hex_26.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
import Definitions.hex_a0.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPf
open LateralTheory.E.LeafChartRingPf
open scoped Pointwise
namespace LateralTheory.E.LeafCoordsPf
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B) (n m : ℕ)
    (hB : Algebra.IsStandardSmoothOfRelativeDimension n A B)
    (hBI : Algebra.IsStandardSmoothOfRelativeDimension m A (B ⧸ I)) :
    ∃ l, l ∘ₗ (KaehlerDifferential.kerCotangentToTensor A B (B ⧸ I)) = LinearMap.id := by
  have := hB.isStandardSmooth
  have := hBI.isStandardSmooth
  exact (Algebra.FormallySmooth.iff_split_injection (R := A) (P := B) (A := B ⧸ I)
    Ideal.Quotient.mk_surjective).mp inferInstance
end LateralTheory.E.LeafCoordsPf
