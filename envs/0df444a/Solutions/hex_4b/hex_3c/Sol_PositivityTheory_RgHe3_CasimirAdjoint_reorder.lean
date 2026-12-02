-- Prove2me | solution 1 for PositivityTheory.RgHe3.CasimirAdjoint.reorder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:15:47.214142+00:00
-- url     : https://prove2.me/submissions/fdbcb863-f6a6-4918-8819-8d1c6fe86a84

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_2b.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CasimirAdjoint_CasimirAdjointHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Finset Matrix
namespace PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
namespace CasimirAdjoint
private theorem reorder_lemma {ι X : Type} [Fintype ι] [AddCommMonoid X] (G : ι → ι → ι → ι → X) :
    ∑ x, ∑ y, ∑ z, ∑ w, G x y z w = ∑ z, ∑ w, ∑ x, ∑ y, G x y z w := by
  calc ∑ x, ∑ y, ∑ z, ∑ w, G x y z w = ∑ x, ∑ z, ∑ y, ∑ w, G x y z w :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ y, ∑ w, G x y z w := Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ w, ∑ y, G x y z w :=
        Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ z, ∑ w, ∑ x, ∑ y, G x y z w :=
        Finset.sum_congr rfl fun z _ => Finset.sum_comm
end CasimirAdjoint
end PositivityTheory.RgHe3
end
end

set_option autoImplicit false
noncomputable section
open Finset Matrix
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CasimirAdjoint
namespace PositivityTheory.RgHe3.CasimirAdjoint
theorem _root_.solution {ι X : Type} [Fintype ι] [AddCommMonoid X] (F : ι → ι → ι → ι → ι → ι → X) :
    ∑ a, ∑ b, ∑ e, ∑ f, ∑ c, ∑ d, F a b c d e f = ∑ c, ∑ d, ∑ e, ∑ f, ∑ a, ∑ b, F a b c d e f := by
  calc ∑ a, ∑ b, ∑ e, ∑ f, ∑ c, ∑ d, F a b c d e f
        = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          reorder_lemma (fun e f c d => F a b c d e f)
    _ = ∑ c, ∑ d, ∑ a, ∑ b, ∑ e, ∑ f, F a b c d e f :=
        reorder_lemma (fun a b c d => ∑ e, ∑ f, F a b c d e f)
    _ = ∑ c, ∑ d, ∑ e, ∑ f, ∑ a, ∑ b, F a b c d e f :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
          reorder_lemma (fun a b e f => F a b c d e f)
end PositivityTheory.RgHe3.CasimirAdjoint
