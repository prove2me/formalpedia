-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBB.pair_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:00:41.955952+00:00
-- url     : https://prove2.me/submissions/cfa90e25-aa63-4539-addc-6c6b133e5c68

import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBB
open Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.PBB
theorem _root_.solution {ι : Type} (s : Finset ι) (p q a b : ι → ℝ) (hp : ∑ x ∈ s, p x = 1) (hq : ∑ x ∈ s, q x = 1) :
    ∑ x ∈ s, ∑ y ∈ s, p x * q y * ((a x + b y) / 2) = ((∑ x ∈ s, p x * a x) + ∑ y ∈ s, q y * b y) / 2 := by
  calc ∑ x ∈ s, ∑ y ∈ s, p x * q y * ((a x + b y) / 2) =
        (∑ x ∈ s, ∑ y ∈ s, (p x * a x) * q y + ∑ x ∈ s, ∑ y ∈ s, p x * (q y * b y)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = _ := by rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, hq, hp]; ring
end Formalism.FourierDecayAlt.P.PBB
