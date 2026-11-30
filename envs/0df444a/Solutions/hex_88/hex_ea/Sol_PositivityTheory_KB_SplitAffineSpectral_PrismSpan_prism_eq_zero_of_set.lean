-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.PrismSpan.prism_eq_zero_of_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:07:54.473133+00:00
-- url     : https://prove2.me/submissions/51b0934b-6666-4594-ac64-f61499ac9c42

import Mathlib
import Definitions.hex_7a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_Transfer
import Definitions.hex_71.hex_d6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcCons
import Definitions.hex_17.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanPrism
import Theorems.hex_ad.hex_c9.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_prism_succ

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
variable {Y : Type}
namespace PositivityTheory.KB.SplitAffineSpectral.PrismSpan
theorem _root_.solution (φ : Y → Y) (S : Set Y) (hφ : ∀ z ∈ S, φ z ∈ S) : ∀ {n : ℕ}
    (F : (Fin (n + 1) → Y) → ℝ) (y : Fin n → Y), (∀ z : Fin (n + 1) → Y, (∀ i, z i ∈ S) → F z = 0) →
      (∀ i, y i ∈ S) → prism φ F y = 0
  | 0, _, _, _, _ => rfl
  | n + 1, F, y, hF, hy => by
    rw [prism_succ]
    have h1 : F (Fin.cons (y 0) (fun i => φ (y i))) = 0 := by
      apply hF; intro i; refine Fin.cases ?_ (fun k => ?_) i
      · simpa using hy 0
      · simpa using hφ _ (hy k)
    have h2 := solution φ S hφ (n := n) (fun w => F (Fin.cons (y 0) w)) (Fin.tail y)
      (fun z hz => hF _ (fun i => Fin.cases (by simpa using hy 0) (fun k => by simpa using hz k) i))
      (fun i => hy _)
    rw [h1, h2, sub_zero]
end PositivityTheory.KB.SplitAffineSpectral.PrismSpan
